import OMAReductions.R_arxiv_2604_14639_R3
import Mathlib

-- Credit: @Qwert-ly, @mkahugu
-- Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2604.14639.R1.H1.lean
/-
Ported from Zhihong Li, Unimodality of Generalized Glasby-Paseman Sequences:
A Lean-Verified Proof of Byun-Poznanovic Conjecture 1.1(a), version 1.0.0 (2026-11-04),
Zenodo record 24098383, https://doi.org/10.5281/zenodo.24098383
Zhihong Li (Hainan University) wrote the original Lean source.
The original Lean source is licensed under the Apache License, Version 2.0, and is used
here under that licence (http://www.apache.org/licenses/LICENSE-2.0).
The 20 modules of lean/OpenMath were concatenated in import order, each wrapped in
its own section. Import lines, comments and diagnostic commands were removed. References to
Finset.antidiagonal and Finset.mem_antidiagonal were renamed to their HasAntidiagonal
forms and three convert steps were adjusted for the pinned Lean and Mathlib versions.
This adaptation uses private definitions, renamed namespaces and a direct conclusion.
-/

section

namespace GPAlpha.Glasby

private def term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ((m.choose i : ℝ) * a ^ i) ^ l

private def numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), term m l a i

private def denominator (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator r l a r

private noncomputable def ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / denominator l a r

private def UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)

private def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a : ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r + 1))
  simpa only [numerator, term_zero] using h

theorem denominator_pos (l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    0 < denominator l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

end GPAlpha.Glasby

end

section

open scoped BigOperators Polynomial

namespace GPAlpha.Glasby

private noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((n.choose i : ℝ) ^ l)

end GPAlpha.Glasby

end

section

namespace GPAlpha.Glasby

theorem term_pos_of_le (m l : ℕ) (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem numerator_succ (m l : ℕ) (a : ℝ) (r : ℕ) :
    numerator m l a (r + 1) = numerator m l a r + term m l a (r + 1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem denominator_one (a : ℝ) (r : ℕ) :
    denominator 1 a r = (1 + a) ^ r := by
  simpa [denominator, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

end GPAlpha.Glasby

end

section

namespace GPAlpha.GlasbyA

open scoped BigOperators

private def highPairA (r i j : ℕ) : ℝ :=
  ((r + 1).choose i : ℝ) * (r - 1).choose j

private def highPairB (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ) * r.choose j

private def highPairC (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ) * (r - 1).choose j

private def binomialConvolutionAt (u v k i : ℕ) : ℝ :=
  if i ≤ k then (u.choose i : ℝ) * v.choose (k - i) else 0

private def highA (r k i : ℕ) : ℝ := binomialConvolutionAt (r + 1) (r - 1) k i
private def highB (r k i : ℕ) : ℝ := binomialConvolutionAt r r k i
theorem highPairA_nonneg (r i j : ℕ) : 0 ≤ highPairA r i j := by
  unfold highPairA
  positivity

theorem highPairB_nonneg (r i j : ℕ) : 0 ≤ highPairB r i j := by
  unfold highPairB
  positivity

theorem highPairC_nonneg (r i j : ℕ) : 0 ≤ highPairC r i j := by
  unfold highPairC
  positivity

theorem binomialConvolutionAt_nonneg (u v k i : ℕ) :
    0 ≤ binomialConvolutionAt u v k i := by
  unfold binomialConvolutionAt
  split_ifs <;> positivity

theorem high_choose_down (r j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * ((r - 1).choose j : ℝ) =
      ((r : ℝ) - j) * (r.choose j : ℝ) := by
  by_cases hj : j ≤ r
  · have hnat : (r - 1).choose j * r = r.choose j * (r - j) := by
      simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r - 1) j
    have hreal : ((r - 1).choose j : ℝ) * (r : ℝ) =
        (r.choose j : ℝ) * ((r : ℝ) - j) := by exact_mod_cast hnat
    nlinarith only [hreal]
  · have hjr : r < j := Nat.lt_of_not_ge hj
    have hprev : r - 1 < j := (Nat.sub_le r 1).trans_lt hjr
    simp [Nat.choose_eq_zero_of_lt hjr, Nat.choose_eq_zero_of_lt hprev]

theorem highPairC_reflected_difference (r i j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * (highPairC r i j - highPairC r j i) =
      ((i : ℝ) - j) * highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) -
        (r.choose j : ℝ) * ((r : ℝ) * ((r - 1).choose i : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr, high_choose_down r i hr]; ring

theorem highPairC_reflected_order (r i j : ℕ) (hr : 1 ≤ r) (hij : i ≤ j) :
    highPairC r i j ≤ highPairC r j i := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hd := highPairC_reflected_difference r i j hr
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hij') (highPairB_nonneg r i j)
  apply (mul_le_mul_iff_right₀ hr0).mp
  nlinarith only [hd, hnonpos]

theorem highPairC_reflected_power_nonneg (r i j p : ℕ) (hr : 1 ≤ r) :
    0 ≤ ((i : ℝ) - j) * (highPairC r i j ^ p - highPairC r j i ^ p) := by
  by_cases hij : i ≤ j
  · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hp := pow_le_pow_left₀ (highPairC_nonneg r i j)
      (highPairC_reflected_order r i j hr hij) p
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij') (sub_nonpos.mpr hp)
  · have hji : j ≤ i := (Nat.lt_of_not_ge hij).le
    have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
    have hp := pow_le_pow_left₀ (highPairC_nonneg r j i)
      (highPairC_reflected_order r j i hr hji) p
    exact mul_nonneg (sub_nonneg.mpr hji') (sub_nonneg.mpr hp)

theorem highPairC_weighted_mean (r k p : ℕ) (hr : 1 ≤ r) :
    (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p := by
  have hswap :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.2 q.1 ^ p) =
      -(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p := by
        simpa only [Prod.fst_swap, Prod.snd_swap] using
          (Finset.Nat.sum_antidiagonal_swap (n := k)
            (f := fun q => ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p))
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro q hq
        ring
  have hnonneg : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * (highPairC r q.1 q.2 ^ p - highPairC r q.2 q.1 ^ p) := by
    exact Finset.sum_nonneg (fun q _ => highPairC_reflected_power_nonneg r q.1 q.2 p hr)
  simp_rw [mul_sub] at hnonneg
  rw [Finset.sum_sub_distrib, hswap] at hnonneg
  have hcenter : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p := by linarith
  have htotal : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) =
      2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
        (k : ℝ) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : (q.1 : ℝ) + q.2 = k := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [← hq']
    ring
  rw [htotal] at hcenter
  linarith

private theorem high_sum_range_eq_of_support (f : ℕ → ℝ) (n m : ℕ)
    (hn : ∀ i : ℕ, n ≤ i → f i = 0) (hm : ∀ i : ℕ, m ≤ i → f i = 0) :
    (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range m, f i := by
  rcases le_total n m with hnm | hmn
  · apply Finset.sum_subset (Finset.range_mono hnm)
    intro i hi hin
    exact hn i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))
  · symm
    apply Finset.sum_subset (Finset.range_mono hmn)
    intro i hi hin
    exact hm i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))

theorem binomialConvolution_power_sum (u v k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, ((u.choose q.1 : ℝ) * v.choose q.2) ^ p := by
  have hp0 : p ≠ 0 := by omega
  have hcut : (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
      ∑ i ∈ Finset.range (k + 1), binomialConvolutionAt u v k i ^ p := by
    apply high_sum_range_eq_of_support
    · intro i hi
      unfold binomialConvolutionAt
      split_ifs
      · simp [Nat.choose_eq_zero_of_lt (by omega : u < i), hp0]
      · simp [hp0]
    · intro i hi
      simp [binomialConvolutionAt, show ¬i ≤ k by omega, hp0]
  rw [hcut, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp [binomialConvolutionAt, show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi)]

theorem highA_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
  simpa only [highA, highPairA, Nat.add_assoc] using
    binomialConvolution_power_sum (r + 1) (r - 1) k p hp

theorem highB_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p :=
  binomialConvolution_power_sum r r k p hp

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

private def strongIncrementP (r l : ℕ) (a : ℝ) : ℝ :=
  ((r : ℝ) + 1) ^ l * (denominator l a (r + 1) - denominator l a r) *
      denominator l a (r - 1) -
    (r : ℝ) ^ l * (denominator l a r - denominator l a (r - 1)) * denominator l a r

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby
open scoped BigOperators Polynomial

theorem actual_turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).coeff k = (n.choose k : ℝ)^l := by
  classical
  by_cases hk : k < n+1
  · simp [turanPoly, Polynomial.coeff_monomial, hk]
  · have hnk : n < k := by omega
    simp [turanPoly, Polynomial.coeff_monomial, hk, Nat.choose_eq_zero_of_lt hnk,
      zero_pow (show l ≠ 0 by omega)]

theorem actual_turanPoly_degree (l n : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [actual_turanPoly_coeff l n k hl, Nat.choose_eq_zero_of_lt hk]
  simp [zero_pow (show l ≠ 0 by omega)]

theorem actual_turanPoly_eval (l n : ℕ) (a : ℝ) :
    (turanPoly l n).eval (a^l) = denominator l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    denominator, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

private def strongIncrementPolynomial (r l : ℕ) : ℝ[X] :=
  Polynomial.C (((r:ℝ)+1)^l) * (turanPoly l (r+1) * turanPoly l (r-1)) -
    Polynomial.C ((r:ℝ)^l) * (turanPoly l r * turanPoly l r) -
    Polynomial.C (((r:ℝ)+1)^l-(r:ℝ)^l) * (turanPoly l r * turanPoly l (r-1))

theorem strongIncrementPolynomial_coeff (r l k : ℕ) (hl : 1 ≤ l) :
    (strongIncrementPolynomial r l).coeff k =
      ((r:ℝ)+1)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ l) -
      (r:ℝ)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ l) -
      (((r:ℝ)+1)^l-(r:ℝ)^l) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ l) := by
  simp only [strongIncrementPolynomial, Polynomial.coeff_sub]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_mul, actual_turanPoly_coeff _ _ _ hl,
    highPairA, highPairB, highPairC, mul_pow]

theorem strongIncrementPolynomial_degree (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (strongIncrementPolynomial r l).natDegree ≤ 2*r := by
  have h1 := actual_turanPoly_degree l (r+1) hl
  have h2 := actual_turanPoly_degree l (r-1) hl
  have h3 := actual_turanPoly_degree l r hl
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply Polynomial.natDegree_mul_le.trans
      omega
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply Polynomial.natDegree_mul_le.trans
      omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    omega

theorem strongIncrementPolynomial_eval (r l : ℕ) (a : ℝ) :
    (strongIncrementPolynomial r l).eval (a^l) = strongIncrementP r l a := by
  simp only [strongIncrementPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, actual_turanPoly_eval, strongIncrementP]
  ring

theorem strongIncrementP_one_nonneg (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ strongIncrementP r 1 a := by
  have hprev : denominator 1 a r = (1+a) * denominator 1 a (r-1) := by
    simp only [denominator_one]
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hnext : denominator 1 a (r+1) = (1+a) * denominator 1 a r := by
    simp only [denominator_one, pow_succ']
  have hid : strongIncrementP r 1 a = a * denominator 1 a r * denominator 1 a (r-1) := by
    unfold strongIncrementP
    simp only [pow_one]
    rw [hnext, hprev]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg ha (denominator_pos 1 a ha r).le)
    (denominator_pos 1 a ha (r-1)).le

end GPAlpha.GlasbyA

end

end

section

namespace GPAlpha.GlasbyA

private theorem young_one_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
      ((k : ℝ) + 1) * x * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
        ((k : ℝ) + 1) * x * y ^ k) +
        ((k : ℝ) + 1) * (x - y) ^ 2 * y ^ k := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_one (p : ℕ) (hp : 1 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
  have h := young_one_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one, pow_add] at *
  nlinarith only [h]

private theorem young_square_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
      ((k : ℝ) + 2) * x ^ 2 * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
        ((k : ℝ) + 2) * x ^ 2 * y ^ k) +
        (x - y) ^ 2 * y ^ k * (((k : ℝ) + 2) * x + ((k : ℝ) + 1) * y) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_square (p : ℕ) (hp : 2 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 2) * (x ^ 2 - y ^ 2) ≤ 2 * (x ^ p - y ^ p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
  have h := young_square_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

private theorem young_fourth_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
      ((k : ℝ) + 4) * x ^ 4 * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
        ((k : ℝ) + 4) * x ^ 4 * y ^ k) +
        (x - y) ^ 2 * y ^ k *
          (((k : ℝ) + 4) * x ^ 3 + ((k : ℝ) + 3) * x ^ 2 * y +
            ((k : ℝ) + 2) * x * y ^ 2 + ((k : ℝ) + 1) * y ^ 3) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_fourth (p : ℕ) (hp : 4 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 4) * (x ^ 4 - y ^ 4) ≤ 4 * (x ^ p - y ^ p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 4 := ⟨p - 4, by omega⟩
  have h := young_fourth_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

theorem four_power_sum_le_of_sq_prefix (p : ℕ) (hp : 2 ≤ p)
    (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2) (hy34 : y4 ≤ y3)
    (h1 : y1 ^ 2 ≤ x1 ^ 2)
    (h2 : y1 ^ 2 + y2 ^ 2 ≤ x1 ^ 2 + x2 ^ 2)
    (h3 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
    (h4 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 ≤
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) :
    y1 ^ p + y2 ^ p + y3 ^ p + y4 ^ p ≤ x1 ^ p + x2 ^ p + x3 ^ p + x4 ^ p := by
  let w1 := (p : ℝ) * y1 ^ (p - 2)
  let w2 := (p : ℝ) * y2 ^ (p - 2)
  let w3 := (p : ℝ) * y3 ^ (p - 2)
  let w4 := (p : ℝ) * y4 ^ (p - 2)
  have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw34 : 0 ≤ w3 - w4 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy4 hy34 _) (Nat.cast_nonneg p))
  have hw4 : 0 ≤ w4 := by dsimp [w4]; positivity
  have hs : 0 ≤ w1 * (x1 ^ 2 - y1 ^ 2) + w2 * (x2 ^ 2 - y2 ^ 2) +
      w3 * (x3 ^ 2 - y3 ^ 2) + w4 * (x4 ^ 2 - y4 ^ 2) := by
    have hpos := add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg hw12 (sub_nonneg.mpr h1))
          (mul_nonneg hw23 (sub_nonneg.mpr h2)))
        (mul_nonneg hw34 (sub_nonneg.mpr h3)))
      (mul_nonneg hw4 (sub_nonneg.mpr h4))
    convert hpos using 1 <;> first | ring | rfl
  dsimp [w1, w2, w3, w4] at hs
  have ht1 := pow_tangent_square p hp x1 y1 hx1 hy1
  have ht2 := pow_tangent_square p hp x2 y2 hx2 hy2
  have ht3 := pow_tangent_square p hp x3 y3 hx3 hy3
  have ht4 := pow_tangent_square p hp x4 y4 hx4 hy4
  linarith

theorem three_weighted_power_le_of_fourth_prefix (p : ℕ) (hp : 4 ≤ p)
    (a b c x1 x2 x3 y1 y2 y3 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2)
    (h1 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4))
    (h2 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4))
    (h3 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4) + c * (x3 ^ 4 - y3 ^ 4)) :
    a * y1 ^ p + b * y2 ^ p + c * y3 ^ p ≤
      a * x1 ^ p + b * x2 ^ p + c * x3 ^ p := by
  let w1 := (p : ℝ) * y1 ^ (p - 4)
  let w2 := (p : ℝ) * y2 ^ (p - 4)
  let w3 := (p : ℝ) * y3 ^ (p - 4)
  have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw3 : 0 ≤ w3 := by dsimp [w3]; positivity
  have hs : 0 ≤ w1 * (a * (x1 ^ 4 - y1 ^ 4)) + w2 * (b * (x2 ^ 4 - y2 ^ 4)) +
      w3 * (c * (x3 ^ 4 - y3 ^ 4)) := by
    have hpos := add_nonneg (add_nonneg (mul_nonneg hw12 h1) (mul_nonneg hw23 h2))
      (mul_nonneg hw3 h3)
    convert hpos using 1 <;> first | ring | rfl
  dsimp [w1, w2, w3] at hs
  have ht1 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x1 y1 hx1 hy1) ha
  have ht2 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x2 y2 hx2 hy2) hb
  have ht3 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x3 y3 hx3 hy3) hc
  nlinarith only [hs, ht1, ht2, ht3]

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

private def ringHigh (r u v : ℝ) : ℝ := (r + 1) ^ 2 * u / (r * (v + 1))

private def ringLow (r u v : ℝ) : ℝ := (r + 1) ^ 2 * v / (r * (u + 1))

private def pairRatio (u v : ℝ) : ℝ := u ^ 2 / (v + 1) ^ 2 + v ^ 2 / (u + 1) ^ 2

theorem pairRatio_imbalance_lower (r w t : ℝ) (hr : 1 ≤ r)
    (hw : r / 2 ≤ w) (hwr : w ≤ r) (ht : 0 ≤ t) (htr : t ≤ r - w) :
    2 * (2 * r + 1) * t ^ 2 ≤
      (r + 1) ^ 4 * (pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2) := by
  have hr0 : 0 ≤ r := by linarith
  have hw0 : 0 ≤ w := by linarith
  have htw : t ≤ w := by linarith
  let a : ℝ := w + 1
  let C : ℝ := 2 * w + 1
  let D : ℝ := a ^ 2 * (a ^ 2 - t ^ 2) ^ 2
  let N : ℝ := 2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1) + t ^ 2)
  have ha : 0 < a := by dsimp [a]; linarith
  have hma : 0 < w - t + 1 := by linarith
  have hpa : 0 < w + t + 1 := by linarith
  have hat : 0 < a ^ 2 - t ^ 2 := by dsimp [a]; nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hDfactor : D = (w + 1) ^ 2 * (w - t + 1) ^ 2 * (w + t + 1) ^ 2 := by
    dsimp [D, a]
    ring
  have hid :
      pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2 = N / D := by
    rw [hDfactor]
    dsimp [pairRatio, N, a, C]
    field_simp [ne_of_gt (show 0 < w + 1 by linarith), ne_of_gt hma, ne_of_gt hpa]
    ring
  have hsq : (a ^ 2 - t ^ 2) ^ 2 ≤ a ^ 4 := by
    have h := pow_le_pow_left₀ hat.le
      (show a ^ 2 - t ^ 2 ≤ a ^ 2 by nlinarith [sq_nonneg t]) 2
    nlinarith only [h]
  have haA : a ≤ r + 1 := by dsimp [a]; linarith
  have hp4 : a ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ ha.le haA 4
  have hDbound : D ≤ (r + 1) ^ 4 * a ^ 2 := by
    calc
      D ≤ a ^ 2 * a ^ 4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
      _ ≤ a ^ 2 * (r + 1) ^ 4 := mul_le_mul_of_nonneg_left hp4 (sq_nonneg a)
      _ = _ := by ring
  have hcoef : 2 * r + 1 ≤ C * (4 * w + 1) := by
    dsimp [C]
    nlinarith
  have hm : (2 * r + 1) * D ≤
      (C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2) :=
    mul_le_mul hcoef hDbound hD.le (by dsimp [C]; positivity)
  have hND : 2 * (2 * r + 1) * t ^ 2 * D ≤ (r + 1) ^ 4 * N := by
    calc
      _ = (2 * t ^ 2) * ((2 * r + 1) * D) := by ring
      _ ≤ (2 * t ^ 2) *
          ((C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (r + 1) ^ 4 * (2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1))) := by ring
      _ ≤ (r + 1) ^ 4 * N := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg t)) (by dsimp [C]; positivity)
  rw [hid, ← mul_div_assoc]
  exact (le_div_iff₀ hD).2 hND

theorem balanced_low_polynomial_nonneg (r w : ℝ) (hr : 1 ≤ r)
    (hw : 2 * r / 3 ≤ w) (hwr : w ≤ r) :
    0 ≤ (r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
      (2 * r + 1) * w ^ 2 * (w + 1) ^ 2 := by
  let z : ℝ := w - 2 * r / 3
  let G : ℝ := (2 * r + 1) * w ^ 3 + (2 * r ^ 2 + 5 * r + 2) * w ^ 2 -
    (2 * r ^ 3 + r ^ 2) * w - r ^ 3
  have hr0 : 0 ≤ r := by linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hGid : G =
      (2 * r + 1) * z ^ 3 + (6 * r ^ 2 + 7 * r + 2) * z ^ 2 +
      (10 * r ^ 3 / 3 + 7 * r ^ 2 + 8 * r / 3) * z +
      4 * r ^ 4 / 27 + 23 * r ^ 3 / 27 + 8 * r ^ 2 / 9 := by
    dsimp [G, z]
    ring
  have hG : 0 ≤ G := by rw [hGid]; positivity
  have h := mul_nonneg (sub_nonneg.mpr hwr) hG
  convert h using 1 <;> first | (dsimp only [G]; ring) | ring | rfl

theorem low_ring_total_sq (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r) (hlo : 4 * r / 3 ≤ u + v) :
    2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  let w : ℝ := (u + v) / 2
  let t : ℝ := (u - v) / 2
  have hw : 2 * r / 3 ≤ w := by dsimp [w]; linarith
  have hwr : w ≤ r := by dsimp [w]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htr : t ≤ r - w := by dsimp [t, w]; linarith
  have he1 : w + t = u := by dsimp [w, t]; ring
  have he2 : w - t = v := by dsimp [w, t]; ring
  have hw0 : 0 < w + 1 := by linarith
  have hi := pairRatio_imbalance_lower r w t hr (by linarith) hwr ht htr
  rw [he1, he2] at hi
  have hb := balanced_low_polynomial_nonneg r w hr hw hwr
  have hb' : 0 ≤ (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
      2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 := by
    have hid :
        (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
            2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 =
          2 * ((r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
            (2 * r + 1) * w ^ 2 * (w + 1) ^ 2) / (w + 1) ^ 2 := by
      field_simp [ne_of_gt hw0]
    rw [hid]
    exact div_nonneg (by positivity) (sq_nonneg _)
  have huv : u ^ 2 + v ^ 2 = 2 * w ^ 2 + 2 * t ^ 2 := by
    dsimp [w, t]
    ring
  have hF : 0 ≤ (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
      (2 * r + 1) * (u ^ 2 + v ^ 2) := by
    rw [huv]
    nlinarith only [hi, hb']
  have hgap :
      (ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 -
        (2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2)) * r ^ 2 =
      (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
        (2 * r + 1) * (u ^ 2 + v ^ 2) := by
    dsimp [ringHigh, ringLow, pairRatio]
    field_simp [ne_of_gt hr0, ne_of_gt (show 0 < u + 1 by linarith),
      ne_of_gt (show 0 < v + 1 by linarith)]
    ring
  rw [← hgap] at hF
  have h := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr0)).mp hF
  exact sub_nonneg.mp h

theorem low_ring_main_sum (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (_hur : u ≤ r) (hlo : r ≤ u + v) :
    2 * r ≤ ringHigh r u v + ringLow r u v := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hu1 : 0 < u + 1 := by linarith
  have hv1 : 0 < v + 1 := by linarith
  have huv1 : 0 < u + v + 2 := by linarith
  have hrat : 2 * (u + v) / (u + v + 2) ≤ u / (v + 1) + v / (u + 1) := by
    apply (div_le_iff₀ huv1).2
    have hid : (u / (v + 1) + v / (u + 1)) * (u + v + 2) - 2 * (u + v) =
        (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by
      field_simp [ne_of_gt hu1, ne_of_gt hv1]
      ring
    have hn : 0 ≤ (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by positivity
    rw [← hid] at hn
    linarith
  have hscale : 2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := by
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hr0 huv1)).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * r + 1 by linarith) (sub_nonneg.mpr hlo)]
  calc
    2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := hscale
    _ ≤ ((r + 1) ^ 2 / r) * (u / (v + 1) + v / (u + 1)) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = ringHigh r u v + ringLow r u v := by
      dsimp [ringHigh, ringLow]
      field_simp [ne_of_gt hr0, ne_of_gt hu1, ne_of_gt hv1]

theorem low_ring_square_prefixes (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
    r ^ 2 ≤ ringHigh r u v ^ 2 ∧
    r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 ∧
    r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 ∧
    r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hsum := low_ring_main_sum r u v hr hv hvu (by linarith) (by linarith)
  have hXY : ringLow r u v ≤ ringHigh r u v := by
    dsimp [ringLow, ringHigh]
    apply (div_le_div_iff₀ (mul_pos hr0 (by linarith))
      (mul_pos hr0 (by linarith))).2
    have hbase : v * (v + 1) ≤ u * (u + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u + v + 1 by linarith)]
    have hm := mul_le_mul_of_nonneg_left hbase
      (show 0 ≤ (r + 1) ^ 2 * r by positivity)
    convert hm using 1 <;> ring
  have hX : r ≤ ringHigh r u v := by linarith
  have h1 : r ^ 2 ≤ ringHigh r u v ^ 2 :=
    pow_le_pow_left₀ hr0.le hX 2
  have h2 : r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * r by linarith) hsum 2
    nlinarith [sq_nonneg (ringHigh r u v - ringLow r u v)]
  have htotal := low_ring_total_sq r u v hr hv hvu (by linarith) hlo
  have hsmall : v ^ 2 ≤ ((r + 1) * v / r) ^ 2 := by
    apply pow_le_pow_left₀ hv _ 2
    apply (le_div_iff₀ hr0).2
    nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · nlinarith only [htotal, hsmall]
  · nlinarith only [htotal]

theorem low_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
    r ^ p + r ^ p + ((r + 1) * u / r) ^ p + ((r + 1) * v / r) ^ p ≤
      ringHigh r u v ^ p + ringLow r u v ^ p + u ^ p + v ^ p := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  obtain ⟨h1, h2, h3, h4⟩ := low_ring_square_prefixes r u v hr hv hvu hur hlo
  apply four_power_sum_le_of_sq_prefix p hp
    (ringHigh r u v) (ringLow r u v) u v
    r r ((r + 1) * u / r) ((r + 1) * v / r)
    (by dsimp [ringHigh]; positivity) (by dsimp [ringLow]; positivity) hu0 hv
    hr0.le hr0.le (by positivity) (by positivity) le_rfl ?_ ?_ h1 h2 h3 h4
  · apply (div_le_iff₀ hr0).2
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith)
      (show 0 ≤ r - 1 - u by linarith)]
  · exact (div_le_div_iff_of_pos_right hr0).2
      (mul_le_mul_of_nonneg_left hvu (by linarith))

private def boundaryRingHigh (r v : ℝ) : ℝ := (r + 1) ^ 2 / (v + 1)

private def boundaryRingMid (r v : ℝ) : ℝ := (r + 1) * v / r

theorem boundary_ring_square_prefixes (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
    (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + r ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 + r ^ 2 ≤
      boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ≤
      boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hv1 : 0 < v + 1 := by linarith
  have hX : r + 1 ≤ boundaryRingHigh r v := by
    dsimp [boundaryRingHigh]
    apply (le_div_iff₀ hv1).2
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - v by linarith)]
  have hY : v ≤ boundaryRingMid r v := by
    dsimp [boundaryRingMid]
    apply (le_div_iff₀ hr0).2
    nlinarith
  have hYsq : v ^ 2 ≤ boundaryRingMid r v ^ 2 := pow_le_pow_left₀ hv hY 2
  have hpow : (v + 1) ^ 2 ≤ (r + 1) ^ 2 :=
    pow_le_pow_left₀ hv1.le (by linarith) 2
  have hratio : 1 ≤ (r + 1) ^ 2 / (v + 1) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv1)).2
    simpa only [one_mul] using hpow
  have hbracket : 0 ≤ (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v) := by
    have h := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ r + v + 2 by linarith)
    rw [show (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 =
      ((r + 1) ^ 2 / (v + 1) ^ 2) * (r + v + 2) by ring]
    nlinarith only [h]
  have htotal : (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + v ^ 2 := by
    have h := mul_nonneg (show 0 ≤ r - v by linarith) hbracket
    have hid : boundaryRingHigh r v ^ 2 + v ^ 2 - (r + 1) ^ 2 - r ^ 2 =
        (r - v) * ((r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v)) := by
      dsimp [boundaryRingHigh]
      field_simp [ne_of_gt hv1]
      ring
    rw [← hid] at h
    linarith only [h]
  have h1 : (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 :=
    pow_le_pow_left₀ (by linarith) hX 2
  refine ⟨h1, add_le_add h1 le_rfl, ?_, ?_⟩
  · nlinarith only [htotal, hYsq]
  · nlinarith only [htotal]

theorem boundary_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
    (r + 1) ^ p + r ^ p + r ^ p + boundaryRingMid r v ^ p ≤
      boundaryRingHigh r v ^ p + r ^ p + boundaryRingMid r v ^ p + v ^ p := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := boundary_ring_square_prefixes r v hr hv hvr
  apply four_power_sum_le_of_sq_prefix p hp
    (boundaryRingHigh r v) r (boundaryRingMid r v) v
    (r + 1) r r (boundaryRingMid r v)
    (by dsimp [boundaryRingHigh]; positivity) hr0.le
    (by dsimp [boundaryRingMid]; positivity) hv
    (by linarith) hr0.le hr0.le (by dsimp [boundaryRingMid]; positivity)
    (by linarith) le_rfl ?_ h1 h2 h3 h4
  dsimp [boundaryRingMid]
  apply (div_le_iff₀ hr0).2
  nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - 1 - v by linarith)]

theorem ringHigh_boundary (r v : ℝ) (hr : 1 ≤ r) (hv : 0 ≤ v) :
    ringHigh r r v = boundaryRingHigh r v := by
  dsimp [ringHigh, boundaryRingHigh]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < v + 1 by linarith)]

theorem ringLow_boundary (r v : ℝ) (hr : 1 ≤ r) (_hv : 0 ≤ v) :
    ringLow r r v = boundaryRingMid r v := by
  dsimp [ringLow, boundaryRingMid]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < r + 1 by linarith)]

end GPAlpha.GlasbyA

end

end

section

namespace GPAlpha.GlasbyA

open scoped BigOperators

theorem low_choose_up (r i : ℕ) :
    ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
  have h := high_choose_down (r + 1) i (by omega)
  simpa using h.symm

theorem low_pairC_mul (r i j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * highPairC r i j = ((r : ℝ) - j) * highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr]; ring

theorem low_pairA_mul (r i j : ℕ) :
    ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
  unfold highPairA highPairC
  calc
    _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
        ((r - 1).choose j : ℝ) := by ring
    _ = _ := by rw [low_choose_up]; ring

theorem low_pairC_eq (r i j : ℕ) (hr : 1 ≤ r) :
    highPairC r i j = ((r : ℝ) - j) * highPairB r i j / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply (eq_div_iff hr0.ne').2
  calc
    _ = (r : ℝ) * highPairC r i j := by ring
    _ = _ := low_pairC_mul r i j hr

theorem low_pairA_eq (r i j : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    highPairA r i j = ((r : ℝ) + 1) * ((r : ℝ) - j) * highPairB r i j /
      ((r : ℝ) * ((r : ℝ) + 1 - i)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
  have hden : 0 < (r : ℝ) * ((r : ℝ) + 1 - i) :=
    mul_pos hr0 (by linarith)
  apply (eq_div_iff hden.ne').2
  calc
    _ = (r : ℝ) * (((r : ℝ) + 1 - i) * highPairA r i j) := by ring
    _ = (r : ℝ) * (((r : ℝ) + 1) * highPairC r i j) := by rw [low_pairA_mul]
    _ = ((r : ℝ) + 1) * ((r : ℝ) * highPairC r i j) := by ring
    _ = _ := by rw [low_pairC_mul r i j hr]; ring

private theorem low_pair_power_ordered (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hij : i ≤ j) (hlo : 3 * (i + j) ≤ 2 * r) :
    (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (highPairC r i j ^ p + highPairC r j i ^ p) ≤
      ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
  by_cases hk0 : i + j = 0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i
    subst j
    simp only [highPairA, highPairB, highPairC, Nat.choose_zero_right, Nat.cast_one,
      one_mul, one_pow]
    nlinarith
  have hi : i ≤ r := by omega
  have hj : j ≤ r := by omega
  let R : ℝ := r
  let U : ℝ := R - i
  let V : ℝ := R - j
  let b : ℝ := highPairB r i j
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hR0 : 0 < R := by linarith
  have hiR : (i : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hi
  have hjR : (j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hj
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hUV : 4 * R / 3 ≤ U + V := by
    have h : (3 : ℝ) * ((i : ℝ) + j) ≤ 2 * R := by dsimp [R]; exact_mod_cast hlo
    dsimp [U, V]
    linarith
  have hV : 0 ≤ V := by dsimp [V]; linarith
  have hVU : V ≤ U := by dsimp [U, V]; linarith
  have hUi : 0 < (r : ℝ) + 1 - i := by dsimp [R] at hiR; linarith
  have hVj : 0 < (r : ℝ) + 1 - j := by dsimp [R] at hjR; linarith
  have hswap : highPairB r j i = b := by dsimp [b, highPairB]; ring
  have hnorm :
      R ^ p + R ^ p + ((R + 1) * U / R) ^ p + ((R + 1) * V / R) ^ p ≤
        ringHigh R U V ^ p + ringLow R U V ^ p + U ^ p + V ^ p := by
    by_cases hi0 : i = 0
    · have hj1 : 1 ≤ j := by omega
      have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hU : U = R := by simp [U, hi0]
      have hVr : V ≤ R - 1 := by dsimp [V]; linarith
      have h := boundary_ring_power_sum p hp R V hR hV hVr
      have hcancel : (R + 1) * R / R = R + 1 := by field_simp [ne_of_gt hR0]
      rw [hU, ringHigh_boundary R V hR hV, ringLow_boundary R V hR hV, hcancel]
      convert h using 1 <;> dsimp [boundaryRingMid] <;> ring
    · have hi1 : 1 ≤ i := by omega
      have hi1R : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      exact low_ring_power_sum p hp R U V hR hV hVU (by dsimp [U]; linarith) hUV
  have hA : (R + 1) * highPairA r i j = ringLow R U V * b := by
    rw [low_pairA_eq r i j hr hi]
    dsimp [ringLow, R, U, V, b]
    have hUiN : (1 : ℝ) + r - i ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hUi, hUiN]
    ring_nf
    field_simp [hUiN]
    ring
  have hAr : (R + 1) * highPairA r j i = ringHigh R U V * b := by
    rw [low_pairA_eq r j i hr hj, hswap]
    dsimp [ringHigh, R, U, V, b]
    have hVjN : (1 : ℝ) + r - j ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hVj, hVjN]
    ring_nf
    field_simp [hVjN]
    ring
  have hC : R * highPairC r i j = V * b := by
    simpa only [R, V, b] using low_pairC_mul r i j hr
  have hCr : R * highPairC r j i = U * b := by
    have h := low_pairC_mul r j i hr
    rw [hswap] at h
    exact h
  have hCa : (R + 1) * highPairC r i j = ((R + 1) * V / R) * b := by
    rw [low_pairC_eq r i j hr]
    dsimp [R, V, b]
    ring
  have hCar : (R + 1) * highPairC r j i = ((R + 1) * U / R) * b := by
    rw [low_pairC_eq r j i hr, hswap]
    dsimp [R, U, b]
    ring
  have hm := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (highPairB_nonneg r i j) p)
  have hscaled :
      (R * highPairB r i j) ^ p + (R * highPairB r j i) ^ p +
        ((R + 1) * highPairC r i j) ^ p + ((R + 1) * highPairC r j i) ^ p ≤
      ((R + 1) * highPairA r i j) ^ p + ((R + 1) * highPairA r j i) ^ p +
        (R * highPairC r i j) ^ p + (R * highPairC r j i) ^ p := by
    rw [hswap, hCa, hCar, hA, hAr, hC, hCr]
    simp only [mul_pow] at *
    nlinarith only [hm]
  simp only [mul_pow] at hscaled
  nlinarith only [hscaled]

theorem low_pair_power (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hlo : 3 * (i + j) ≤ 2 * r) :
    (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (highPairC r i j ^ p + highPairC r j i ^ p) ≤
      ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
  rcases le_total i j with hij | hji
  · exact low_pair_power_ordered r i j p hr hp hij hlo
  · have h := low_pair_power_ordered r j i p hr hp hji (by omega)
    convert h using 1 <;> ring

theorem low_coefficient_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hk : 3 * k ≤ 2 * r) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  have hs := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k) (fun q hq =>
    low_pair_power r q.1 q.2 p hr hp (by
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega))
  have hAswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairA r q.1 q.2 ^ p))
  have hBswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairB r q.1 q.2 ^ p))
  have hCswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairC r q.1 q.2 ^ p))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    hAswap, hBswap, hCswap] at hs
  nlinarith only [hs]

theorem low_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r)
    (hlow : 3 * k ≤ 2 * r) (hp : 2 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) :=
  low_coefficient_power_sum r k p hr hp hlow

end GPAlpha.GlasbyA

end

section

namespace GPAlpha.GlasbyA

theorem two_weight_power_le (p : ℕ) (hp : 1 ≤ p)
    (w1 w2 α x y : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) (hsum : w1 + w2 = α) :
    (w1 * x + w2 * y) ^ p ≤
      α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) := by
  let z : ℝ := (w1 * x + w2 * y) / α
  have hz : 0 ≤ z :=
    div_nonneg (add_nonneg (mul_nonneg hw1 hx) (mul_nonneg hw2 hy)) hα.le
  have hmean : α * z = w1 * x + w2 * y := by
    dsimp [z]
    field_simp [hα.ne']
  have hbalance : w1 * (x - z) + w2 * (y - z) = 0 := by
    rw [← hsum] at hmean
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp x z hx hz) hw1
  have h2 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp y z hy hz) hw2
  have htangent :
      w1 * ((p : ℝ) * z ^ (p - 1) * (x - z)) +
        w2 * ((p : ℝ) * z ^ (p - 1) * (y - z)) = 0 := by
    calc
      _ = (p : ℝ) * z ^ (p - 1) *
          (w1 * (x - z) + w2 * (y - z)) := by ring
      _ = 0 := by rw [hbalance]; ring
  have hmoment : α * z ^ p ≤ w1 * x ^ p + w2 * y ^ p := by
    rw [← hsum]
    nlinarith only [h1, h2, htangent]
  have hexp : α ^ (p - 1) * α = α ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  calc
    (w1 * x + w2 * y) ^ p = (α * z) ^ p := by rw [hmean]
    _ = α ^ p * z ^ p := by rw [mul_pow]
    _ = α ^ (p - 1) * (α * z ^ p) := by rw [← mul_assoc, hexp]
    _ ≤ α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) :=
      mul_le_mul_of_nonneg_left hmoment (pow_nonneg hα.le (p - 1))

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

private def highAlpha (r : ℕ) : ℝ := 1 - 1 / ((r : ℝ) + 1) ^ 2
private def highBeta (r : ℕ) : ℝ := (r : ℝ) / ((r : ℝ) + 1)
private def highT (r i : ℕ) : ℝ :=
  (r : ℝ) * ((r : ℝ) + 1 - i) / ((r : ℝ) + 1) ^ 2
private def highS (r i : ℕ) : ℝ :=
  (r : ℝ) * ((i : ℝ) + 1) / ((r : ℝ) + 1) ^ 2

theorem highAlpha_pos (r : ℕ) (hr : 1 ≤ r) : 0 < highAlpha r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  have heq : highAlpha r = (r : ℝ) * ((r : ℝ) + 2) / ((r : ℝ) + 1) ^ 2 := by
    unfold highAlpha
    field_simp [hn]
    ring
  rw [heq]
  positivity

theorem highAlpha_le_one (r : ℕ) : highAlpha r ≤ 1 := by
  unfold highAlpha
  have h : 0 ≤ 1 / ((r : ℝ) + 1) ^ 2 := by positivity
  linarith

theorem highBeta_nonneg (r : ℕ) : 0 ≤ highBeta r := by
  unfold highBeta
  positivity

theorem highBeta_le_one (r : ℕ) : highBeta r ≤ 1 := by
  unfold highBeta
  apply (div_le_one (by positivity)).2
  linarith

theorem highT_nonneg (r i : ℕ) (hi : i ≤ r) : 0 ≤ highT r i := by
  have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
  unfold highT
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (sq_nonneg _)

theorem highS_nonneg (r i : ℕ) : 0 ≤ highS r i := by
  unfold highS
  positivity

theorem high_row_mass (r i : ℕ) : highT r i + highS r i = highAlpha r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highS highAlpha
  field_simp [hn]
  ring

theorem high_first_column (r : ℕ) : highT r 0 = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highBeta
  norm_num only [Nat.cast_zero, sub_zero]
  field_simp [hn]

theorem high_last_column (r : ℕ) : highS r r = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highS highBeta
  field_simp [hn]

theorem high_inner_column (r i : ℕ) : highT r (i + 1) + highS r i = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highS highBeta
  push_cast
  field_simp [hn]
  ring

theorem high_band_raw_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    ((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1) =
      ((r : ℝ) + 1) * highB r k i := by
  have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
  have hup : ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
    have h : (r.choose i : ℝ) * ((r : ℝ) + 1) =
        ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
      exact_mod_cast Nat.choose_mul_succ_eq r i
    nlinarith only [h]
  have hright : ((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_one_mul_choose_eq r i)
    push_cast at h
    nlinarith only [h]
  by_cases hik : i ≤ k
  · by_cases hik1 : i + 1 ≤ k
    · have hidx : k - (i + 1) + 1 = k - i := by omega
      have hnat := Nat.choose_succ_succ' (r - 1) (k - (i + 1))
      rw [Nat.sub_add_cancel hr, hidx] at hnat
      have hpas : (r.choose (k - i) : ℝ) =
          ((r - 1).choose (k - i) : ℝ) + (r - 1).choose (k - (i + 1)) := by
        exact_mod_cast hnat.trans (Nat.add_comm _ _)
      simp only [highA, highB, binomialConvolutionAt, hik, hik1, ↓reduceIte]
      calc
        _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
              ((r - 1).choose (k - i) : ℝ) +
            (((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ)) *
              ((r - 1).choose (k - (i + 1)) : ℝ) := by ring
        _ = _ := by rw [hup, hright, hpas]; ring
    · have hki : k = i := by omega
      subst k
      simpa [highA, highB, binomialConvolutionAt] using hup
  · have hik1 : ¬i + 1 ≤ k := by omega
    simp [highA, highB, binomialConvolutionAt, hik, hik1]

theorem high_band_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    (r : ℝ) * highB r k i =
      highT r i * (((r : ℝ) + 1) * highA r k i) +
        highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  have hraw := high_band_raw_identity r k i hr hi
  calc
    _ = (r : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) * highB r k i) := by
      field_simp [hn]
    _ = (r : ℝ) / ((r : ℝ) + 1) *
        (((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1)) := by
      rw [hraw]
    _ = _ := by
      unfold highT highS
      field_simp [hn]

theorem high_band_sum (r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (r + 1), (highT r i * f i + highS r i * f (i + 1))) =
      highBeta r * (∑ i ∈ Finset.range (r + 2), f i) := by
  have hinner :
      (∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
        (∑ i ∈ Finset.range r, highS r i * f (i + 1)) =
      highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← add_mul, high_inner_column]
  calc
    _ =
        ((∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
          (∑ i ∈ Finset.range r, highS r i * f (i + 1))) +
        highT r 0 * f 0 + highS r r * f (r + 1) := by
      rw [Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun i => highT r i * f i) r,
        Finset.sum_range_succ (fun i => highS r i * f (i + 1)) r]
      ring
    _ = highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) +
        highBeta r * f 0 + highBeta r * f (r + 1) := by
      rw [hinner, high_first_column, high_last_column]
    _ = _ := by
      rw [Finset.sum_range_succ f (r + 1), Finset.sum_range_succ' f r]
      ring

theorem high_array_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) ≤
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
  have hrow (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
      ((r : ℝ) * highB r k i) ^ p ≤ highAlpha r ^ (p - 1) *
        (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
          highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p) := by
    have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [high_band_identity r k i hr hir]
    apply two_weight_power_le p hp
    · exact highT_nonneg r i hir
    · exact highS_nonneg r i
    · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
    · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
    · exact highAlpha_pos r hr
    · exact high_row_mass r i
  have hsum := Finset.sum_le_sum hrow
  have hleft : (∑ i ∈ Finset.range (r + 1), ((r : ℝ) * highB r k i) ^ p) =
      (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) := by
    simp only [mul_pow, ← Finset.mul_sum]
  have hright :
      (∑ i ∈ Finset.range (r + 1), highAlpha r ^ (p - 1) *
        (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
          highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p)) =
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
    rw [← Finset.mul_sum, high_band_sum r (fun i => (((r : ℝ) + 1) * highA r k i) ^ p)]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [hleft, hright] at hsum
  exact hsum

theorem high_binomial_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) ≤
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  have h := high_array_contraction r k p hr hp
  rw [highB_power_sum r k p hp, highA_power_sum r k p hp] at h
  exact h

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

private def highEta (r k : ℕ) : ℝ :=
  ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2)

private def highEtaSlope (r k : ℕ) : ℝ :=
  ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2) ^ 2

theorem highEta_den_pos (r k : ℕ) (hk : k ≤ 2 * r) :
    0 < (r : ℝ) + 1 - (k : ℝ) / 2 := by
  have hk' : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hk
  linarith

theorem highEta_nonneg (r k : ℕ) (hk : k ≤ 2 * r) : 0 ≤ highEta r k :=
  (div_pos (by positivity) (highEta_den_pos r k hk)).le

theorem highEtaSlope_nonneg (r k : ℕ) : 0 ≤ highEtaSlope r k := by
  unfold highEtaSlope
  positivity

theorem highEta_lower (r k : ℕ) (hk : k ≤ 2 * r) (hhigh : 2 * r ≤ 3 * k) :
    3 * ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1) + 1) ≤ highEta r k := by
  have hden := highEta_den_pos r k hk
  have hhigh' : 2 * (r : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hhigh
  have hn : 0 ≤ (r : ℝ) + 1 := by positivity
  have hbase : 3 * ((r : ℝ) + 1 - (k : ℝ) / 2) ≤ 2 * ((r : ℝ) + 1) + 1 := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hbase hn
  unfold highEta
  apply (div_le_div_iff₀ (by positivity) hden).2
  nlinarith only [hm]

theorem highPairA_C_identity (r i j : ℕ) (hi : i ≤ r) :
    ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
  have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
  have hreal : (r.choose i : ℝ) * ((r : ℝ) + 1) =
      ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
    exact_mod_cast Nat.choose_mul_succ_eq r i
  have hm := congrArg (fun z : ℝ => z * ((r - 1).choose j : ℝ)) hreal
  unfold highPairA highPairC
  nlinarith only [hm]

private theorem high_reciprocal_tangent (n t i : ℝ) (hn : 0 ≤ n) (hden : n - t ≠ 0) :
    (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) ≤ n := by
  have hid : n - (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) =
      n * (i - t) ^ 2 / (n - t) ^ 2 := by
    field_simp [hden]
    ring
  have hpos : 0 ≤ n * (i - t) ^ 2 / (n - t) ^ 2 := by positivity
  rw [← hid] at hpos
  linarith

theorem highPairA_C_tangent (r k i j : ℕ) (hk : k ≤ 2 * r) (hi : i ≤ r) :
    (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ≤
      highPairA r i j := by
  have hden := highEta_den_pos r k hk
  have hni : 0 < (r : ℝ) + 1 - i := by
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
    linarith
  have hs := high_reciprocal_tangent ((r : ℝ) + 1) ((k : ℝ) / 2) i
    (by positivity) hden.ne'
  have hm := mul_le_mul_of_nonneg_right hs (highPairC_nonneg r i j)
  have heq := highPairA_C_identity r i j hi
  apply (mul_le_mul_iff_right₀ hni).mp
  unfold highEta highEtaSlope
  nlinarith only [hm, heq]

theorem highPairA_C_weighted_tangent (r k i j p : ℕ) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ^ p ≤
      highPairA r i j * highPairC r i j ^ (p - 1) := by
  have hp0 : p ≠ 0 := by omega
  by_cases hi : i ≤ r
  · have h := mul_le_mul_of_nonneg_right (highPairA_C_tangent r k i j hk hi)
      (pow_nonneg (highPairC_nonneg r i j) (p - 1))
    have hpow : highPairC r i j * highPairC r i j ^ (p - 1) = highPairC r i j ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    simpa only [mul_assoc, hpow] using h
  · have hc0 : highPairC r i j = 0 := by
      simp [highPairC, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    rw [hc0, zero_pow hp0, mul_zero]
    exact mul_nonneg (highPairA_nonneg r i j) (pow_nonneg (by norm_num) _)

theorem high_mixed_sum_ge_eta (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 * highPairC r q.1 q.2 ^ (p - 1) := by
  have hpoint := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k)
    (fun q _ => highPairA_C_weighted_tangent r k q.1 q.2 p hk hp)
  have hre :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        (highEta r k + highEtaSlope r k * ((q.1 : ℝ) - (k : ℝ) / 2)) *
          highPairC r q.1 q.2 ^ p) =
      highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) +
        highEtaSlope r k *
          ((∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
            (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p)) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          (highEta r k * highPairC r q.1 q.2 ^ p +
            highEtaSlope r k * ((q.1 : ℝ) * highPairC r q.1 q.2 ^ p -
              (k : ℝ) / 2 * highPairC r q.1 q.2 ^ p)) := by
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hre] at hpoint
  have hnonneg := mul_nonneg (highEtaSlope_nonneg r k)
    (sub_nonneg.mpr (highPairC_weighted_mean r k p hr))
  linarith

private theorem high_power_sum_of_mixed {ι : Type*} (s : Finset ι)
    (A C : ι → ℝ) (p : ℕ) (hp : 1 ≤ p) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hmixed : η * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i * C i ^ (p - 1)) :
    η ^ p * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i ^ p := by
  have ht (i : ι) (hi : i ∈ s) :
      (p : ℝ) * η ^ (p - 1) * (A i * C i ^ (p - 1) - η * C i ^ p) ≤
        A i ^ p - η ^ p * C i ^ p := by
    have h := pow_tangent_one p hp (A i) (η * C i) (hA i hi) (mul_nonneg hη (hC i hi))
    have hc : C i ^ p = C i ^ (p - 1) * C i := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    calc
      _ = (p : ℝ) * (η * C i) ^ (p - 1) * (A i - η * C i) := by
        rw [mul_pow, hc]
        ring
      _ ≤ _ := by simpa only [mul_pow] using h
  have hsum := Finset.sum_le_sum ht
  have hglobal :
      (p : ℝ) * η ^ (p - 1) *
          ((∑ i ∈ s, A i * C i ^ (p - 1)) - η * (∑ i ∈ s, C i ^ p)) ≤
        (∑ i ∈ s, A i ^ p) - η ^ p * (∑ i ∈ s, C i ^ p) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum
  have hnonneg := mul_nonneg
    (show 0 ≤ (p : ℝ) * η ^ (p - 1) by positivity) (sub_nonneg.mpr hmixed)
  linarith

theorem high_eta_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    highEta r k ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
  exact high_power_sum_of_mixed (Finset.HasAntidiagonal.antidiagonal k)
    (fun q => highPairA r q.1 q.2) (fun q => highPairC r q.1 q.2) p hp
    (highEta r k) (highEta_nonneg r k hk)
    (fun q _ => highPairA_nonneg r q.1 q.2)
    (fun q _ => highPairC_nonneg r q.1 q.2)
    (high_mixed_sum_ge_eta r k p hr hk hp)

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

private def highScalarA (n : ℝ) : ℝ := 3 * n / (2 * n + 1)
private def highScalarBeta (n : ℝ) : ℝ := (n - 1) / n
private def highScalarAlpha (n : ℝ) : ℝ := 1 - 1 / n ^ 2
private def highScalarGamma (n : ℝ) : ℝ := n / (n + 1)

private theorem scalar_fourth_extension (p : ℕ) (hp : 4 ≤ p)
    (A b g t : ℝ) (hA : 1 ≤ A) (hb : 0 ≤ b) (_hb1 : b ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hbt : b ≤ t) (htA : t ≤ A)
    (hbase : 1 + g * t ^ 4 ≤ A ^ 4 + g * b ^ 4) :
    1 + g * t ^ p ≤ A ^ p + g * b ^ p := by
  have hA0 : 0 ≤ A := by linarith
  have ht0 : 0 ≤ t := hb.trans hbt
  have hA4 : 0 ≤ A ^ 4 - 1 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hA 4
    norm_num at h
    linarith
  have hng : 0 ≤ 1 - g := sub_nonneg.mpr hg1
  by_cases ht1 : t ≤ 1
  · have h1 : 0 ≤ g * (A ^ 4 - 1 ^ 4) := by simpa using mul_nonneg hg hA4
    have h2 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
        g * (b ^ 4 - t ^ 4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b 1 1 t hg hng hg hA0 hA0 hb (by norm_num) (by norm_num) ht0
      le_rfl ht1 h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]
  · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    have hAt4 : 0 ≤ A ^ 4 - t ^ 4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ ht0 htA 4)
    have h1 : 0 ≤ g * (A ^ 4 - t ^ 4) := mul_nonneg hg hAt4
    have h2 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
        g * (b ^ 4 - 1 ^ 4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b t 1 1 hg hng hg hA0 hA0 hb ht0 (by norm_num) (by norm_num)
      h1t le_rfl h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]

theorem high_scalar_power (n : ℝ) (hn : 2 ≤ n) (p : ℕ) (hp : 2 ≤ p) :
    1 - highScalarBeta n ^ p ≤
      (1 - highScalarBeta n * highScalarAlpha n ^ (p-1)) * highScalarA n ^ p := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n+1 := by linarith
  have hn2 : 0 < 2*n+1 := by linarith
  have hnq : 0 < n^2 := sq_pos_of_pos hn0
  have hA : 1 ≤ highScalarA n := by
    dsimp [highScalarA]
    apply (le_div_iff₀ hn2).mpr
    linarith
  have hA0 : 0 ≤ highScalarA n := by linarith
  have hb : 0 ≤ highScalarBeta n := div_nonneg (by linarith) hn0.le
  have hb1 : highScalarBeta n ≤ 1 := by
    dsimp [highScalarBeta]
    apply (div_le_iff₀ hn0).mpr
    linarith
  have hg : 0 ≤ highScalarGamma n := div_nonneg hn0.le hn1.le
  have hg1 : highScalarGamma n ≤ 1 := by
    dsimp [highScalarGamma]
    apply (div_le_iff₀ hn1).mpr
    linarith
  have ha : 0 ≤ highScalarAlpha n := by
    dsimp [highScalarAlpha]
    have h : 1 / n^2 ≤ (1 : ℝ) := (div_le_iff₀ hnq).mpr (by nlinarith)
    linarith
  have ha1 : highScalarAlpha n ≤ 1 := by
    dsimp [highScalarAlpha]
    have h : 0 ≤ 1 / n^2 := div_nonneg (by norm_num) hnq.le
    linarith
  have htA : highScalarA n * highScalarAlpha n ≤ highScalarA n := by
    simpa using mul_le_mul_of_nonneg_left ha1 hA0
  have hbt : highScalarBeta n ≤ highScalarA n * highScalarAlpha n := by
    have hid : highScalarA n * highScalarAlpha n - highScalarBeta n =
        (n-1)*(n+2)/(n*(2*n+1)) := by
      dsimp [highScalarA, highScalarAlpha, highScalarBeta]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnm1 : 0 ≤ n-1 := by linarith
    have hpos : 0 ≤ (n-1)*(n+2)/(n*(2*n+1)) := by positivity
    linarith
  have hbg : highScalarBeta n = highScalarGamma n * highScalarAlpha n := by
    dsimp [highScalarBeta, highScalarGamma, highScalarAlpha]
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
    ring
  let z : ℝ := n-2
  have hz : 0 ≤ z := sub_nonneg.mpr hn
  have hbase2 : 0 ≤ highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 := by
    have hid : highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 =
        (z^3+11*z^2+25*z+15)/(n^2*(2*n+1)^2) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase3 : 0 ≤ highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 := by
    have hid : highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 =
        (3*z^5+72*z^4+412*z^3+960*z^2+984*z+367)/(n^3*(2*n+1)^3) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase4 : 1 + highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 ≤
      highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 := by
    have hid : highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 =
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnonneg : 0 ≤
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by positivity
    linarith
  have hcore : 0 ≤ highScalarA n ^ p + highScalarBeta n ^ p - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^p := by
    by_cases hp2 : p=2
    · simpa [hp2] using hbase2
    by_cases hp3 : p=3
    · simpa [hp3] using hbase3
    have hp4 : 4 ≤ p := by omega
    have h := scalar_fourth_extension p hp4 (highScalarA n) (highScalarBeta n)
      (highScalarGamma n) (highScalarA n * highScalarAlpha n) hA hb hb1 hg hg1 hbt htA hbase4
    have hrest : 0 ≤ (1-highScalarGamma n)*highScalarBeta n^p :=
      mul_nonneg (sub_nonneg.mpr hg1) (pow_nonneg hb p)
    nlinarith only [h,hrest]
  have hexp : highScalarBeta n * highScalarAlpha n ^ (p-1) =
      highScalarGamma n * highScalarAlpha n ^ p := by
    rw [hbg, mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have hid : (1-highScalarBeta n * highScalarAlpha n^(p-1))*highScalarA n^p -
      (1-highScalarBeta n^p) = highScalarA n^p + highScalarBeta n^p - 1 -
        highScalarGamma n*(highScalarA n*highScalarAlpha n)^p := by
    rw [hexp, mul_pow]
    ring
  linarith

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

theorem high_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r)
    (hhigh : 2 * r ≤ 3 * k) (hp : 2 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  let A : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p
  let B : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p
  let C : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p
  let κ : ℝ := highBeta r * highAlpha r ^ (p - 1)
  have hp1 : 1 ≤ p := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : (2 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hn0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hn_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun q _ =>
    pow_nonneg (highPairC_nonneg r q.1 q.2) p
  have hA0 : 0 ≤ highScalarA ((r : ℝ) + 1) := by
    unfold highScalarA
    positivity
  have hAeta : highScalarA ((r : ℝ) + 1) ≤ highEta r k :=
    highEta_lower r k hk hhigh
  have hnorm : highScalarA ((r : ℝ) + 1) ^ p * C ≤ A := by
    calc
      _ ≤ highEta r k ^ p * C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAeta p) hC
      _ ≤ _ := high_eta_power_sum r k p hr hk hp1
  have hκ : κ ≤ 1 := by
    calc
      _ ≤ highBeta r * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (highAlpha_pos r hr).le (highAlpha_le_one r)) (highBeta_nonneg r)
      _ ≤ 1 := by simpa using highBeta_le_one r
  have hb : highScalarBeta ((r : ℝ) + 1) = highBeta r := by
    dsimp [highScalarBeta, highBeta]
    congr 1
    ring
  have hα : highScalarAlpha ((r : ℝ) + 1) = highAlpha r := rfl
  have hscalar : 1 - highBeta r ^ p ≤
      (1 - κ) * highScalarA ((r : ℝ) + 1) ^ p := by
    have h := high_scalar_power ((r : ℝ) + 1) hn p hp
    rw [hb, hα] at h
    exact h
  have henergy : (1 - highBeta r ^ p) * C ≤ (1 - κ) * A := by
    calc
      _ ≤ ((1 - κ) * highScalarA ((r : ℝ) + 1) ^ p) * C :=
        mul_le_mul_of_nonneg_right hscalar hC
      _ = (1 - κ) * (highScalarA ((r : ℝ) + 1) ^ p * C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hκ)
  have hβpow : ((r : ℝ) + 1) ^ p * highBeta r ^ p = (r : ℝ) ^ p := by
    rw [← mul_pow]
    congr 1
    dsimp [highBeta]
    field_simp [hn_ne]
  have hscaled : (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
      (1 - κ) * ((r : ℝ) + 1) ^ p * A := by
    calc
      _ = (((r : ℝ) + 1) ^ p - ((r : ℝ) + 1) ^ p * highBeta r ^ p) * C := by
        rw [hβpow]
      _ = ((r : ℝ) + 1) ^ p * ((1 - highBeta r ^ p) * C) := by ring
      _ ≤ ((r : ℝ) + 1) ^ p * ((1 - κ) * A) :=
        mul_le_mul_of_nonneg_left henergy (pow_nonneg hn0 p)
      _ = _ := by ring
  have hcon : (r : ℝ) ^ p * B ≤ κ * ((r : ℝ) + 1) ^ p * A := by
    calc
      _ ≤ highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p * A :=
        high_binomial_contraction r k p hr hp1
      _ = _ := by dsimp [κ]; ring
  change (r : ℝ) ^ p * B + (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
    ((r : ℝ) + 1) ^ p * A
  nlinarith only [hcon, hscaled]

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby
open scoped BigOperators Polynomial

theorem strongIncrementPolynomial_coeff_nonneg (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 2 ≤ l) :
    0 ≤ (strongIncrementPolynomial r l).coeff k := by
  by_cases hk : k ≤ 2*r
  · rw [strongIncrementPolynomial_coeff r l k (by omega)]
    by_cases hlow : 3*k ≤ 2*r
    · have h := low_coefficient_nonneg r k l hr hlow hl
      linarith only [h]
    · have hhigh : 2*r ≤ 3*k := by omega
      have h := high_coefficient_nonneg r k l hr hk hhigh hl
      linarith only [h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((strongIncrementPolynomial_degree r l hr (by omega)).trans_lt (by omega : 2*r < k))]

theorem strongIncrementPolynomial_eval_nonneg (r l : ℕ) (hr : 1 ≤ r)
    (hl : 2 ≤ l) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (strongIncrementPolynomial r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (strongIncrementPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx k)

theorem strongIncrementP_nonneg (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (a : ℝ) (ha : 0 ≤ a) : 0 ≤ strongIncrementP r l a := by
  by_cases hl1 : l=1
  · subst l
    exact strongIncrementP_one_nonneg r hr a ha
  · have hl2 : 2 ≤ l := by omega
    rw [← strongIncrementPolynomial_eval]
    exact strongIncrementPolynomial_eval_nonneg r l hr hl2 (a^l) (pow_nonneg ha l)

end GPAlpha.GlasbyA

end

end

section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

theorem unimodal_of_no_recovery (f : ℕ → ℝ) (m : ℕ)
    (h : ∀ i j : ℕ, i < j → j < m → f (i + 1) < f i →
      f (j + 1) ≤ f j) : UnimodalThrough f m := by
  classical
  by_cases hex : ∃ i : ℕ, i < m ∧ f (i + 1) < f i
  · let j := Nat.find hex
    have hj : j < m ∧ f (j + 1) < f j := Nat.find_spec hex
    refine ⟨j, hj.1.le, ?_, ?_⟩
    · intro r hr
      by_contra hle
      have hdrop : r < m ∧ f (r + 1) < f r :=
        ⟨hr.trans hj.1, lt_of_not_ge hle⟩
      have hmin : j ≤ r := Nat.find_min' hex hdrop
      exact (not_le_of_gt hr) hmin
    · intro r hjr hrm
      rcases hjr.eq_or_lt with he | he
      · subst r
        exact hj.2.le
      · exact h j r he hrm hj.2
  · refine ⟨m, le_rfl, ?_, ?_⟩
    · intro r hr
      by_contra hle
      exact hex ⟨r, hr, lt_of_not_ge hle⟩
    · intro r hr hrm
      omega

end GPAlpha.GlasbyA

end

section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

private def denominatorIncrement (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  denominator l a (r + 1) - denominator l a r

theorem term_row_mono (r l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    term r l a i ≤ term (r + 1) l a i := by
  unfold term
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha i)
  exact_mod_cast Nat.choose_le_succ r i

theorem denominatorIncrement_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < denominatorIncrement l a r := by
  apply sub_pos.mpr
  calc
    denominator l a r = ∑ i ∈ Finset.range (r + 1), term r l a i := rfl
    _ ≤ ∑ i ∈ Finset.range (r + 1), term (r + 1) l a i := by
      exact Finset.sum_le_sum (fun i _ => term_row_mono r l a ha.le i)
    _ < (∑ i ∈ Finset.range (r + 1), term (r + 1) l a i) +
        term (r + 1) l a (r + 1) :=
      lt_add_of_pos_right _ (term_pos_of_le (r + 1) l a ha le_rfl)
    _ = denominator l a (r + 1) := by
      symm
      exact Finset.sum_range_succ _ _

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

private def scaledPrefix (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / (((r : ℝ) + 1) ^ l * term m l a (r + 1))

private def scaledGrowth (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ((r : ℝ) + 1) ^ l * denominatorIncrement l a r / denominator l a r

private def crossingStatistic (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  scaledPrefix m l a r * scaledGrowth l a r

theorem term_adjacent_scaled (m l : ℕ) (a : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) ^ l * term m l a (i + 1) =
      (a * ((m - i : ℕ) : ℝ)) ^ l * term m l a i := by
  have hc : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  unfold term
  rw [← mul_pow, ← mul_pow]
  congr 1
  calc
    ((i : ℝ) + 1) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) =
        ((m.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) * (a ^ i * a) := by
      rw [pow_succ]
      ring
    _ = (a * ((m - i : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) := by
      rw [hc]
      ring

theorem term_prefix_shift_bound (m l s : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (i : ℕ) (hi : i < s) :
    (a * ((m - s : ℕ) : ℝ)) ^ l * term m l a i ≤
      (s : ℝ) ^ l * term m l a (i + 1) := by
  have hnat : m.choose i * (m - s) ≤ s * m.choose (i + 1) := by
    calc
      m.choose i * (m - s) ≤ m.choose i * (m - i) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = m.choose (i + 1) * (i + 1) := (Nat.choose_succ_right_eq m i).symm
      _ ≤ s * m.choose (i + 1) := by
        simpa only [Nat.mul_comm] using
          (Nat.mul_le_mul_left (m.choose (i + 1)) (show i + 1 ≤ s by omega))
  have hc : (m.choose i : ℝ) * ((m - s : ℕ) : ℝ) ≤
      (s : ℝ) * (m.choose (i + 1) : ℝ) := by
    exact_mod_cast hnat
  have hbase :
      (a * ((m - s : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) ≤
        (s : ℝ) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) := by
    calc
      _ = ((m.choose i : ℝ) * ((m - s : ℕ) : ℝ)) * a ^ (i + 1) := by
        rw [pow_succ]
        ring
      _ ≤ ((s : ℝ) * (m.choose (i + 1) : ℝ)) * a ^ (i + 1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg ha (i + 1))
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (by positivity) hbase l
  simpa only [mul_pow, term] using hpow

theorem numerator_prefix_shift_bound (m l s : ℕ) (hs : 1 ≤ s)
    (a : ℝ) (ha : 0 ≤ a) :
    (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
      (s : ℝ) ^ l * numerator m l a s := by
  have hsum :
      (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
        (s : ℝ) ^ l * ∑ i ∈ Finset.range s, term m l a (i + 1) := by
    rw [numerator, Nat.sub_add_cancel hs, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      term_prefix_shift_bound m l s a ha i (Finset.mem_range.mp hi))
  have hshift : (∑ i ∈ Finset.range s, term m l a (i + 1)) + 1 =
      numerator m l a s := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) s).symm
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith [hshift]) (by positivity))

theorem scaledPrefix_pos (m l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : r < m) :
    0 < scaledPrefix m l a r := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hN : 0 < numerator m l a r :=
    lt_of_lt_of_le (by norm_num) (numerator_ge_one m l a ha.le r)
  exact div_pos hN (mul_pos (by positivity) hu)

theorem scaledPrefix_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r + 1 < m) :
    scaledPrefix m l a r ≤ scaledPrefix m l a (r + 1) := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hv := term_pos_of_le m l a ha (show r + 1 + 1 ≤ m by omega)
  have hprefix := numerator_prefix_shift_bound m l (r + 1) (by omega) a ha.le
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at hprefix
  have hterm := term_adjacent_scaled m l a (r + 1)
  unfold scaledPrefix
  apply (div_le_div_iff₀ (mul_pos (by positivity) hu)
    (mul_pos (by positivity) hv)).2
  rw [hterm]
  have hmul := mul_le_mul_of_nonneg_right hprefix hu.le
  nlinarith only [hmul]

theorem scaledGrowth_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < scaledGrowth l a r := by
  exact div_pos (mul_pos (by positivity) (denominatorIncrement_pos l a ha r))
    (denominator_pos l a ha.le r)

theorem scaledGrowth_succ_le (l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) (r : ℕ) :
    scaledGrowth l a r ≤ scaledGrowth l a (r + 1) := by
  unfold scaledGrowth
  apply (div_le_div_iff₀ (denominator_pos l a ha.le r)
    (denominator_pos l a ha.le (r + 1))).2
  have hp := hP (r + 1) (by omega)
  unfold strongIncrementP at hp
  unfold denominatorIncrement
  simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] using
    (sub_nonneg.mp hp)

theorem crossingStatistic_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a)
    (r : ℕ) (hr : r + 1 < m) :
    crossingStatistic m l a r ≤ crossingStatistic m l a (r + 1) := by
  exact mul_le_mul (scaledPrefix_succ_le m l a ha r hr)
    (scaledGrowth_succ_le l a ha hP r) (scaledGrowth_pos l a ha r).le
    (scaledPrefix_pos m l a ha (r + 1) hr).le

theorem crossingStatistic_eq (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r < m) :
    crossingStatistic m l a r =
      numerator m l a r * denominatorIncrement l a r /
        (denominator l a r * term m l a (r + 1)) := by
  have hu := (term_pos_of_le m l a ha (show r + 1 ≤ m by omega)).ne'
  have hd := (denominator_pos l a ha.le r).ne'
  have hc : ((r : ℝ) + 1) ^ l ≠ 0 := by positivity
  unfold crossingStatistic scaledPrefix scaledGrowth
  field_simp [hu, hd, hc]

theorem ratio_drop_iff_crossingStatistic (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r < m) :
    ratio m l a (r + 1) < ratio m l a r ↔ 1 < crossingStatistic m l a r := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hd := denominator_pos l a ha.le r
  have he := denominator_pos l a ha.le (r + 1)
  rw [crossingStatistic_eq m l a ha r hr]
  simp only [ratio]
  rw [numerator_succ, div_lt_div_iff₀ he hd,
    lt_div_iff₀ (mul_pos hd hu)]
  unfold denominatorIncrement
  constructor <;> intro h <;> nlinarith

private theorem sufficient_interval_mono (g : ℕ → ℝ) (hi : ℕ)
    (hstep : ∀ r : ℕ, r < hi → g r ≤ g (r + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ hi) : g i ≤ g j := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (hstep j (by omega))

theorem ratio_unimodal_of_strongIncrementP (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) :
    UnimodalThrough (ratio m l a) m := by
  apply unimodal_of_no_recovery (ratio m l a) m
  intro i j hij hjm hdrop
  have hi : i < m := hij.trans hjm
  have hKi : 1 < crossingStatistic m l a i :=
    (ratio_drop_iff_crossingStatistic m l a ha i hi).mp hdrop
  have hKij : crossingStatistic m l a i ≤ crossingStatistic m l a j :=
    sufficient_interval_mono (crossingStatistic m l a) (m - 1)
      (fun r hr => crossingStatistic_succ_le m l a ha hP r (by omega))
      hij.le (by omega)
  exact ((ratio_drop_iff_crossingStatistic m l a ha j hjm).mpr (hKi.trans_le hKij)).le

theorem conjectureA_of_strongIncrementP
    (hP : ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a → ∀ r : ℕ, 1 ≤ r →
      0 ≤ strongIncrementP r l a) : ConjectureA := by
  intro m l _ hl a ha
  exact ratio_unimodal_of_strongIncrementP m l a ha (hP l hl a ha)

end GPAlpha.GlasbyA

end

end

section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

theorem byun_poznanovic_conjecture_a : ConjectureA := by
  apply conjectureA_of_strongIncrementP
  intro l hl a ha r hr
  exact strongIncrementP_nonneg r l hr hl a ha.le

end GPAlpha.GlasbyA

end

theorem GPAlpha.unimodal :
    ∀ m l : ℕ, 0 < m → 0 < l → ∀ a : ℝ, 0 < a →
      OMA.S_arxiv_2604_14639.Unimodal (OMA.S_arxiv_2604_14639.x m l a) m :=
  GPAlpha.GlasbyA.byun_poznanovic_conjecture_a

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2604.14639.R1.H2.lean
/-
Ported from Zhihong Li, Eventual Log-Concavity of Generalized Glasby-Paseman Sequences:
A Lean-Verified Proof of Byun-Poznanovic Conjecture 1.1(b), version 1.0.0,
Zenodo record 24098463, https://doi.org/10.5281/zenodo.24098463
Zhihong Li (Hainan University) wrote the original Lean source.
The original Lean source is licensed under the Apache License, Version 2.0, and is used
here under that licence (http://www.apache.org/licenses/LICENSE-2.0).
The 26 modules of lean/OpenMath were concatenated in import order, each wrapped in
its own section. Import lines, comments and diagnostic commands were removed. References to
Finset.antidiagonal, Finset.mem_antidiagonal, Finset.prod_le_prod with subscript zero and ite_eq_right were
replaced by their names in the pinned Mathlib.
This adaptation uses private definitions, renamed namespaces and a direct conclusion.
-/

section

namespace GPBeta.Glasby

private def term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ((m.choose i : ℝ) * a ^ i) ^ l

private def numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), term m l a i

private def DN (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator r l a r

private noncomputable def ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / DN l a r

private def LogConcaveThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < m → f (r - 1) * f (r + 1) ≤ f r ^ 2

private def ConjectureB : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (ratio m l a) m

private def UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)

private def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a : ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r + 1))
  simpa only [numerator, term_zero] using h

theorem DP (l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    0 < DN l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

theorem ratio_zero (m l : ℕ) (a : ℝ) : ratio m l a 0 = 1 := by
  simp [ratio, DN, numerator, term]

theorem ratio_terminal (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) : ratio m l a m = 1 := by
  exact div_self (DP l a ha m).ne'

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter Asymptotics
open scoped Topology

private noncomputable def LC (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  (a ^ r / (r.factorial : ℝ)) ^ l

theorem choose_div_power_limit (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => (m.choose i : ℝ) / (m : ℝ) ^ r) atTop
      (𝓝 (if i = r then 1 / (i.factorial : ℝ) else 0)) := by
  have heq := (isEquivalent_choose i).div
    (IsEquivalent.refl (u := fun m : ℕ => (m : ℝ) ^ r) (l := atTop))
  apply heq.symm.tendsto_nhds
  by_cases hie : i = r
  · subst i
    simp only [ite_true]
    apply tendsto_congr' (show
      (fun m : ℕ => ((m : ℝ) ^ r / (r.factorial : ℝ)) / (m : ℝ) ^ r)
        =ᶠ[atTop] fun _ => 1 / (r.factorial : ℝ) from ?_) |>.mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hie h))]
    have hir' : i < r := lt_of_le_of_ne hir hie
    have hpow := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hir').comp
      tendsto_natCast_atTop_atTop
    have hmul := hpow.div_const (i.factorial : ℝ)
    change Tendsto (fun m : ℕ => ((m : ℝ) ^ i / (i.factorial : ℝ)) /
      (m : ℝ) ^ r) atTop (𝓝 0)
    have hfun : (fun m : ℕ => ((m : ℝ) ^ i / (i.factorial : ℝ)) /
        (m : ℝ) ^ r) =
        fun m : ℕ => ((m : ℝ) ^ i / (m : ℝ) ^ r) / (i.factorial : ℝ) := by
      funext m
      ring
    rw [hfun]
    simpa only [zero_div, Function.comp_apply] using hmul

theorem term_normalized_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ)
    (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => term m l a i / (m : ℝ) ^ (r * l)) atTop
      (𝓝 (if i = r then LC l a r else 0)) := by
  have h := ((choose_div_power_limit i r hir).mul_const (a ^ i)).pow l
  have hfun : (fun m : ℕ => term m l a i / (m : ℝ) ^ (r * l)) =
      fun m : ℕ => ((m.choose i : ℝ) / (m : ℝ) ^ r * a ^ i) ^ l := by
    funext m
    simp only [term, pow_mul, mul_pow, div_pow]
    ring
  rw [hfun]
  by_cases hie : i = r
  · subst i
    simpa [LC, div_eq_mul_inv, mul_comm] using h
  · have hl0 : l ≠ 0 := by omega
    simpa [hie, zero_pow hl0] using h

theorem numerator_normalized_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (r : ℕ) :
    Tendsto (fun m : ℕ => numerator m l a r / (m : ℝ) ^ (r * l)) atTop
      (𝓝 (LC l a r)) := by
  have h := tendsto_finsetSum (Finset.range (r + 1))
    (fun i hi => term_normalized_limit l hl a i r (by
      have := Finset.mem_range.mp hi
      omega))
  simpa [numerator, Finset.sum_div] using h

theorem leadingCoefficient_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < LC l a r := by
  unfold LC
  positivity

theorem leadingCoefficient_succ_mul (l : ℕ) (a : ℝ) (r : ℕ) :
    LC l a (r + 1) * ((r : ℝ) + 1) ^ l =
      LC l a r * a ^ l := by
  simp only [LC, ← mul_pow]
  congr 1
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem leadingCoefficient_balance (l : ℕ) (a : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) + 1) ^ l *
      (LC l a (r - 1) * LC l a (r + 1)) =
      (r : ℝ) ^ l * LC l a r ^ 2 := by
  have hprev := leadingCoefficient_succ_mul l a (r - 1)
  have hnext := leadingCoefficient_succ_mul l a r
  have hr' : ((r - 1 : ℕ) : ℝ) + 1 = r := by
    exact_mod_cast (Nat.sub_add_cancel hr)
  rw [Nat.sub_add_cancel hr, hr'] at hprev
  calc
    _ = LC l a (r - 1) *
        (LC l a (r + 1) * ((r : ℝ) + 1) ^ l) := by ring
    _ = LC l a (r - 1) * (LC l a r * a ^ l) :=
      congrArg (fun x => LC l a (r - 1) * x) hnext
    _ = (LC l a (r - 1) * a ^ l) * LC l a r := by ring
    _ = (LC l a r * (r : ℝ) ^ l) * LC l a r := by
      rw [← hprev]
    _ = _ := by ring

theorem fixed_index_determinant_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (r : ℕ) :
    Tendsto (fun m : ℕ =>
      (numerator m l a r / (m : ℝ) ^ (r * l)) ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
      ((numerator m l a (r - 1) / (m : ℝ) ^ ((r - 1) * l)) *
        (numerator m l a (r + 1) / (m : ℝ) ^ ((r + 1) * l))) *
        DN l a r ^ 2) atTop
      (𝓝 (LC l a r ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
        (LC l a (r - 1) * LC l a (r + 1)) *
          DN l a r ^ 2)) := by
  exact (((numerator_normalized_limit l hl a r).pow 2).mul_const _).sub
    (((numerator_normalized_limit l hl a (r - 1)).mul
      (numerator_normalized_limit l hl a (r + 1))).mul_const _)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

theorem term_pos_of_le (m l : ℕ) (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem choose_cross_le (m i r : ℕ) (hir : i ≤ r) (hr : r < m) :
    (m.choose i : ℝ) * m.choose (r + 1) ≤
      (m.choose (i + 1) : ℝ) * m.choose r := by
  have him : i ≤ m := hir.trans hr.le
  have hrm : r ≤ m := hr.le
  have hci : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos him
  have hcr : 0 < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hi1 : 0 < (i : ℝ) + 1 := by positivity
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have hi : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (m.choose i : ℝ) * ((m : ℝ) - i) := by
    have h := Nat.choose_succ_right_eq m i
    exact_mod_cast h
  have hh : (m.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (m.choose r : ℝ) * ((m : ℝ) - r) := by
    have h := Nat.choose_succ_right_eq m r
    exact_mod_cast h
  have hqi : (m.choose (i + 1) : ℝ) / m.choose i =
      ((m : ℝ) - i) / ((i : ℝ) + 1) :=
    (div_eq_div_iff hci.ne' hi1.ne').2 (by nlinarith only [hi])
  have hqr : (m.choose (r + 1) : ℝ) / m.choose r =
      ((m : ℝ) - r) / ((r : ℝ) + 1) :=
    (div_eq_div_iff hcr.ne' hr1.ne').2 (by nlinarith only [hh])
  have hquot : (m.choose (r + 1) : ℝ) / m.choose r ≤
      (m.choose (i + 1) : ℝ) / m.choose i := by
    rw [hqi, hqr, div_le_div_iff₀ hr1 hi1]
    have hir' : (i : ℝ) ≤ r := by exact_mod_cast hir
    have hnonneg := mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)
      (sub_nonneg.mpr hir')
    nlinarith
  have h := (div_le_div_iff₀ hcr hci).mp hquot
  nlinarith

theorem term_cross_le (m l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {i r : ℕ} (hir : i ≤ r) (hr : r < m) :
    term m l a i * term m l a (r + 1) ≤
      term m l a (i + 1) * term m l a r := by
  have hc := choose_cross_le m i r hir hr
  have hbase : ((m.choose i : ℝ) * a ^ i) *
      ((m.choose (r + 1) : ℝ) * a ^ (r + 1)) ≤
      ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) *
      ((m.choose r : ℝ) * a ^ r) := by
    have h := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ a ^ i * a ^ r * a by positivity)
    simp only [pow_succ]
    nlinarith
  unfold term
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase l

theorem numerator_succ (m l : ℕ) (a : ℝ) (r : ℕ) :
    numerator m l a (r + 1) = numerator m l a r + term m l a (r + 1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem numerator_strict_logConcave (m l : ℕ) (a : ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    numerator m l a (r - 1) * numerator m l a (r + 1) <
      numerator m l a r ^ 2 := by
  have hprev : numerator m l a (r - 1) =
      ∑ i ∈ Finset.range r, term m l a i := by
    unfold numerator
    rw [Nat.sub_add_cancel hr1]
  have hshift : (∑ i ∈ Finset.range r, term m l a (i + 1)) + 1 =
      numerator m l a r := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) r).symm
  have hsum : numerator m l a (r - 1) * term m l a (r + 1) ≤
      (∑ i ∈ Finset.range r, term m l a (i + 1)) * term m l a r := by
    rw [hprev, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact term_cross_le m l a ha.le (Finset.mem_range.mp hi).le hrm
  have hpos : 0 < term m l a r := term_pos_of_le m l a ha hrm.le
  have hstrong : numerator m l a (r - 1) * term m l a (r + 1) <
      numerator m l a r * term m l a r := by
    nlinarith
  have hrec : numerator m l a r = numerator m l a (r - 1) + term m l a r := by
    have h := numerator_succ m l a (r - 1)
    simpa only [Nat.sub_add_cancel hr1] using h
  rw [hrec] at hstrong
  rw [numerator_succ, hrec]
  nlinarith

theorem numerator_logConcaveThrough (m l : ℕ) (a : ℝ) (ha : 0 < a) :
    LogConcaveThrough (numerator m l a) m := by
  intro r hr1 hrm
  exact (numerator_strict_logConcave m l a ha hr1 hrm).le

theorem denominator_one (a : ℝ) (r : ℕ) :
    DN 1 a r = (1 + a) ^ r := by
  simpa [DN, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

theorem ratio_one_strict_logConcave (m : ℕ) (a : ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    ratio m 1 a (r - 1) * ratio m 1 a (r + 1) < ratio m 1 a r ^ 2 := by
  have hb : 0 < 1 + a := by linarith
  have hpow : (1 + a) ^ (r - 1) * (1 + a) ^ (r + 1) =
      ((1 + a) ^ r) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hnum := numerator_strict_logConcave m 1 a ha hr1 hrm
  unfold ratio
  simp only [denominator_one]
  calc
    numerator m 1 a (r - 1) / (1 + a) ^ (r - 1) *
          (numerator m 1 a (r + 1) / (1 + a) ^ (r + 1)) =
        (numerator m 1 a (r - 1) * numerator m 1 a (r + 1)) /
          ((1 + a) ^ r) ^ 2 := by rw [div_mul_div_comm, hpow]
    _ < numerator m 1 a r ^ 2 / ((1 + a) ^ r) ^ 2 := by
      exact (div_lt_div_iff_of_pos_right (by positivity)).2 hnum
    _ = (numerator m 1 a r / (1 + a) ^ r) ^ 2 := by rw [div_pow]

theorem ratio_one_logConcaveThrough (m : ℕ) (a : ℝ) (ha : 0 < a) :
    LogConcaveThrough (ratio m 1 a) m := by
  intro r hr1 hrm
  exact (ratio_one_strict_logConcave m a ha hr1 hrm).le

end GPBeta.Glasby

end

section

open scoped BigOperators Polynomial

namespace GPBeta.Glasby

private theorem pair_power_strict (A B C : ℝ) (l : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 1 ≤ l) (h : 2 * B < A + C) :
    2 * B ^ l < A ^ l + C ^ l := by
  have hp : (2 * B) ^ l < (A + C) ^ l :=
    pow_lt_pow_left₀ h (by positivity) (by omega)
  have hu := add_pow_le hA hC l
  have ht : (2 : ℝ) ^ l = 2 ^ (l - 1) * 2 := by
    calc
      (2 : ℝ) ^ l = 2 ^ ((l - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]
  rw [mul_pow, ht] at hp
  have hh : (2 : ℝ) ^ (l - 1) * (2 * B ^ l) <
      2 ^ (l - 1) * (A ^ l + C ^ l) := by
    nlinarith [hp.trans_le hu]
  exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ (l - 1))).mp hh

private theorem pair_balance (r i j b A C : ℝ)
    (hr : 0 < r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j ≤ r)
    (hb : 0 < b)
    (hA : r * (r + 1 - i) * A = (r + 1) ^ 2 * (r - j) * b)
    (hC : r * (r + 1 - j) * C = (r + 1) ^ 2 * (r - i) * b) :
    2 * (r * b) < A + C := by
  let E := r * (r + 1 - i) * (r + 1 - j)
  let N := (r + 1) ^ 2 * ((r - j) * (r + 1 - j) +
      (r - i) * (r + 1 - i)) - 2 * r ^ 2 * (r + 1 - i) * (r + 1 - j)
  have hri : 0 < r + 1 - i := by linarith
  have hrj : 0 < r + 1 - j := by linarith
  have he : 0 < E := by dsimp [E]; positivity
  have hnid : 2 * N = r * (r + 2) +
      2 * (r ^ 2 + 3 * r + 1) * (r - i - j) +
      (2 * r + 1) * (r - i - j) ^ 2 +
      (2 * r ^ 2 + 2 * r + 1) * (i - j) ^ 2 := by dsimp [N]; ring
  have hh : 0 ≤ r - i - j := by linarith
  have hn : 0 < N := by
    have hz : 0 < 2 * N := by rw [hnid]; positivity
    linarith
  have ha := congrArg (fun z : ℝ => z * (r + 1 - j)) hA
  have hc := congrArg (fun z : ℝ => z * (r + 1 - i)) hC
  have hid : E * (A + C - 2 * (r * b)) = b * N := by
    dsimp [E, N]
    nlinarith [ha, hc]
  have hz : 0 < E * (A + C - 2 * (r * b)) := by rw [hid]; positivity
  have hlast := (mul_pos_iff_of_pos_left he).mp hz
  linarith

private theorem choose_up (r i : ℕ) (hi : i ≤ r + 1) :
    (r.choose i : ℝ) * ((r : ℝ) + 1) =
      ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
  have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_mul_succ_eq r i)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] using h

private theorem choose_down (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) :
    ((r - 1).choose j : ℝ) * (r : ℝ) =
      (r.choose j : ℝ) * ((r : ℝ) - j) := by
  have hnat : (r - 1).choose j * r = r.choose j * (r - j) := by
    simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r - 1) j
  have h := congrArg (fun z : ℕ => (z : ℝ)) hnat
  simpa only [Nat.cast_mul, Nat.cast_sub hj] using h

private theorem binomial_pair_strict (r l i j : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hij : i + j ≤ r) :
    2 * ((r : ℝ) * (r.choose i : ℝ) * (r.choose j : ℝ)) ^ l <
      (((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ)) ^ l +
      (((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ)) ^ l := by
  have hir : i ≤ r := by omega
  have hjr : j ≤ r := by omega
  have hi := choose_up r i (by omega)
  have hj := choose_up r j (by omega)
  have hdi := choose_down r i hr hir
  have hdj := choose_down r j hr hjr
  have hbase : 2 * ((r : ℝ) * ((r.choose i : ℝ) * (r.choose j : ℝ))) <
      ((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ) +
      ((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ) := by
    apply pair_balance (r : ℝ) i j ((r.choose i : ℝ) * (r.choose j : ℝ))
    · exact_mod_cast (by omega : 0 < r)
    · positivity
    · positivity
    · exact_mod_cast hij
    · exact mul_pos (by exact_mod_cast Nat.choose_pos hir)
        (by exact_mod_cast Nat.choose_pos hjr)
    · calc
        _ = (((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i)) *
            (((r - 1).choose j : ℝ) * r) * ((r : ℝ) + 1) := by ring
        _ = _ := by rw [← hi, hdj]; ring
    · calc
        _ = (((r + 1).choose j : ℝ) * ((r : ℝ) + 1 - j)) *
            (((r - 1).choose i : ℝ) * r) * ((r : ℝ) + 1) := by ring
        _ = _ := by rw [← hj, hdi]; ring
  have hp := pair_power_strict
    (((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ))
    ((r : ℝ) * (r.choose i : ℝ) * (r.choose j : ℝ))
    (((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ)) l
    (by positivity) (by positivity) (by positivity) hl (by simpa [mul_assoc] using hbase)
  exact hp

private noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((n.choose i : ℝ) ^ l)

private theorem turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).coeff k = (n.choose k : ℝ) ^ l := by
  classical
  by_cases hk : k < n + 1
  · simp [turanPoly, Polynomial.coeff_monomial, hk]
  · have hnk : n < k := by omega
    simp [turanPoly, Polynomial.coeff_monomial, hk, Nat.choose_eq_zero_of_lt hnk,
      zero_pow (by omega : l ≠ 0)]

private theorem TP (l n : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [turanPoly_coeff l n k hl, Nat.choose_eq_zero_of_lt hk]
  simp [zero_pow (by omega : l ≠ 0)]

private theorem turanPoly_reflect (l n : ℕ) (hl : 1 ≤ l) :
    Polynomial.reflect n (turanPoly l n) = turanPoly l n := by
  ext k
  rw [Polynomial.coeff_reflect, turanPoly_coeff l n _ hl, turanPoly_coeff l n _ hl]
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk, Nat.choose_symm hk]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : n < k)]

private noncomputable def WT (r l : ℕ) : ℝ[X] :=
  Polynomial.C (((r : ℝ) + 1) ^ l) * (turanPoly l (r + 1) * turanPoly l (r - 1)) -
  Polynomial.C ((r : ℝ) ^ l) * (turanPoly l r * turanPoly l r)

private theorem weakTuranPolynomial_coeff_low (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ r) :
    0 < (WT r l).coeff k := by
  classical
  let f : ℕ × ℕ → ℝ := fun p =>
    ((r : ℝ) * (r.choose p.1 : ℝ) * (r.choose p.2 : ℝ)) ^ l
  let g : ℕ × ℕ → ℝ := fun p =>
    (((r : ℝ) + 1) * ((r + 1).choose p.1 : ℝ) * ((r - 1).choose p.2 : ℝ)) ^ l
  have hp (p : ℕ × ℕ) (hpk : p ∈ Finset.HasAntidiagonal.antidiagonal k) :
      2 * f p < g p + g p.swap := by
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpk
    exact binomial_pair_strict r l p.1 p.2 hr hl (by omega)
  have hn : (Finset.HasAntidiagonal.antidiagonal k).Nonempty := ⟨(0, k), by simp⟩
  have hs := Finset.sum_lt_sum_of_nonempty hn hp
  rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap] at hs
  have hf : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 2 * f p) =
      2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p := by rw [Finset.mul_sum]
  rw [hf] at hs
  have hfg : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p) <
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p := by linarith
  simp only [WT, Polynomial.coeff_sub]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_mul, turanPoly_coeff _ _ _ hl]
  apply sub_pos.mpr
  simpa only [f, g, mul_pow, mul_assoc, Finset.mul_sum] using hfg

private theorem weakTuranPolynomial_degree (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (WT r l).natDegree ≤ 2 * r := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l (r + 1) hl
    have h2 := TP l (r - 1) hl
    omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l r hl
    omega

private theorem weakTuranPolynomial_reflect (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    Polynomial.reflect (2 * r) (WT r l) = WT r l := by
  have hA : Polynomial.reflect (2 * r) (turanPoly l (r + 1) * turanPoly l (r - 1)) =
      turanPoly l (r + 1) * turanPoly l (r - 1) := by
    have he : (r + 1) + (r - 1) = 2 * r := by omega
    rw [← he, Polynomial.reflect_mul _ _ (TP l (r + 1) hl)
      (TP l (r - 1) hl), turanPoly_reflect l (r + 1) hl,
      turanPoly_reflect l (r - 1) hl]
  have hB : Polynomial.reflect (2 * r) (turanPoly l r * turanPoly l r) =
      turanPoly l r * turanPoly l r := by
    rw [two_mul, Polynomial.reflect_mul _ _ (TP l r hl)
      (TP l r hl), turanPoly_reflect l r hl]
  simp only [WT, Polynomial.reflect_sub, Polynomial.reflect_C_mul, hA, hB]

theorem weakTuranPolynomial_coeff_pos (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ 2 * r) :
    0 < (WT r l).coeff k := by
  by_cases hlow : k ≤ r
  · exact weakTuranPolynomial_coeff_low r l k hr hl hlow
  · have hlow' : 2 * r - k ≤ r := by omega
    have he := congrArg (fun p : ℝ[X] => p.coeff k) (weakTuranPolynomial_reflect r l hr hl)
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le hk] at he
    rw [← he]
    exact weakTuranPolynomial_coeff_low r l (2 * r - k) hr hl hlow'

private theorem weakTuranPolynomial_coeff_nonneg (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) :
    0 ≤ (WT r l).coeff k := by
  by_cases hk : k ≤ 2 * r
  · exact (weakTuranPolynomial_coeff_pos r l k hr hl hk).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((weakTuranPolynomial_degree r l hr hl).trans_lt (by omega : 2 * r < k))]

private theorem weakTuranPolynomial_eval_pos (r l : ℕ) (x : ℝ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hx : 0 ≤ x) :
    0 < (WT r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : 0 < (WT r l).coeff 0 * x ^ 0 := by
    simpa using weakTuranPolynomial_coeff_pos r l 0 hr hl (by omega)
  apply h0.trans_le
  apply Finset.single_le_sum
    (f := fun k : ℕ => (WT r l).coeff k * x ^ k)
  · intro k _
    exact mul_nonneg (weakTuranPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx _)
  · simp

private theorem turanPoly_eval (l n : ℕ) (a : ℝ) :
    (turanPoly l n).eval (a ^ l) = DN l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    DN, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

theorem weak_turan (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a) :
    (r : ℝ) ^ l * (DN l a r) ^ 2 <
      ((r : ℝ) + 1) ^ l * DN l a (r - 1) * DN l a (r + 1) := by
  have h := weakTuranPolynomial_eval_pos r l (a ^ l) hr hl (by positivity)
  simp only [WT, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, turanPoly_eval] at h
  nlinarith

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter

theorem quotient_logConcave_at
    (N D : ℕ → ℝ) (r : ℕ)
    (hDprev : 0 < D (r - 1)) (hD : 0 < D r) (hDnext : 0 < D (r + 1))
    (hN : N (r - 1) * N (r + 1) ≤ N r ^ 2)
    (hconvex : D r ^ 2 ≤ D (r - 1) * D (r + 1)) :
    (N (r - 1) / D (r - 1)) * (N (r + 1) / D (r + 1)) ≤
      (N r / D r) ^ 2 := by
  rw [div_mul_div_comm, div_pow]
  apply (div_le_div_iff₀ (mul_pos hDprev hDnext) (pow_pos hD 2)).2
  calc
    N (r - 1) * N (r + 1) * D r ^ 2 ≤ N r ^ 2 * D r ^ 2 :=
      mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ ≤ N r ^ 2 * (D (r - 1) * D (r + 1)) :=
      mul_le_mul_of_nonneg_left hconvex (sq_nonneg _)

theorem eventual_row_logConcave_of_bulk_and_fixed
    (f : ℕ → ℕ → ℝ) (R : ℕ)
    (hbulk : ∀ m r : ℕ, R ≤ r → 1 ≤ r → r < m →
      f m (r - 1) * f m (r + 1) ≤ f m r ^ 2)
    (hfixed : ∀ r : ℕ, 1 ≤ r → r < R →
      ∀ᶠ m : ℕ in atTop, f m (r - 1) * f m (r + 1) ≤ f m r ^ 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (f m) m := by
  have hfinite : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Finset.range R,
      1 ≤ r → f m (r - 1) * f m (r + 1) ≤ f m r ^ 2 := by
    apply (Finset.eventually_all (Finset.range R)).2
    intro r hr
    by_cases hr1 : 1 ≤ r
    · exact (hfixed r hr1 (Finset.mem_range.mp hr)).mono fun m hm _ => hm
    · exact Eventually.of_forall fun _ h => False.elim (hr1 h)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfinite
  refine ⟨M, fun m hm _ r hr1 hrm => ?_⟩
  by_cases hrR : R ≤ r
  · exact hbulk m r hrR hr1 hrm
  · exact hM m hm r (Finset.mem_range.mpr (lt_of_not_ge hrR)) hr1

theorem eventual_logConcavity_of_denominator_and_fixed
    (l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hnum : ∀ m : ℕ, LogConcaveThrough (numerator m l a) m)
    (hden : ∀ᶠ r : ℕ in atTop,
      DN l a r ^ 2 ≤ DN l a (r - 1) * DN l a (r + 1))
    (hfixed : ∀ r : ℕ, 1 ≤ r → ∀ᶠ m : ℕ in atTop,
      ratio m l a (r - 1) * ratio m l a (r + 1) ≤ ratio m l a r ^ 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      LogConcaveThrough (ratio m l a) m := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hden
  apply eventual_row_logConcave_of_bulk_and_fixed (fun m => ratio m l a) R
  · intro m r hrR hr1 hrm
    exact quotient_logConcave_at (numerator m l a) (DN l a) r
      (DP l a ha _) (DP l a ha _)
      (DP l a ha _) (hnum m r hr1 hrm) (hR r hrR)
  · intro r hr1 _
    exact hfixed r hr1

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter
open scoped Topology

private noncomputable def boundaryLimit (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  LC l a r ^ 2 *
    (DN l a (r - 1) * DN l a (r + 1)) -
  (LC l a (r - 1) * LC l a (r + 1)) *
    DN l a r ^ 2

private noncomputable def scaledDeterminant (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  (numerator m l a r / (m : ℝ) ^ (r * l)) ^ 2 *
    (DN l a (r - 1) * DN l a (r + 1)) -
  ((numerator m l a (r - 1) / (m : ℝ) ^ ((r - 1) * l)) *
    (numerator m l a (r + 1) / (m : ℝ) ^ ((r + 1) * l))) *
    DN l a r ^ 2

theorem boundaryLimit_pos (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : 1 ≤ r) : 0 < boundaryLimit l a r := by
  have hmargin := weak_turan r l hr hl a ha
  have hbalance := leadingCoefficient_balance l a r hr
  have hcoef : 0 < LC l a r ^ 2 :=
    pow_pos (leadingCoefficient_pos l a ha r) 2
  have hmul := mul_lt_mul_of_pos_left hmargin hcoef
  have hfactor : 0 < ((r : ℝ) + 1) ^ l := by positivity
  unfold boundaryLimit
  apply sub_pos.mpr
  apply (mul_lt_mul_iff_right₀ hfactor).mp
  calc
    ((r : ℝ) + 1) ^ l *
        ((LC l a (r - 1) * LC l a (r + 1)) *
          DN l a r ^ 2) =
      (((r : ℝ) + 1) ^ l *
        (LC l a (r - 1) * LC l a (r + 1))) *
          DN l a r ^ 2 := by ring
    _ = ((r : ℝ) ^ l * LC l a r ^ 2) *
        DN l a r ^ 2 := by rw [hbalance]
    _ < ((r : ℝ) + 1) ^ l *
        (LC l a r ^ 2 *
          (DN l a (r - 1) * DN l a (r + 1))) := by
      nlinarith only [hmul]

theorem scaledDeterminant_eq (m l : ℕ) (a : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    scaledDeterminant m l a r =
      (numerator m l a r ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
        (numerator m l a (r - 1) * numerator m l a (r + 1)) *
          DN l a r ^ 2) / ((m : ℝ) ^ (r * l)) ^ 2 := by
  have hidx : (r - 1) + (r + 1) = r + r := by omega
  have he : (r - 1) * l + (r + 1) * l = (r * l) * 2 := by
    rw [← Nat.add_mul, hidx]
    ring
  have hp : (m : ℝ) ^ ((r - 1) * l) * (m : ℝ) ^ ((r + 1) * l) =
      ((m : ℝ) ^ (r * l)) ^ 2 := by
    rw [← pow_add, he, pow_mul]
  unfold scaledDeterminant
  rw [div_pow, div_mul_div_comm, hp]
  ring

theorem fixed_index_eventually_strict_logConcave (l : ℕ) (hl : 1 ≤ l)
    (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ m : ℕ in atTop,
      ratio m l a (r - 1) * ratio m l a (r + 1) < ratio m l a r ^ 2 := by
  have hlim : Tendsto (fun m => scaledDeterminant m l a r) atTop
      (𝓝 (boundaryLimit l a r)) := fixed_index_determinant_limit l hl a r
  have hevent := hlim.eventually_const_lt (boundaryLimit_pos l hl a ha r hr)
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hscale : 0 < ((m : ℝ) ^ (r * l)) ^ 2 := by positivity
  have hactual : 0 < numerator m l a r ^ 2 *
      (DN l a (r - 1) * DN l a (r + 1)) -
      (numerator m l a (r - 1) * numerator m l a (r + 1)) *
        DN l a r ^ 2 := by
    rw [scaledDeterminant_eq m l a r hr] at hm
    exact (div_pos_iff_of_pos_right hscale).mp hm
  unfold ratio
  rw [div_mul_div_comm, div_pow]
  apply (div_lt_div_iff₀
    (mul_pos (DP l a ha.le _) (DP l a ha.le _))
    (pow_pos (DP l a ha.le _) 2)).2
  exact sub_pos.mp hactual

theorem conjectureB_of_eventual_denominator_logConvex
    (hden : ∀ l : ℕ, 2 ≤ l → ∀ a : ℝ, 0 < a →
      ∀ᶠ r : ℕ in atTop,
        DN l a r ^ 2 ≤
          DN l a (r - 1) * DN l a (r + 1)) : ConjectureB := by
  intro l hl a ha
  by_cases hl1 : l = 1
  · subst l
    exact ⟨0, fun m _ _ => ratio_one_logConcaveThrough m a ha⟩
  · exact eventual_logConcavity_of_denominator_and_fixed l a ha.le
      (fun m => numerator_logConcaveThrough m l a ha)
      (hden l (by omega) a ha)
      (fun r hr => (fixed_index_eventually_strict_logConcave l hl a ha r hr).mono
        fun _ h => h.le)

end GPBeta.Glasby

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators

private def BF (p t : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private def SQ {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  ∑ i, θ i ^ 2

private def BP {ι : Type*} [Fintype ι] (p : ℝ) (θ : ι → ℝ) : ℂ :=
  (∏ i, BF p (θ i)) * BF p (-∑ i, θ i)

theorem exp_I_quadratic_local (t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ t ^ 2 := by
  have hz : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by simpa using ht
  simpa using Complex.norm_exp_sub_one_sub_id_le hz

theorem exp_I_quadratic_global (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 3 * t ^ 2 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_quadratic_local t ht).trans (by nlinarith [sq_nonneg t])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have htriangle :
        ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 2 + |t| := by
      calc
        _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ + ‖(t : ℂ) * Complex.I‖ :=
          norm_sub_le _ _
        _ ≤ (‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) +
            ‖(t : ℂ) * Complex.I‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = 2 + |t| := by norm_num [Complex.norm_exp_ofReal_mul_I]
    exact htriangle.trans (by nlinarith [sq_nonneg (|t| - 1), sq_abs t])

theorem exp_I_cubic_local (t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2‖ ≤ |t| ^ 3 := by
  have hz : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by simpa using ht
  have h := Complex.exp_bound (x := (t : ℂ) * Complex.I) (n := 3) hz (by decide)
  have hsum : (∑ m ∈ Finset.range 3,
      ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      1 + (t : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [hsum] at h
  have hnorm : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  rw [hnorm] at h
  norm_num [Nat.factorial] at h
  have hrewrite : Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2 = Complex.exp ((t : ℂ) * Complex.I) -
      (1 + (t : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2) := by ring
  rw [hrewrite]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

theorem bernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BF p t‖ ≤ 1 := by
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ :=
      norm_add_le _ _
    _ = (1 - p) + p := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by ring

theorem bernoulliFactor_norm_sq (p t : ℝ) :
    ‖BF p t‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - Real.cos t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [BF, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have htrig := congrArg (fun z : ℝ => p ^ 2 * z) (Real.sin_sq_add_cos_sq t)
  nlinarith [htrig]

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators

theorem bernoulliFactor_norm_le_gaussian (p t : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ Real.pi) :
    ‖BF p t‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have hmul := mul_le_mul_of_nonneg_left hcos
    (by positivity : 0 ≤ 2 * p * (1 - p))
  have hsquare : ‖BF p t‖ ^ 2 ≤
      1 - 4 * p * (1 - p) / Real.pi ^ 2 * t ^ 2 := by
    rw [bernoulliFactor_norm_sq]
    calc
      _ = (1 - 2 * p * (1 - p)) + 2 * p * (1 - p) * Real.cos t := by ring
      _ ≤ (1 - 2 * p * (1 - p)) +
          2 * p * (1 - p) * (1 - 2 / Real.pi ^ 2 * t ^ 2) :=
        add_le_add le_rfl hmul
      _ = _ := by ring
  have hexp := Real.add_one_le_exp (-(4 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)
  have heq :
      (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)) ^ 2 =
        Real.exp (-(4 * p * (1 - p) / Real.pi ^ 2) * t ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbound : ‖BF p t‖ ^ 2 ≤
      (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)) ^ 2 := by
    rw [heq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hbound

theorem bernoulliPhi_norm_le_gaussian {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : ∀ i, |θ i| ≤ Real.pi) :
    ‖BP p θ‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * SQ θ) := by
  have hprod : (∏ i, ‖BF p (θ i)‖) ≤
      ∏ i, Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * θ i ^ 2) := by
    apply Finset.prod_le_prod
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      exact bernoulliFactor_norm_le_gaussian p (θ i) hp hp1 (hθ i)
  have hlast := bernoulliFactor_norm_le_one p (-∑ i, θ i) hp hp1
  calc
    ‖BP p θ‖ =
        (∏ i, ‖BF p (θ i)‖) * ‖BF p (-∑ i, θ i)‖ := by
      simp only [BP, norm_mul, norm_prod]
    _ ≤ (∏ i, Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * θ i ^ 2)) * 1 :=
      mul_le_mul hprod hlast (norm_nonneg _) (Finset.prod_nonneg (by
        intro i hi
        exact (Real.exp_pos _).le))
    _ = Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * SQ θ) := by
      rw [mul_one, ← Real.exp_sum]
      congr 1
      simp only [SQ, Finset.mul_sum]

theorem continuous_bernoulliFactor (p : ℝ) : Continuous (BF p) := by
  unfold BF
  fun_prop

theorem continuous_bernoulliPhi {ι : Type*} [Fintype ι] (p : ℝ) :
    Continuous (BP p : (ι → ℝ) → ℂ) := by
  unfold BP BF
  fun_prop

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators

private def CB (p t : ℝ) : ℂ :=
  Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) * BF p t

theorem centeredBernoulliFactor_eq (p t : ℝ) :
    CB p t =
      ((1 - p : ℝ) : ℂ) * Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) * Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
  have hexp : Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold CB BF
  calc
    _ = ((1 - p : ℝ) : ℂ) * Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [hexp]

theorem centeredBernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t‖ ≤ 1 := by
  rw [CB, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact bernoulliFactor_norm_le_one p t hp hp1

theorem centeredBernoulliFactor_sub_one_le (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t - 1‖ ≤ 3 * p * (1 - p) * t ^ 2 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hrewrite : CB p t - 1 =
      ((1 - p : ℝ) : ℂ) *
        (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) *
        (Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
    rw [centeredBernoulliFactor_eq]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ) *
        (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I)‖ +
      ‖(p : ℂ) *
        (Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I‖ +
        p * ‖Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1 - p) * (3 * (-p * t) ^ 2) + p * (3 * ((1 - p) * t) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_I_quadratic_global (-p * t)) hq)
        (mul_le_mul_of_nonneg_left (exp_I_quadratic_global ((1 - p) * t)) hp)
    _ = 3 * p * (1 - p) * t ^ 2 := by ring

theorem norm_prod_sub_one_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ ∑ i ∈ s, ‖f i - 1‖ := by
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hf
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hid : f a * (∏ i ∈ s, f i) - 1 =
        f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [hid]
    calc
      _ ≤ ‖f a * ((∏ i ∈ s, f i) - 1)‖ + ‖f a - 1‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ i ∈ s, f i) - 1‖ + ‖f a - 1‖ := by rw [norm_mul]
      _ ≤ 1 * (∑ i ∈ s, ‖f i - 1‖) + ‖f a - 1‖ :=
        add_le_add (mul_le_mul ha' hs (norm_nonneg _) (by norm_num)) le_rfl
      _ = _ := by ring

theorem prod_centeredBernoulliFactor {ι : Type*} [Fintype ι]
    (p : ℝ) (t : ι → ℝ) (ht : ∑ i, t i = 0) :
    (∏ i, CB p (t i)) = ∏ i, BF p (t i) := by
  classical
  have htc : (∑ i, (t i : ℂ)) = 0 := by exact_mod_cast ht
  have hsum : (∑ i, (((-p * t i : ℝ) : ℂ) * Complex.I)) = 0 := by
    calc
      _ = ((-p : ℂ) * (∑ i, (t i : ℂ))) * Complex.I := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by rw [htc]; simp
  simp only [CB, Finset.prod_mul_distrib]
  rw [← Complex.exp_sum, hsum, Complex.exp_zero, one_mul]

private def BPs {ι : Type*} [Fintype ι] (θ : ι → ℝ) : Option ι → ℝ
  | none => -∑ i, θ i
  | some i => θ i

theorem bernoulliPhases_sum {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    ∑ i, BPs θ i = 0 := by
  rw [Fintype.sum_option]
  simp [BPs]

theorem bernoulliPhi_eq_prod_centered {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) :
    BP p θ = ∏ i : Option ι, CB p (BPs θ i) := by
  rw [prod_centeredBernoulliFactor p (BPs θ) (bernoulliPhases_sum θ),
    Fintype.prod_option]
  simp only [BP, BPs]
  exact mul_comm _ _

theorem bernoulliPhi_sub_one_le_quadratic {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - 1‖ ≤
      3 * p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2) := by
  classical
  rw [bernoulliPhi_eq_prod_centered]
  calc
    _ ≤ ∑ i : Option ι, ‖CB p (BPs θ i) - 1‖ :=
      norm_prod_sub_one_le_sum Finset.univ _ (fun i hi =>
        centeredBernoulliFactor_norm_le_one p _ hp hp1)
    _ ≤ ∑ i : Option ι, 3 * p * (1 - p) * (BPs θ i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact centeredBernoulliFactor_sub_one_le p _ hp hp1
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_option]
      simp only [BPs, neg_sq, SQ]
      ring

theorem bernoulliPhi_sub_one_le_sumSquares {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - 1‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) * SQ θ := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsq : (∑ i, θ i) ^ 2 ≤ (Fintype.card ι : ℝ) * SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  calc
    _ ≤ 3 * p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2) :=
      bernoulliPhi_sub_one_le_quadratic p θ hp hp1
    _ ≤ 3 * p * (1 - p) *
        (SQ θ + (Fintype.card ι : ℝ) * SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)
    _ = _ := by ring

theorem bernoulliPhi_sub_le_sumSquares {ι : Type*} [Fintype ι]
    (p : ℝ) (θ η : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - BP p η‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ θ + SQ η) := by
  have hrewrite : BP p θ - BP p η =
      (BP p θ - 1) - (BP p η - 1) := by ring
  rw [hrewrite]
  calc
    _ ≤ ‖BP p θ - 1‖ + ‖BP p η - 1‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bernoulliPhi_sub_one_le_sumSquares p θ hp hp1)
      (bernoulliPhi_sub_one_le_sumSquares p η hp hp1)
    _ = _ := by ring

end GPBeta.Glasby

end

end

section

namespace GPBeta.Glasby

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem gaussianEnvelope_eq_prod (c : ℝ) (x : ι → ℝ) :
    Real.exp (-c * SQ x) = ∏ i, Real.exp (-c * x i ^ 2) := by
  rw [SQ, Finset.mul_sum, Real.exp_sum]

theorem integrable_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => Real.exp (-c * SQ x)) := by
  simp_rw [gaussianEnvelope_eq_prod]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc)

theorem integrable_coordinate_quartic_gaussian (c : ℝ) (hc : 0 < c) (j : ι) :
    Integrable (fun x : ι → ℝ => x j ^ 4 * Real.exp (-c * SQ x)) := by
  classical
  have hmoment : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-c * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (4 : ℕ)) (by norm_num))
  have hprod : Integrable (fun x : ι → ℝ =>
      ∏ i, (if i = j then x i ^ 4 else 1) * Real.exp (-c * x i ^ 2)) := by
    apply Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun i t => (if i = j then t ^ 4 else 1) * Real.exp (-c * t ^ 2))
    intro i
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hmoment
    · simpa only [hij, ite_false, one_mul] using integrable_exp_neg_mul_sq hc
  convert hprod using 1
  funext x
  rw [gaussianEnvelope_eq_prod, Finset.prod_mul_distrib]
  simp

theorem integrable_quartic_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => SQ x ^ 2 * Real.exp (-c * SQ x)) := by
  have hsum : Integrable (fun x : ι → ℝ =>
      (Fintype.card ι : ℝ) * ∑ i, x i ^ 4 * Real.exp (-c * SQ x)) :=
    (integrable_finsetSum Finset.univ
      (fun i _ => integrable_coordinate_quartic_gaussian c hc i)).const_mul _
  apply hsum.mono'
  · have hcont : Continuous (fun x : ι → ℝ =>
        SQ x ^ 2 * Real.exp (-c * SQ x)) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hbound : SQ x ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i, x i ^ 4 := by
      calc
        SQ x ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (x i ^ 2) ^ 2 := by
          simpa only [SQ, Finset.card_univ] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => x i ^ 2))
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      SQ x ^ 2 * Real.exp (-c * SQ x) ≤
          ((Fintype.card ι : ℝ) * ∑ i, x i ^ 4) * Real.exp (-c * SQ x) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, Finset.sum_mul]

theorem integrable_double_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      (SQ z.1 + SQ z.2) ^ 2 *
        Real.exp (-c * (SQ z.1 + SQ z.2))) := by
  have hg := integrable_gaussianEnvelope (ι := ι) c hc
  have hq := integrable_quartic_gaussianEnvelope (ι := ι) c hc
  have hmajor : Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      2 * ((SQ z.1 ^ 2 * Real.exp (-c * SQ z.1)) *
          Real.exp (-c * SQ z.2) +
        Real.exp (-c * SQ z.1) *
          (SQ z.2 ^ 2 * Real.exp (-c * SQ z.2)))) :=
    ((hq.mul_prod hg).add (hg.mul_prod hq)).const_mul 2
  apply hmajor.mono'
  · have hcont : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
        (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-c * (SQ z.1 + SQ z.2))) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbound : (SQ z.1 + SQ z.2) ^ 2 ≤
        2 * (SQ z.1 ^ 2 + SQ z.2 ^ 2) := by
      nlinarith [sq_nonneg (SQ z.1 - SQ z.2)]
    calc
      (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-c * (SQ z.1 + SQ z.2)) ≤
        (2 * (SQ z.1 ^ 2 + SQ z.2 ^ 2)) *
          Real.exp (-c * (SQ z.1 + SQ z.2)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by
        rw [show -c * (SQ z.1 + SQ z.2) =
          -c * SQ z.1 + -c * SQ z.2 by ring, Real.exp_add]
        ring

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter
open scoped Topology

theorem complex_power_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c)) :
    Tendsto (fun n => f n ^ n) atTop (𝓝 (Complex.exp c)) := by
  simpa [add_comm] using
    (Complex.tendsto_one_add_pow_exp_of_tendsto hscaled)

theorem complex_power_pred_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n => f n ^ (n - 1)) atTop (𝓝 (Complex.exp c)) := by
  have hquot := (complex_power_limit_of_scaled_sub hscaled).div hf (by norm_num)
  simp only [div_one] at hquot
  apply (tendsto_congr' (show (fun n => f n ^ (n - 1)) =ᶠ[atTop]
    (fun n => f n ^ n / f n) from ?_)).mpr hquot
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hf.eventually_ne (show (1 : ℂ) ≠ 0 by norm_num)] with n hn hfn
  have hp := pow_succ (f n) (n - 1)
  rw [Nat.sub_add_cancel hn] at hp
  rw [hp]
  exact (mul_div_cancel_right₀ _ hfn).symm

theorem scaled_difference_square_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hg : Tendsto (fun n : ℕ => (n : ℂ) * (g n - 1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((n : ℂ) * (f n - g n)) ^ 2) atTop (𝓝 ((c - d) ^ 2)) := by
  convert (hf.sub hg).pow 2 using 1
  funext n
  congr 1
  ring

theorem scaled_determinant_pointwise_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto f atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 1))
    (hfs : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hgs : Tendsto (fun n : ℕ => (n : ℂ) * (g n - 1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (f n * g n) ^ (n - 1) *
      ((n : ℂ) * (f n - g n)) ^ 2) atTop
      (𝓝 (Complex.exp (c + d) * (c - d) ^ 2)) := by
  have hprod : Tendsto (fun n : ℕ => (n : ℂ) * (f n * g n - 1)) atTop
      (𝓝 (c + d)) := by
    convert (hfs.mul hg).add hgs using 1
    · funext n
      ring
    · simp
  have hprod1 : Tendsto (fun n => f n * g n) atTop (𝓝 1) := by
    simpa using hf.mul hg
  exact (complex_power_pred_limit_of_scaled_sub hprod hprod1).mul
    (scaled_difference_square_limit hfs hgs)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def RV {ι : Type*} (n : ℕ) (u : ι → ℝ) : ι → ℝ :=
  fun i => u i / Real.sqrt (n : ℝ)

theorem SRV {ι : Type*} [Fintype ι] (n : ℕ) (u : ι → ℝ) :
    SQ (RV n u) = SQ u / (n : ℝ) := by
  simp only [SQ, RV, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_div]

private noncomputable def RD (ι : Type*) [Fintype ι] (n : ℕ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | (∀ i, |RV n z.1 i| ≤ Real.pi) ∧
       (∀ i, |RV n z.2 i| ≤ Real.pi)}

private noncomputable def RS {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p (RV n z.1) * BP p (RV n z.2)) ^ (n - 1) *
    ((n : ℂ) * (BP p (RV n z.1) -
      BP p (RV n z.2))) ^ 2

private noncomputable def SF {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) : ((ι → ℝ) × (ι → ℝ)) → ℂ :=
  (RD ι n).indicator (RS p n)

theorem scaled_phi_difference_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (u w : ι → ℝ) :
    ‖(n : ℂ) * (BP p (RV n u) -
      BP p (RV n w))‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ u + SQ w) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := bernoulliPhi_sub_le_sumSquares p (RV n u) (RV n w) hp hp1
  rw [SRV, SRV] at h
  calc
    _ = (n : ℝ) * ‖BP p (RV n u) -
        BP p (RV n w)‖ := by simp only [norm_mul, Complex.norm_natCast]
    _ ≤ (n : ℝ) * ((3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ u / (n : ℝ) + SQ w / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left h hn0.le
    _ = _ := by field_simp

theorem scaled_phi_power_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (u w : ι → ℝ)
    (hu : ∀ i, |RV n u i| ≤ Real.pi)
    (hw : ∀ i, |RV n w i| ≤ Real.pi) :
    ‖(BP p (RV n u) *
      BP p (RV n w)) ^ (n - 1)‖ ≤
      Real.exp (-(p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ u + SQ w := by
    unfold SQ
    positivity
  have hleft := bernoulliPhi_norm_le_gaussian p (RV n u) hp hp1 hu
  have hright := bernoulliPhi_norm_le_gaussian p (RV n w) hp hp1 hw
  have hprod : ‖BP p (RV n u) *
      BP p (RV n w)‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ))) := by
    calc
      _ = ‖BP p (RV n u)‖ *
          ‖BP p (RV n w)‖ := norm_mul _ _
      _ ≤ Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
            SQ (RV n u)) *
          Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
            SQ (RV n w)) :=
        mul_le_mul hleft hright (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, SRV, SRV]
        congr 1
        ring
  have hratio : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    apply (le_div_iff₀ hn0).2
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    linarith
  have hB : 0 ≤ (p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w) :=
    mul_nonneg (div_nonneg (mul_nonneg hp hq) (sq_nonneg _)) hs
  have hexp : ((n - 1 : ℕ) : ℝ) *
      (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ))) ≤
      -(p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w) := by
    have hmul := mul_le_mul_of_nonneg_right hratio hB
    calc
      _ = -(2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
          (p * (1 - p) / Real.pi ^ 2 * (SQ u + SQ w))) := by ring
      _ ≤ -(1 * (p * (1 - p) / Real.pi ^ 2 * (SQ u + SQ w))) :=
        neg_le_neg hmul
      _ = _ := by ring
  calc
    _ = ‖BP p (RV n u) *
        BP p (RV n w)‖ ^ (n - 1) := norm_pow _ _
    _ ≤ (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ)))) ^ (n - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hprod _
    _ = Real.exp (((n - 1 : ℕ) : ℝ) *
        (-(2 * p * (1 - p) / Real.pi ^ 2) *
          ((SQ u + SQ w) / (n : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexp

theorem scaledFourierIntegrand_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (z : (ι → ℝ) × (ι → ℝ)) :
    ‖SF p n z‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
        (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-(p * (1 - p) / Real.pi ^ 2) *
            (SQ z.1 + SQ z.2)) := by
  classical
  by_cases hz : z ∈ RD ι n
  · rw [SF, Set.indicator_of_mem hz, RS,
      norm_mul, norm_pow ((n : ℂ) * (BP p (RV n z.1) -
        BP p (RV n z.2))) 2]
    have hpow := scaled_phi_power_norm_le p hp hp1 n hn z.1 z.2 hz.1 hz.2
    have hdiff := scaled_phi_difference_norm_le p hp hp1 n (by omega) z.1 z.2
    calc
      _ ≤ Real.exp (-(p * (1 - p) / Real.pi ^ 2) * (SQ z.1 + SQ z.2)) *
          ((3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
            (SQ z.1 + SQ z.2)) ^ 2 :=
        mul_le_mul hpow (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
          (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  · rw [SF, Set.indicator_of_notMem hz, norm_zero]
    positivity

end GPBeta.Glasby

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators Topology
open Filter Asymptotics

theorem exp_I_cubic_global (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_cubic_local t ht).trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have hnorm : ‖(t : ℂ) ^ 2 / 2‖ = t ^ 2 / 2 := by
      simp [norm_pow, sq_abs]
    have htriangle :
        ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
          (t : ℂ) ^ 2 / 2‖ ≤ 3 * t ^ 2 + t ^ 2 / 2 := by
      calc
        _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ +
            ‖(t : ℂ) ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ 3 * t ^ 2 + ‖(t : ℂ) ^ 2 / 2‖ :=
          add_le_add (exp_I_quadratic_global t) le_rfl
        _ = _ := by rw [hnorm]
    have hcube : t ^ 2 ≤ |t| ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hlarge (sq_nonneg |t|)
      nlinarith [sq_abs t]
    exact htriangle.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

@[simp] theorem centeredBernoulliFactor_zero (p : ℝ) :
    CB p 0 = 1 := by
  simp [CB, BF]

theorem centeredBernoulliFactor_cubic (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 := by
  let x : ℝ := -p * t
  let y : ℝ := (1 - p) * t
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hx : |x| ≤ |t| := by
    dsimp [x]
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    simpa using mul_le_mul_of_nonneg_right hp1 (abs_nonneg t)
  have hy : |y| ≤ |t| := by
    dsimp [y]
    rw [abs_mul, abs_of_nonneg hq]
    simpa using mul_le_mul_of_nonneg_right (by linarith : 1 - p ≤ 1) (abs_nonneg t)
  have hRx : ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I +
      (x : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hx 3) (by norm_num))
  have hRy : ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I +
      (y : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hy 3) (by norm_num))
  have hrewrite : CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((1 - p : ℝ) : ℂ) *
        (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2) +
      (p : ℂ) *
        (Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2) := by
    rw [centeredBernoulliFactor_eq]
    dsimp [x, y]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ) *
        (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2)‖ +
      ‖(p : ℂ) *
        (Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2)‖ :=
      norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I +
        (x : ℂ) ^ 2 / 2‖ + p * ‖Complex.exp ((y : ℂ) * Complex.I) - 1 -
        (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1 - p) * (4 * |t| ^ 3) + p * (4 * |t| ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hRx hq) (mul_le_mul_of_nonneg_left hRy hp)
    _ = 4 * |t| ^ 3 := by ring

theorem centeredBernoulliFactor_second_order (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (fun t : ℝ => CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
      =o[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 2) := by
  have hbig :
      (fun t : ℝ => CB p t - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        =O[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 3) := by
    apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [] with t
    simpa using centeredBernoulliFactor_cubic p t hp hp1
  have hsmall : (fun t : ℝ => (t : ℂ) ^ 3) =o[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 2) :=
    (isLittleO_pow_pow (𝕜 := ℂ) (by decide : 2 < 3)).comp_tendsto
      (Complex.continuous_ofReal.tendsto 0)
  exact hbig.trans_isLittleO hsmall

theorem tendsto_nat_mul_prod_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1))
    (ha : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * (f i n - 1)) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => (n : ℂ) * ((∏ i ∈ s, f i n) - 1)) atTop (𝓝 (∑ i ∈ s, a i)) := by
  revert hf ha
  induction s using Finset.induction_on with
  | empty =>
    intro hf ha
    simp
  | @insert b s hb ih =>
    intro hf ha
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hp : Tendsto (fun n : ℕ => ∏ i ∈ s, f i n) atTop (𝓝 1) := by
      simpa using tendsto_finsetProd s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h := ((ha b (Finset.mem_insert_self b s)).mul hp).add hs
    convert h using 1
    · ext n
      rw [Finset.prod_insert hb]
      ring
    · simp [Finset.sum_insert, hb]

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators

private def BQ {ι : Type*} [Fintype ι] (p : ℝ) (θ : ι → ℝ) : ℝ :=
  p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2)

@[simp] theorem bernoulliQuadratic_zero {ι : Type*} [Fintype ι] (p : ℝ) :
    BQ p (0 : ι → ℝ) = 0 := by
  simp [BQ, SQ]

theorem bernoulliQuadratic_nonneg {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ BQ p θ := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ θ := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  unfold BQ
  positivity

theorem bernoulliQuadratic_lower {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (1 - p) * SQ θ ≤ BQ p θ := by
  unfold BQ
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg hp (sub_nonneg.mpr hp1))

theorem bernoulliQuadratic_upper {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    BQ p θ ≤
      (p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) * SQ θ := by
  have hsq : (∑ i, θ i) ^ 2 ≤ (Fintype.card ι : ℝ) * SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  unfold BQ
  calc
    _ ≤ p * (1 - p) * (SQ θ + (Fintype.card ι : ℝ) * SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq)
        (mul_nonneg hp (sub_nonneg.mpr hp1))
    _ = _ := by ring

theorem bernoulliQuadratic_pos_of_ne_zero {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 < p) (hp1 : p < 1) (hθ : θ ≠ 0) :
    0 < BQ p θ := by
  classical
  have hex : ∃ i, θ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (funext h)
  obtain ⟨i, hi⟩ := hex
  have hs : 0 < SQ θ := by
    apply Finset.sum_pos'
    · intro j hj
      exact sq_nonneg _
    · exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  unfold BQ
  exact mul_pos (mul_pos hp (sub_pos.mpr hp1))
    (hs.trans_le (le_add_of_nonneg_right (sq_nonneg _)))

theorem continuous_bernoulliQuadratic {ι : Type*} [Fintype ι] (p : ℝ) :
    Continuous (BQ p : (ι → ℝ) → ℝ) := by
  unfold BQ SQ
  fun_prop

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open scoped BigOperators Topology
open Filter Asymptotics

@[simp] theorem bernoulliFactor_zero (p : ℝ) : BF p 0 = 1 := by
  unfold BF
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  ring

@[simp] theorem bernoulliPhi_zero {ι : Type*} [Fintype ι] (p : ℝ) :
    BP p (0 : ι → ℝ) = 1 := by
  simp [BP]

theorem continuous_centeredBernoulliFactor (p : ℝ) :
    Continuous (CB p) := by
  unfold CB BF
  fun_prop

theorem tendsto_div_sqrt_nat (u : ℝ) :
    Tendsto (fun n : ℕ => u / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds.mul h)

theorem nat_mul_div_sqrt_sq (u : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (u / Real.sqrt (n : ℝ)) ^ 2 = u ^ 2 := by
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hnpos.ne']

theorem centeredBernoulliFactor_scaled_limit (p u : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (CB p (u / Real.sqrt (n : ℝ)) - 1)) atTop
      (𝓝 (-(((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))) := by
  by_cases hu : u = 0
  · subst u
    simp
  let t : ℕ → ℝ := fun n => u / Real.sqrt (n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_div_sqrt_nat u
  have herr : Tendsto (fun n : ℕ =>
      (CB p (t n) - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t n : ℂ) ^ 2 / 2) / (t n : ℂ) ^ 2)
      atTop (𝓝 0) :=
    ((centeredBernoulliFactor_second_order p hp hp1).tendsto_div_nhds_zero).comp ht
  have hlim : Tendsto (fun n : ℕ => (u : ℂ) ^ 2 *
      ((CB p (t n) - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t n : ℂ) ^ 2 / 2) / (t n : ℂ) ^ 2) -
        ((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) atTop
      (𝓝 (-(((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds.mul herr).sub tendsto_const_nhds)
  apply (tendsto_congr' ?_).mpr hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have htne : t n ≠ 0 := div_ne_zero hu (Real.sqrt_pos.mpr hnpos).ne'
  have htneC : (t n : ℂ) ≠ 0 := by exact_mod_cast htne
  have hsq : (n : ℂ) * (t n : ℂ) ^ 2 = (u : ℂ) ^ 2 := by
    exact_mod_cast nat_mul_div_sqrt_sq u n hn
  change (n : ℂ) * (CB p (t n) - 1) = _
  rw [← hsq]
  field_simp [htneC]
  ring

theorem bernoulliPhases_div {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (s : ℝ) (i : Option ι) :
    BPs (fun j => u j / s) i = BPs u i / s := by
  cases i with
  | none => simp only [BPs, div_eq_mul_inv, ← Finset.sum_mul, neg_mul]
  | some i => rfl

theorem bernoulliPhi_tendsto_scaled {ι : Type*} [Fintype ι]
    (p : ℝ) (u : ι → ℝ) :
    Tendsto (fun n : ℕ => BP p (fun i => u i / Real.sqrt (n : ℝ)))
      atTop (𝓝 1) := by
  have hscale : Tendsto (fun n : ℕ => fun i => u i / Real.sqrt (n : ℝ))
      atTop (𝓝 (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_div_sqrt_nat (u i))
  simpa only [Function.comp_def, bernoulliPhi_zero] using
    ((continuous_bernoulliPhi p).tendsto 0).comp hscale

theorem bernoulliPhi_scaled_sub_limit {ι : Type*} [Fintype ι]
    (p : ℝ) (u : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (BP p (fun i => u i / Real.sqrt (n : ℝ)) - 1)) atTop
      (𝓝 (-((BQ p u : ℝ) : ℂ) / 2)) := by
  classical
  let f : Option ι → ℕ → ℂ := fun i n =>
    CB p (BPs u i / Real.sqrt (n : ℝ))
  let a : Option ι → ℂ := fun i =>
    -(((p * (1 - p) : ℝ) : ℂ) * (BPs u i : ℂ) ^ 2 / 2)
  have hf : ∀ i ∈ (Finset.univ : Finset (Option ι)), Tendsto (f i) atTop (𝓝 1) := by
    intro i hi
    dsimp [f]
    simpa only [Function.comp_def, centeredBernoulliFactor_zero] using
      ((continuous_centeredBernoulliFactor p).tendsto 0).comp
        (tendsto_div_sqrt_nat (BPs u i))
  have ha : ∀ i ∈ (Finset.univ : Finset (Option ι)),
      Tendsto (fun n : ℕ => (n : ℂ) * (f i n - 1)) atTop (𝓝 (a i)) := by
    intro i hi
    exact centeredBernoulliFactor_scaled_limit p (BPs u i) hp hp1
  have hlim := tendsto_nat_mul_prod_sub_one Finset.univ f a hf ha
  have hsumSquares : (∑ i : Option ι, (BPs u i) ^ 2) =
      SQ u + (∑ i, u i) ^ 2 := by
    rw [Fintype.sum_option]
    simp only [BPs, neg_sq, SQ]
    ring
  have hsum : (∑ i : Option ι, a i) = -((BQ p u : ℝ) : ℂ) / 2 := by
    dsimp [a]
    calc
      _ = (-((p * (1 - p) : ℝ) : ℂ) / 2) *
          (∑ i : Option ι, (BPs u i : ℂ) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (-((p * (1 - p) : ℝ) : ℂ) / 2) *
          ((SQ u + (∑ i, u i) ^ 2 : ℝ) : ℂ) := by
        congr 1
        exact_mod_cast hsumSquares
      _ = _ := by
        unfold BQ
        push_cast
        ring
  rw [hsum] at hlim
  have hprod (n : ℕ) :
      BP p (fun i => u i / Real.sqrt (n : ℝ)) =
        ∏ i : Option ι, f i n := by
    rw [bernoulliPhi_eq_prod_centered]
    apply Finset.prod_congr rfl
    intro i hi
    rw [bernoulliPhases_div]
  apply (tendsto_congr' ?_).mpr hlim
  exact Eventually.of_forall (fun n => congrArg (fun z : ℂ => (n : ℂ) * (z - 1)) (hprod n))

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private def GI (p : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  Real.exp (-(BQ p z.1 + BQ p z.2) / 2) *
    (BQ p z.1 - BQ p z.2) ^ 2

theorem gaussianLimitIntegrand_nonneg (p : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    0 ≤ GI p z := by
  unfold GI
  positivity

theorem continuous_gaussianLimitIntegrand (p : ℝ) :
    Continuous (GI (ι := ι) p) := by
  unfold GI BQ SQ
  fun_prop

theorem integrable_gaussianLimitIntegrand (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Integrable (GI (ι := ι) p) := by
  let v : ℝ := p * (1 - p)
  let K : ℝ := v * ((Fintype.card ι : ℝ) + 1)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmajor := (integrable_double_gaussianEnvelope (ι := ι) (v / 2)
    (by positivity)).const_mul (K ^ 2)
  apply hmajor.mono'
  · exact (continuous_gaussianLimitIntegrand p).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianLimitIntegrand_nonneg p z)]
    have hu0 := bernoulliQuadratic_nonneg p z.1 hp.le hp1.le
    have hw0 := bernoulliQuadratic_nonneg p z.2 hp.le hp1.le
    have hsu : 0 ≤ SQ z.1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsw : 0 ≤ SQ z.2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hlu : v * SQ z.1 ≤ BQ p z.1 :=
      bernoulliQuadratic_lower p z.1 hp.le hp1.le
    have hlw : v * SQ z.2 ≤ BQ p z.2 :=
      bernoulliQuadratic_lower p z.2 hp.le hp1.le
    have hhu : BQ p z.1 ≤ K * SQ z.1 :=
      bernoulliQuadratic_upper p z.1 hp.le hp1.le
    have hhw : BQ p z.2 ≤ K * SQ z.2 :=
      bernoulliQuadratic_upper p z.2 hp.le hp1.le
    have hsum : BQ p z.1 + BQ p z.2 ≤
        K * (SQ z.1 + SQ z.2) := by nlinarith
    have hsq : (BQ p z.1 - BQ p z.2) ^ 2 ≤
        K ^ 2 * (SQ z.1 + SQ z.2) ^ 2 := by
      calc
        _ ≤ (BQ p z.1 + BQ p z.2) ^ 2 := by
          nlinarith [mul_nonneg hu0 hw0]
        _ ≤ (K * (SQ z.1 + SQ z.2)) ^ 2 :=
          (sq_le_sq₀ (add_nonneg hu0 hw0) (by positivity)).2 hsum
        _ = _ := by ring
    have hexp :
        Real.exp (-(BQ p z.1 + BQ p z.2) / 2) ≤
        Real.exp (-(v / 2) * (SQ z.1 + SQ z.2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      GI p z ≤
          Real.exp (-(v / 2) * (SQ z.1 + SQ z.2)) *
            (K ^ 2 * (SQ z.1 + SQ z.2) ^ 2) :=
        mul_le_mul hexp hsq (sq_nonneg _) (Real.exp_pos _).le
      _ = K ^ 2 * ((SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-(v / 2) * (SQ z.1 + SQ z.2))) := by ring

theorem gaussian_limit_integral_pos [Nonempty ι] (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    0 < ∫ z : (ι → ℝ) × (ι → ℝ), GI p z := by
  classical
  let j : ι := Classical.choice inferInstance
  let e : ι → ℝ := Pi.single j 1
  have he : e ≠ 0 := by
    intro h
    have hj := congrFun h j
    simp [e] at hj
  have hQ := bernoulliQuadratic_pos_of_ne_zero p e hp hp1 he
  apply integral_pos_of_integrable_nonneg_nonzero
    (x := ((0 : ι → ℝ), e))
    (continuous_gaussianLimitIntegrand p) (integrable_gaussianLimitIntegrand p hp hp1)
    (fun z => gaussianLimitIntegrand_nonneg p z)
  have hz : 0 < GI p ((0 : ι → ℝ), e) := by
    unfold GI
    simp only [bernoulliQuadratic_zero, zero_add, zero_sub, neg_sq]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos hQ)
  exact hz.ne'

end GPBeta.Glasby

end

end

section

namespace GPBeta.Glasby

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem rescaledDoubleCube_measurableSet (n : ℕ) :
    MeasurableSet (RD ι n) := by
  have hleft : MeasurableSet (⋂ i : ι,
      {z : (ι → ℝ) × (ι → ℝ) | |RV n z.1 i| ≤ Real.pi}) := by
    apply MeasurableSet.iInter
    intro i
    apply IsClosed.measurableSet
    apply isClosed_le
    · unfold RV
      fun_prop
    · exact continuous_const
  have hright : MeasurableSet (⋂ i : ι,
      {z : (ι → ℝ) × (ι → ℝ) | |RV n z.2 i| ≤ Real.pi}) := by
    apply MeasurableSet.iInter
    intro i
    apply IsClosed.measurableSet
    apply isClosed_le
    · unfold RV
      fun_prop
    · exact continuous_const
  convert hleft.inter hright using 1
  ext z
  simp [RD]

theorem scaledFourierIntegrand_aestronglyMeasurable (p : ℝ) (n : ℕ) :
    AEStronglyMeasurable (SF (ι := ι) p n) := by
  have hcont : Continuous (RS (ι := ι) p n) := by
    unfold RS RV BP BF
    fun_prop
  exact hcont.aestronglyMeasurable.indicator (rescaledDoubleCube_measurableSet n)

theorem eventually_mem_rescaledDoubleCube (z : (ι → ℝ) × (ι → ℝ)) :
    ∀ᶠ n : ℕ in atTop, z ∈ RD ι n := by
  have hcoord (u : ι → ℝ) (i : ι) :
      ∀ᶠ n : ℕ in atTop, |RV n u i| ≤ Real.pi := by
    have h := (tendsto_div_sqrt_nat (u i)).abs
    have hlt := h.eventually_lt_const (show |(0 : ℝ)| < Real.pi by
      simpa using Real.pi_pos)
    exact hlt.mono fun _ hn => hn.le
  have hleft : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset ι),
      |RV n z.1 i| ≤ Real.pi :=
    (Finset.eventually_all Finset.univ).2 (fun i _ => hcoord z.1 i)
  have hright : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset ι),
      |RV n z.2 i| ≤ Real.pi :=
    (Finset.eventually_all Finset.univ).2 (fun i _ => hcoord z.2 i)
  filter_upwards [hleft, hright] with n hn hn'
  exact ⟨fun i => hn i (Finset.mem_univ i), fun i => hn' i (Finset.mem_univ i)⟩

theorem rawScaledDeterminantIntegrand_tendsto (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => RS p n z) atTop
      (𝓝 ((GI p z : ℂ) / 4)) := by
  have h := scaled_determinant_pointwise_limit
    (bernoulliPhi_tendsto_scaled p z.1) (bernoulliPhi_tendsto_scaled p z.2)
    (bernoulliPhi_scaled_sub_limit p z.1 hp hp1)
    (bernoulliPhi_scaled_sub_limit p z.2 hp hp1)
  have hvalue :
      Complex.exp (-((BQ p z.1 : ℝ) : ℂ) / 2 +
          -((BQ p z.2 : ℝ) : ℂ) / 2) *
        (-((BQ p z.1 : ℝ) : ℂ) / 2 -
          -((BQ p z.2 : ℝ) : ℂ) / 2) ^ 2 =
      (GI p z : ℂ) / 4 := by
    rw [show -((BQ p z.1 : ℝ) : ℂ) / 2 +
        -((BQ p z.2 : ℝ) : ℂ) / 2 =
        ((-(BQ p z.1 + BQ p z.2) / 2 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_exp]
    unfold GI
    push_cast
    ring
  rw [hvalue] at h
  exact h

theorem scaledFourierIntegrand_tendsto (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => SF p n z) atTop
      (𝓝 ((GI p z : ℂ) / 4)) := by
  apply (tendsto_congr' ?_).mpr (rawScaledDeterminantIntegrand_tendsto p hp hp1 z)
  exact (eventually_mem_rescaledDoubleCube z).mono fun n hn => by
    simp only [SF, Set.indicator_of_mem hn]

theorem integral_scaledFourierIntegrand_tendsto (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => ∫ z : (ι → ℝ) × (ι → ℝ), SF p n z)
      atTop (𝓝 (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ) / 4)) := by
  let c : ℝ := p * (1 - p) / Real.pi ^ 2
  let K : ℝ := 3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)
  let H : ((ι → ℝ) × (ι → ℝ)) → ℝ := fun z =>
    K ^ 2 * (SQ z.1 + SQ z.2) ^ 2 *
      Real.exp (-c * (SQ z.1 + SQ z.2))
  have hc : 0 < c := div_pos (mul_pos hp (sub_pos.mpr hp1))
    (sq_pos_of_pos Real.pi_pos)
  have hint : Integrable H := by
    have h := (integrable_double_gaussianEnvelope (ι := ι) c hc).const_mul (K ^ 2)
    simpa only [H, mul_assoc] using h
  apply tendsto_integral_filter_of_dominated_convergence H
  · exact Eventually.of_forall (scaledFourierIntegrand_aestronglyMeasurable p)
  · exact (eventually_ge_atTop (2 : ℕ)).mono fun n hn =>
      Eventually.of_forall (scaledFourierIntegrand_norm_le p hp.le hp1.le n hn)
  · exact hint
  · exact Eventually.of_forall (scaledFourierIntegrand_tendsto p hp.le hp1.le)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem integral_gaussian_limit_div_four :
    (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ) / 4) =
      (((∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4 : ℝ) : ℂ) := by
  rw [integral_div, integral_complex_ofReal]
  push_cast
  rfl

theorem integral_scaledFourierIntegrand_re_tendsto (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ =>
      (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re)
      atTop (𝓝 ((∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (integral_scaledFourierIntegrand_tendsto (ι := ι) p hp hp1)
  rw [integral_gaussian_limit_div_four] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using h

theorem eventually_pos_re_integral_scaledFourierIntegrand [Nonempty ι]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re := by
  have hpositive : 0 <
      (∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4 :=
    div_pos (gaussian_limit_integral_pos p hp hp1) (by norm_num)
  exact (integral_scaledFourierIntegrand_re_tendsto p hp hp1).eventually_const_lt hpositive

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open MeasureTheory

theorem doubleCoordinate_finrank (d : ℕ) :
    Module.finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2 * d := by
  simp [Module.finrank_prod, two_mul]

theorem sqrt_pow_double_dimension (n d : ℕ) :
    (Real.sqrt (n : ℝ)) ^ (2 * d) = (n : ℝ) ^ d := by
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem integral_rescale_sqrt (d n : ℕ)
    (f : ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), f ((Real.sqrt (n : ℝ))⁻¹ • z)) =
      (n : ℝ) ^ d • ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  have : Measure.IsAddHaarMeasure
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
    infer_instance
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) f (Real.sqrt_nonneg (n : ℝ))
  simpa only [doubleCoordinate_finrank, sqrt_pow_double_dimension] using h

end GPBeta.Glasby

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set
open scoped BigOperators

private def BW (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private def FC (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)

theorem fourierCube_isCompact (d : ℕ) : IsCompact (FC d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem integral_integer_character (k : ℤ) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · rw [if_neg hk]
    have hki : (k : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hre : (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) := by
      funext t
      congr 1
      ring
    rw [hre, integral_exp_mul_complex hki]
    have hend : Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show ((k : ℂ) * Complex.I) * (Real.pi : ℂ) =
        ((k : ℂ) * (Real.pi : ℂ)) * Complex.I by ring]
      rw [show ((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) =
        (-((k : ℂ) * (Real.pi : ℂ))) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.sin_int_mul_pi,
        neg_zero, zero_mul, add_zero]
    rw [hend, sub_self, zero_div]

theorem bernoulliFactor_pow_expansion (p t : ℝ) (n : ℕ) :
    BF p t ^ n =
      ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
  unfold BF
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [BW, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, mul_pow]
  rw [← Complex.exp_nat_mul]
  push_cast
  simp only [mul_assoc]
  ring

theorem bernoulliFactor_pow_twist_expansion (p t : ℝ) (n k : ℕ) :
    BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (n + 1), (BW n p j : ℂ) *
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
  rw [bernoulliFactor_pow_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem integral_bernoulliFactor_pow_twist (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (BW n p k : ℂ) := by
  simp_rw [bernoulliFactor_pow_twist_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_integer_character]
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    simp [sub_eq_zero, hk', mul_comm]
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

theorem setIntegral_bernoulliFactor_pow_twist (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi,
      BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (BW n p k : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact integral_bernoulliFactor_pow_twist p n k hk

theorem fourierCube_integral_prod (d : ℕ) (f : ℝ → ℂ) :
    (∫ θ : Fin d → ℝ in FC d, ∏ i, f (θ i)) =
      (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi, f t) ^ d := by
  unfold FC
  change (∫ θ : Fin d → ℝ, ∏ i, f (θ i)
      ∂((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_pow]
  simp

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set
open scoped BigOperators

theorem bernoulliPhi_pow_expansion (d : ℕ) (p : ℝ) (θ : Fin d → ℝ) (n : ℕ) :
    BP p θ ^ n =
      ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i) ^ n *
          Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I)) := by
  unfold BP
  rw [mul_pow, ← Finset.prod_pow, bernoulliFactor_pow_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : Complex.exp ((k : ℂ) * ((-∑ i, θ i : ℝ) : ℂ) * Complex.I) =
      ∏ i : Fin d, Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [hexp, Finset.prod_mul_distrib]
  ring

theorem integral_bernoulliPhi_pow (d n : ℕ) (p : ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) =
      (2 * Real.pi : ℂ) ^ d *
        ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) ^ (d + 1) := by
  have hexpand :
      (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) =
        ∫ θ : Fin d → ℝ in FC d,
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i) ^ n *
              Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun θ => bernoulliPhi_pow_expansion d p θ n)
  rw [hexpand, integral_finsetSum]
  · calc
      (∑ k ∈ Finset.range (n + 1),
          ∫ θ : Fin d → ℝ in FC d, (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i) ^ n *
              Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I))) =
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
            ((2 * Real.pi : ℂ) * (BW n p k : ℂ)) ^ d := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [integral_const_mul, fourierCube_integral_prod d
            (fun t : ℝ => BF p t ^ n *
              Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)),
          setIntegral_bernoulliFactor_pow_twist p n k
            (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      _ = (2 * Real.pi : ℂ) ^ d *
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) ^ (d + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_pow, pow_succ]
        ring
  · intro k hk
    have hcont : Continuous (fun θ : Fin d → ℝ => (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i) ^ n *
          Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I))) := by
      unfold BF
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem binomialWeight_normalized (n k : ℕ) (a : ℝ)
    (ha : 0 < a) (hk : k ≤ n) :
    BW n (a / (1 + a)) k =
      ((n.choose k : ℝ) * a ^ k) / (1 + a) ^ n := by
  have hb : 1 + a ≠ 0 := by linarith
  have hs : 1 - a / (1 + a) = 1 / (1 + a) := by
    field_simp
    ring
  unfold BW
  rw [hs, div_pow, div_pow, one_pow]
  have hden : (1 + a) ^ k * (1 + a) ^ (n - k) = (1 + a) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hden]
  field_simp [hb]

theorem sum_binomialWeight_pow (d n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ k ∈ Finset.range (n + 1), BW n (a / (1 + a)) k ^ (d + 1)) =
      DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1),
        term n (d + 1) a k / (1 + a) ^ ((d + 1) * n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [binomialWeight_normalized n k a ha
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), div_pow, ← pow_mul,
        Nat.mul_comm n (d + 1)]
      rfl
    _ = DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) := by
      rw [← Finset.sum_div]
      rfl

theorem denominator_fourier_identity (d n : ℕ) (a : ℝ) (ha : 0 < a) :
    ((DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) : ℝ) : ℂ) =
      (∫ θ : Fin d → ℝ in FC d,
        BP (a / (1 + a)) θ ^ n) / (2 * Real.pi : ℂ) ^ d := by
  have hs : (∑ k ∈ Finset.range (n + 1),
      (BW n (a / (1 + a)) k : ℂ) ^ (d + 1)) =
      ((DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) : ℝ) : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_binomialWeight_pow d n a ha)
    simpa using h
  have hi := integral_bernoulliPhi_pow d n (a / (1 + a))
  rw [hs] at hi
  have hpi : (2 * Real.pi : ℂ) ^ d ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Real.two_pi_pos.ne'
  apply (eq_div_iff hpi).2
  simpa only [mul_comm] using hi.symm

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set

private def UD {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p z.1 * BP p z.2) ^ (n - 1) *
    (BP p z.1 - BP p z.2) ^ 2

private def CF (d n : ℕ) (p : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ :=
  (FC d ×ˢ FC d).indicator (UD p n)

theorem RVeq {ι : Type*} (n : ℕ) (u : ι → ℝ) :
    RV n u = (Real.sqrt (n : ℝ))⁻¹ • u := by
  ext i
  simp [RV, div_eq_mul_inv, smul_eq_mul, mul_comm]

theorem rescaledDoubleCube_eq_preimage (d n : ℕ) :
    RD (Fin d) n =
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (Real.sqrt (n : ℝ))⁻¹ • z) ⁻¹'
        (FC d ×ˢ FC d) := by
  have hc (u : Fin d → ℝ) : u ∈ FC d ↔ ∀ i, |u i| ≤ Real.pi := by
    constructor
    · intro hu i
      exact abs_le.mpr (Set.mem_Icc.mp ((Set.mem_pi.mp hu) i (Set.mem_univ i)))
    · intro hu
      exact Set.mem_pi.mpr (fun i _ => Set.mem_Icc.mpr (abs_le.mp (hu i)))
  ext z
  change ((∀ i, |RV n z.1 i| ≤ Real.pi) ∧
      (∀ i, |RV n z.2 i| ≤ Real.pi)) ↔
    ((Real.sqrt (n : ℝ))⁻¹ • z.1 ∈ FC d ∧
      (Real.sqrt (n : ℝ))⁻¹ • z.2 ∈ FC d)
  rw [hc, hc, RVeq n z.1, RVeq n z.2]

theorem scaledFourierIntegrand_eq_cube_rescale (d n : ℕ) (p : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    SF p n z = (n : ℂ) ^ 2 *
      CF d n p ((Real.sqrt (n : ℝ))⁻¹ • z) := by
  classical
  have hmem : z ∈ RD (Fin d) n ↔
      (Real.sqrt (n : ℝ))⁻¹ • z ∈ FC d ×ˢ FC d := by
    rw [rescaledDoubleCube_eq_preimage]
    rfl
  by_cases hz : z ∈ RD (Fin d) n
  · have hz' := hmem.mp hz
    rw [SF, Set.indicator_of_mem hz,
      CF, Set.indicator_of_mem hz']
    have hscale : (Real.sqrt (n : ℝ))⁻¹ • z =
        (RV n z.1, RV n z.2) := by
      rw [RVeq, RVeq]
      rfl
    rw [hscale]
    dsimp [RS, UD]
    rw [mul_pow]
    ring
  · have hz' : (Real.sqrt (n : ℝ))⁻¹ • z ∉ FC d ×ˢ FC d :=
      fun h => hz (hmem.mpr h)
    rw [SF, Set.indicator_of_notMem hz,
      CF, Set.indicator_of_notMem hz', mul_zero]

theorem integral_scaledFourierIntegrand_eq (d n : ℕ) (p : ℝ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
      (n : ℂ) ^ (d + 2) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1 * BP p z.2) ^ (n - 1) *
            (BP p z.1 - BP p z.2) ^ 2 := by
  have hS : MeasurableSet (FC d ×ˢ FC d) :=
    (fourierCube_isCompact d).measurableSet.prod (fourierCube_isCompact d).measurableSet
  calc
    _ = (n : ℂ) ^ 2 *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ),
          CF d n p ((Real.sqrt (n : ℝ))⁻¹ • z) := by
      simp_rw [scaledFourierIntegrand_eq_cube_rescale]
      rw [integral_const_mul]
    _ = (n : ℂ) ^ (d + 2) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), CF d n p z := by
      rw [integral_rescale_sqrt]
      simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast, pow_add]
      ring
    _ = _ := by
      congr 1
      change (∫ z : (Fin d → ℝ) × (Fin d → ℝ),
          (FC d ×ˢ FC d).indicator (UD p n) z) =
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          UD p n z
      exact integral_indicator hS

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set

theorem moment_determinant_identity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (φ : α → ℂ)
    (hφ : ∀ k : ℕ, Integrable (fun x => φ x ^ k) μ) (n : ℕ) :
    (∫ x, φ x ^ n ∂μ) * (∫ x, φ x ^ (n + 2) ∂μ) -
        (∫ x, φ x ^ (n + 1) ∂μ) ^ 2 =
      (1 / 2 : ℂ) * ∫ z : α × α,
        (φ z.1 * φ z.2) ^ n * (φ z.1 - φ z.2) ^ 2 ∂μ.prod μ := by
  have hleft := (hφ (n + 2)).mul_prod (hφ n)
  have hright := (hφ n).mul_prod (hφ (n + 2))
  have hmiddle := ((hφ (n + 1)).mul_prod (hφ (n + 1))).const_mul (2 : ℂ)
  have halgebra : (fun z : α × α =>
      (φ z.1 * φ z.2) ^ n * (φ z.1 - φ z.2) ^ 2) =
      fun z => (φ z.1 ^ (n + 2) * φ z.2 ^ n + φ z.1 ^ n * φ z.2 ^ (n + 2)) -
        2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) := by
    funext z
    simp only [mul_pow, pow_succ]
    ring
  have hsub :
      (∫ z : α × α, (φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2)) -
        2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ) -
      ∫ z : α × α, 2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_sub (hleft.add hright) hmiddle
  have hadd : (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n ∂μ.prod μ) +
      ∫ z : α × α, φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_add hleft hright
  rw [halgebra, hsub, hadd, integral_const_mul,
    integral_prod_mul (fun x => φ x ^ (n + 2)) (fun y => φ y ^ n),
    integral_prod_mul (fun x => φ x ^ n) (fun y => φ y ^ (n + 2)),
    integral_prod_mul (fun x => φ x ^ (n + 1)) (fun y => φ y ^ (n + 1))]
  ring

theorem bernoulliPhi_pow_integrableOn (d : ℕ) (p : ℝ) (n : ℕ) :
    IntegrableOn (fun θ : Fin d → ℝ => BP p θ ^ n) (FC d) := by
  have hcont : Continuous (fun θ : Fin d → ℝ => BP p θ ^ n) := by
    unfold BP BF
    fun_prop
  exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem bernoulliPhi_integral_determinant (d n : ℕ) (p : ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) *
        (∫ θ : Fin d → ℝ in FC d, BP p θ ^ (n + 2)) -
        (∫ θ : Fin d → ℝ in FC d, BP p θ ^ (n + 1)) ^ 2 =
      (1 / 2 : ℂ) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1 * BP p z.2) ^ n *
            (BP p z.1 - BP p z.2) ^ 2
          ∂(volume : Measure (Fin d → ℝ)).prod volume := by
  have h := moment_determinant_identity
    ((volume : Measure (Fin d → ℝ)).restrict (FC d))
    (BP p) (fun k => bernoulliPhi_pow_integrableOn d p k) n
  rw [Measure.prod_restrict] at h
  exact h

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set

private def ND (l : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  DN l a n / (1 + a) ^ (l * n)

private def CD (d : ℕ) (p : ℝ) (n : ℕ) : ℂ :=
  ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
    (BP p z.1 * BP p z.2) ^ (n - 1) *
      (BP p z.1 - BP p z.2) ^ 2
    ∂(volume : Measure (Fin d → ℝ)).prod volume

theorem normalizedDenominator_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    0 < ND l a n := by
  exact div_pos (DP l a ha.le n) (pow_pos (by linarith) _)

theorem normalizedDenominator_fourier_determinant (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ((ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) *
        CD d (a / (1 + a)) n := by
  let p : ℝ := a / (1 + a)
  let I : ℕ → ℂ := fun k =>
    ∫ θ : Fin d → ℝ in FC d, BP p θ ^ k
  let J : ℂ := CD d p n
  have hA (k : ℕ) : (ND (d + 1) a k : ℂ) =
      I k / (2 * Real.pi : ℂ) ^ d := by
    simpa only [ND, I, p] using denominator_fourier_identity d k a ha
  have he1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have he2 : n - 1 + 2 = n + 1 := by omega
  have hdet : I (n - 1) * I (n + 1) - I n ^ 2 = (1 / 2 : ℂ) * J := by
    have h := bernoulliPhi_integral_determinant d (n - 1) p
    simpa only [I, J, CD, he1, he2] using h
  have hpow : ((2 * Real.pi : ℂ) ^ d) ^ 2 = (2 * Real.pi : ℂ) ^ (2 * d) := by
    rw [← pow_mul]
    congr 1
    omega
  change ((ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) * J
  push_cast
  rw [hA (n - 1), hA (n + 1), hA n, div_mul_div_comm, div_pow,
    ← pow_two, ← sub_div, hdet, hpow]
  calc
    ((1 / 2 : ℂ) * J) / (2 * Real.pi : ℂ) ^ (2 * d) =
        (J / 2) / (2 * Real.pi : ℂ) ^ (2 * d) := by congr 1; ring
    _ = J / (2 * (2 * Real.pi : ℂ) ^ (2 * d)) := div_div _ _ _
    _ = (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) * J := by ring

theorem normalizedDenominator_fourier_determinant_re (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 =
      (1 / (2 * (2 * Real.pi) ^ (2 * d))) *
        (CD d (a / (1 + a)) n).re := by
  have hc : (((1 / (2 * (2 * Real.pi) ^ (2 * d)) : ℝ)) : ℂ) =
      1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d)) := by
    push_cast
    rfl
  have h := normalizedDenominator_fourier_determinant d n a ha hn
  rw [← hc] at h
  have hre := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

theorem denominator_determinant_eq_normalized (l n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    DN l a (n - 1) * DN l a (n + 1) - DN l a n ^ 2 =
      (1 + a) ^ (2 * l * n) *
        (ND l a (n - 1) * ND l a (n + 1) -
          ND l a n ^ 2) := by
  have hb : 1 + a ≠ 0 := by linarith
  have hD (k : ℕ) : DN l a k =
      ND l a k * (1 + a) ^ (l * k) := by
    exact (div_mul_cancel₀ (DN l a k) (pow_ne_zero _ hb)).symm
  have he : (n - 1) + (n + 1) = 2 * n := by omega
  have hexp : l * (n - 1) + l * (n + 1) = 2 * l * n := by
    calc
      _ = l * ((n - 1) + (n + 1)) := by ring
      _ = l * (2 * n) := by rw [he]
      _ = _ := by ring
  have hprod : (1 + a) ^ (l * (n - 1)) * (1 + a) ^ (l * (n + 1)) =
      (1 + a) ^ (2 * l * n) := by rw [← pow_add, hexp]
  have hsq : ((1 + a) ^ (l * n)) ^ 2 = (1 + a) ^ (2 * l * n) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hD (n - 1), hD (n + 1), hD n]
  calc
    _ = (ND l a (n - 1) * ND l a (n + 1)) *
        ((1 + a) ^ (l * (n - 1)) * (1 + a) ^ (l * (n + 1))) -
        ND l a n ^ 2 * ((1 + a) ^ (l * n)) ^ 2 := by ring
    _ = _ := by rw [hprod, hsq]; ring

theorem denominator_strict_logConvex_of_normalized (l n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < ND l a (n - 1) * ND l a (n + 1) -
      ND l a n ^ 2) :
    DN l a n ^ 2 < DN l a (n - 1) * DN l a (n + 1) := by
  have h := mul_pos (pow_pos (show 0 < 1 + a by linarith) (2 * l * n)) hpos
  rw [← denominator_determinant_eq_normalized l n a ha hn] at h
  exact sub_pos.mp h

theorem denominator_strict_logConvex_of_cube_integral_re_pos (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < (CD d (a / (1 + a)) n).re) :
    DN (d + 1) a n ^ 2 <
      DN (d + 1) a (n - 1) * DN (d + 1) a (n + 1) := by
  apply denominator_strict_logConvex_of_normalized (d + 1) n a ha hn
  rw [normalizedDenominator_fourier_determinant_re d n a ha hn]
  exact mul_pos (by positivity) hpos

end GPBeta.Glasby

end

end

section

namespace GPBeta.Glasby

open Filter MeasureTheory
open scoped Topology

theorem cubeDeterminantIntegral_re_pos_of_scaled_integral_re_pos
    (d n : ℕ) (p : ℝ) (hn : 1 ≤ n)
    (hpos : 0 < (∫ z : (Fin d → ℝ) × (Fin d → ℝ),
      SF p n z).re) :
    0 < (CD d p n).re := by
  have hscale :
      (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
        (((n : ℝ) ^ (d + 2) : ℝ) : ℂ) * CD d p n := by
    simpa only [Measure.volume_eq_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
      CD] using integral_scaledFourierIntegrand_eq d n p
  have hre := congrArg Complex.re hscale
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (mul_pos_iff_of_pos_left (pow_pos hn0 (d + 2))).mp
  rwa [← hre]

theorem denominator_eventually_strict_logConvex_succ
    (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN (d + 1) a n ^ 2 <
        DN (d + 1) a (n - 1) * DN (d + 1) a (n + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < a / (1 + a) := div_pos ha (by linarith)
  have hp1 : a / (1 + a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsign := eventually_pos_re_integral_scaledFourierIntegrand
    (ι := Fin d) (a / (1 + a)) hp hp1
  filter_upwards [hsign, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  exact denominator_strict_logConvex_of_cube_integral_re_pos d n a ha hn1
    (cubeDeterminantIntegral_re_pos_of_scaled_integral_re_pos
      d n (a / (1 + a)) hn1 hn)

theorem denominator_eventually_strict_logConvex
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n ^ 2 <
        DN l a (n - 1) * DN l a (n + 1) := by
  have hl' : l - 1 + 1 = l := by omega
  simpa only [hl'] using
    denominator_eventually_strict_logConvex_succ (l - 1) (by omega) a ha

theorem denominator_eventually_logConvex
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n ^ 2 ≤
        DN l a (n - 1) * DN l a (n + 1) :=
  (denominator_eventually_strict_logConvex l hl a ha).mono fun _ hn => hn.le

theorem denominator_strict_logConvex_from
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
      DN l a n ^ 2 <
        DN l a (n - 1) * DN l a (n + 1) := by
  exact eventually_atTop.1 (denominator_eventually_strict_logConvex l hl a ha)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

theorem byun_poznanovic_conjecture_b : ConjectureB := by
  exact conjectureB_of_eventual_denominator_logConvex
    (fun l hl a ha => denominator_eventually_logConvex l hl a ha)

theorem powered_binomial_ratio_eventual_logConcavity
    (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ r : ℕ, 1 ≤ r → r < m →
      ratio m l a (r - 1) * ratio m l a (r + 1) ≤ ratio m l a r ^ 2 := by
  obtain ⟨M, hM⟩ := byun_poznanovic_conjecture_b l hl a ha
  refine ⟨M, fun m hm r hr1 hrm => ?_⟩
  exact hM m hm (by omega) r hr1 hrm

end GPBeta.Glasby

end

open Filter in
theorem GPBeta.logConcave :
    ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a → ∀ᶠ m in atTop,
      OMA.S_arxiv_2604_14639.LogConcave (OMA.S_arxiv_2604_14639.x m l a) m := by
  intro l hl a ha
  obtain ⟨M, hM⟩ := GPBeta.Glasby.byun_poznanovic_conjecture_b l hl a ha
  rw [Filter.eventually_atTop]
  refine ⟨max M 1, fun m hm => ?_⟩
  intro i hi him
  exact hM m (le_of_max_le_left hm) (le_of_max_le_right hm) i hi him

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2604.14639.R1.H4.lean
/-!
Asymptotics of the maximum of the generalized Glasby-Paseman sequence (`arxiv-2604.14639.R1.H4`).
-/

namespace OMA.Arxiv2604H4

open Filter Topology Finset Real MeasureTheory Stirling OMA.S_arxiv_2604_14639

private noncomputable def binomP (n : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  (n.choose i : ℝ) * α ^ i * (1 - α) ^ (n - i)

private noncomputable def paramP (a : ℝ) : ℝ := a / (1 + a)
private noncomputable def paramQ (a : ℝ) : ℝ := 1 / (1 + a)
private noncomputable def paramT (a : ℝ) : ℝ := a / (1 + 2 * a)

private noncomputable def normNum (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range (r + 1), binomP m (paramT a) i ^ l * (paramQ a) ^ ((r - i) * l)

private noncomputable def normDen (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range (r + 1), binomP r (paramP a) i ^ l

private noncomputable def asymNorm (m l : ℕ) (a : ℝ) : ℝ :=
  ((1 / √(2 * π * m * (paramT a * (1 - paramT a)))) ^ l *
      (1 / (1 - (paramQ a) ^ l))) /
    (1 / (√l *
      (√(2 * π * (paramT a * m) * (paramP a * paramQ a))) ^ (l - 1)))

private lemma paramP_pos {a : ℝ} (ha : 0 < a) : 0 < paramP a := by
  unfold paramP; positivity

private lemma paramP_lt_one {a : ℝ} (ha : 0 < a) : paramP a < 1 := by
  unfold paramP; rw [div_lt_one (by positivity)]; linarith

private lemma one_sub_paramP {a : ℝ} (ha : 0 < a) : 1 - paramP a = paramQ a := by
  unfold paramP paramQ; field_simp; ring

private lemma paramQ_pos {a : ℝ} (ha : 0 < a) : 0 < paramQ a := by
  unfold paramQ; positivity

private lemma paramQ_lt_one {a : ℝ} (ha : 0 < a) : paramQ a < 1 := by
  unfold paramQ; rw [div_lt_one (by positivity)]; linarith

private lemma paramT_pos {a : ℝ} (ha : 0 < a) : 0 < paramT a := by
  unfold paramT; positivity

private lemma paramT_lt_one {a : ℝ} (ha : 0 < a) : paramT a < 1 := by
  unfold paramT; rw [div_lt_one (by positivity)]; linarith

private lemma one_sub_paramT {a : ℝ} (ha : 0 < a) :
    1 - paramT a = (1 + a) / (1 + 2 * a) := by
  unfold paramT; field_simp; ring

private lemma binomP_nonneg {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : ℕ) :
    0 ≤ binomP n α i := by
  unfold binomP
  have h1' : 0 ≤ 1 - α := sub_nonneg.mpr h1
  positivity

private lemma binomP_sum_eq_one (n : ℕ) (α : ℝ) :
    ∑ i ∈ range (n + 1), binomP n α i = 1 := by
  unfold binomP
  have h := (add_pow α (1 - α) n).symm
  simp only [add_sub_cancel, one_pow] at h
  calc
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * α ^ i * (1 - α) ^ (n - i)
      = ∑ i ∈ range (n + 1), α ^ i * (1 - α) ^ (n - i) * (n.choose i : ℝ) :=
          sum_congr rfl fun i _ => by ring
    _ = 1 := h

private lemma binomP_le_one {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : ℕ) :
    binomP n α i ≤ 1 := by
  by_cases hi : i ≤ n
  · calc binomP n α i
        ≤ ∑ j ∈ range (n + 1), binomP n α j :=
          single_le_sum (fun j _ => binomP_nonneg h0 h1 j)
            (mem_range.mpr (by omega))
      _ = 1 := binomP_sum_eq_one n α
  · unfold binomP
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma binomP_succ {n i : ℕ} {α : ℝ} (hin : i < n) :
    binomP n α (i + 1) * ((i + 1) * (1 - α)) = binomP n α i * ((n - i) * α) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hin.le] at h
  unfold binomP
  rw [show n - i = n - (i + 1) + 1 by omega, pow_succ, pow_succ]
  linear_combination (α ^ i * α * (1 - α) ^ (n - (i + 1)) * (1 - α)) * h

private lemma binomP_mono_left {n i j : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hij : i ≤ j) (hjn : j ≤ n) (hj : (j : ℝ) ≤ (n + 1 : ℝ) * α) :
    binomP n α i ≤ binomP n α j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    push_cast at hj
    refine (ih (by omega) (by linarith)).trans (le_of_mul_le_mul_right ?_
      (by nlinarith : (0 : ℝ) < (k + 1) * (1 - α)))
    rw [binomP_succ (by omega)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (binomP_nonneg h0.le h1.le k)

private lemma binomP_anti_right {n j i : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hji : j ≤ i) (hin : i ≤ n) (hj : (n + 1 : ℝ) * α ≤ (j + 1 : ℝ)) :
    binomP n α i ≤ binomP n α j := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hk
    refine le_trans (le_of_mul_le_mul_right ?_ (by nlinarith : (0 : ℝ) < (k + 1) * (1 - α)))
      (ih (by omega))
    rw [binomP_succ (by omega)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (binomP_nonneg h0.le h1.le k)

private lemma binomP_le_mode {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (i : ℕ) :
    binomP n α i ≤ binomP n α ⌊(n + 1 : ℝ) * α⌋₊ := by
  set k₀ : ℕ := ⌊(n + 1 : ℝ) * α⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ (n + 1 : ℝ) * α :=
    Nat.floor_le (mul_nonneg (by positivity) h0.le)
  have hk₀_lt : (n + 1 : ℝ) * α < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₀_n : k₀ ≤ n := by
    by_contra hbad
    have h1' : (n + 1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k₀)
    have h2' : (n + 1 : ℝ) * α < (n + 1 : ℝ) :=
      mul_lt_of_lt_one_right (by positivity) h1
    linarith
  by_cases hi : i ≤ n
  · by_cases hik : i ≤ k₀
    · exact binomP_mono_left h0 h1 hik hk₀_n hk₀_le
    · exact binomP_anti_right h0 h1 (by omega) hi hk₀_lt.le
  · unfold binomP
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact binomP_nonneg h0.le h1.le k₀

private lemma x_eq_normalized {m l r : ℕ} {a : ℝ} (ha : 0 < a) (_hl : 0 < l) (hrm : r ≤ m) :
    x m l a r = ((1 + 2 * a) / (1 + a)) ^ (m * l) * (normNum m l a r / normDen l a r) := by
  have hp1 : 0 < 1 + a := by linarith
  have hp2 : 0 < 1 + 2 * a := by linarith
  have hnum_term : ∀ i ∈ range (r + 1),
      ((m.choose i : ℝ) * a ^ i) ^ l =
        ((1 + 2 * a) / (1 + a)) ^ (m * l) * (1 + a) ^ (r * l) *
          (binomP m (paramT a) i ^ l * (paramQ a) ^ ((r - i) * l)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have him : i ≤ m := hir.trans hrm
    have h1 : (m.choose i : ℝ) * a ^ i =
        ((1 + 2 * a) / (1 + a)) ^ m * (1 + a) ^ r *
          (binomP m (paramT a) i * (paramQ a) ^ (r - i)) := by
      unfold binomP
      rw [one_sub_paramT ha]
      unfold paramT paramQ
      have hm_split : i + (m - i) = m := Nat.add_sub_cancel' him
      have hpow2 : (1 + 2 * a) ^ i * (1 + 2 * a) ^ (m - i) = (1 + 2 * a) ^ m := by
        rw [← pow_add, hm_split]
      rw [div_pow, div_pow, div_pow, div_pow, one_pow]
      field_simp
      have h1a : (1 + a) ^ m * (1 + a) ^ (r - i) = (1 + a) ^ r * (1 + a) ^ (m - i) := by
        rw [← pow_add, ← pow_add, show m + (r - i) = r + (m - i) by omega]
      calc (m.choose i : ℝ) * (1 + a) ^ m * (1 + 2 * a) ^ i * (1 + 2 * a) ^ (m - i) *
            (1 + a) ^ (r - i)
          = (m.choose i : ℝ) * ((1 + 2 * a) ^ i * (1 + 2 * a) ^ (m - i)) *
              ((1 + a) ^ m * (1 + a) ^ (r - i)) := by ring
        _ = (m.choose i : ℝ) * (1 + 2 * a) ^ m * ((1 + a) ^ r * (1 + a) ^ (m - i)) := by
            rw [hpow2, h1a]
        _ = (m.choose i : ℝ) * (1 + 2 * a) ^ m * (1 + a) ^ r * (1 + a) ^ (m - i) := by ring
    calc
      ((m.choose i : ℝ) * a ^ i) ^ l
        = (((1 + 2 * a) / (1 + a)) ^ m * (1 + a) ^ r *
            (binomP m (paramT a) i * (paramQ a) ^ (r - i))) ^ l := by rw [h1]
      _ = ((1 + 2 * a) / (1 + a)) ^ (m * l) * (1 + a) ^ (r * l) *
            (binomP m (paramT a) i ^ l * (paramQ a) ^ ((r - i) * l)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hden_term : ∀ i ∈ range (r + 1),
      ((r.choose i : ℝ) * a ^ i) ^ l = (1 + a) ^ (r * l) * binomP r (paramP a) i ^ l := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : (r.choose i : ℝ) * a ^ i = (1 + a) ^ r * binomP r (paramP a) i := by
      unfold binomP
      rw [one_sub_paramP ha]
      unfold paramP paramQ
      rw [div_pow, div_pow, one_pow]
      have hpow : (1 + a) ^ i * (1 + a) ^ (r - i) = (1 + a) ^ r := by
        rw [← pow_add, Nat.add_sub_cancel' hir]
      field_simp
      rw [mul_assoc, hpow]
    calc
      ((r.choose i : ℝ) * a ^ i) ^ l
        = ((1 + a) ^ r * binomP r (paramP a) i) ^ l := by rw [h1]
      _ = (1 + a) ^ (r * l) * binomP r (paramP a) i ^ l := by rw [mul_pow, ← pow_mul]
  have hnum_sum : ∑ i ∈ range (r + 1), ((m.choose i : ℝ) * a ^ i) ^ l =
      ((1 + 2 * a) / (1 + a)) ^ (m * l) * (1 + a) ^ (r * l) * normNum m l a r := by
    rw [sum_congr rfl hnum_term, ← mul_sum]
    rfl
  have hden_sum : ∑ i ∈ range (r + 1), ((r.choose i : ℝ) * a ^ i) ^ l =
      (1 + a) ^ (r * l) * normDen l a r := by
    rw [sum_congr rfl hden_term, ← mul_sum]
    rfl
  have hden_pos : 0 < normDen l a r := by
    unfold normDen
    refine sum_pos' (fun i _ => pow_nonneg (binomP_nonneg (paramP_pos ha).le
      (paramP_lt_one ha).le i) l) ⟨0, mem_range.mpr (Nat.succ_pos r), ?_⟩
    unfold binomP
    have hq0 : 0 < paramQ a := paramQ_pos ha
    rw [one_sub_paramP ha]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    exact pow_pos (pow_pos hq0 r) l
  unfold x
  rw [hnum_sum, hden_sum]
  have hpow_ne : (1 + a) ^ (r * l) ≠ 0 := by positivity
  field_simp

private lemma asymNorm_pos {m l : ℕ} {a : ℝ} (hm : 0 < m) (hl : 0 < l) (ha : 0 < a) :
    0 < asymNorm m l a := by
  unfold asymNorm
  have ht0 := paramT_pos ha
  have ht1 := one_sub_paramT ha
  have hq0 := paramQ_pos ha
  have hq1 : (paramQ a) ^ l < 1 := pow_lt_one₀ hq0.le (paramQ_lt_one ha) hl.ne'
  have hp0 := paramP_pos ha
  have h1mt : 0 < 1 - paramT a := by rw [ht1]; positivity
  positivity

private lemma asymptotic_eq_normalized {m l : ℕ} {a : ℝ} (hm : 0 < m) (hl : 0 < l) (ha : 0 < a) :
    asymptotic m l a = ((1 + 2 * a) / (1 + a)) ^ (m * l) * asymNorm m l a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold asymptotic asymNorm
  have hp1 : 0 < 1 + a := by linarith
  have hp2 : 0 < 1 + 2 * a := by linarith
  have hq1 : (paramQ a) ^ (k + 1) < 1 := pow_lt_one₀ (paramQ_pos ha).le (paramQ_lt_one ha)
    (Nat.succ_ne_zero k)
  have hq_exp : 1 - (paramQ a) ^ (k + 1) = ((1 + a) ^ (k + 1) - 1) / (1 + a) ^ (k + 1) := by
    unfold paramQ; rw [div_pow, one_pow]; field_simp
  have ht_pos : 0 < paramT a := paramT_pos ha
  have ht1 : 1 - paramT a = (1 + a) / (1 + 2 * a) := one_sub_paramT ha
  have hp_pos : 0 < paramP a := paramP_pos ha
  have hq_pos : 0 < paramQ a := paramQ_pos ha
  have hrpow : ((1 + 2 * a) / (1 + a)) ^ (((m : ℝ) + 1 / 2) * ((k + 1 : ℕ) : ℝ)) =
      ((1 + 2 * a) / (1 + a)) ^ (m * (k + 1)) *
        ((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    have hadd : ((m : ℝ) + 1 / 2) * ((k + 1 : ℕ) : ℝ) =
        ((m * (k + 1) : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    rw [hadd, rpow_add (by positivity), rpow_natCast]
  rw [hrpow, show ((k + 1) - 1 : ℕ) = k by omega]
  have hrhs_pos : 0 < ((1 / √(2 * π * m * (paramT a * (1 - paramT a)))) ^ (k + 1) *
      (1 / (1 - (paramQ a) ^ (k + 1)))) /
      (1 / (√(k + 1) *
        (√(2 * π * (paramT a * m) * (paramP a * paramQ a))) ^ k)) := by
    have h1t : 0 < 1 - paramT a := by rw [ht1]; positivity
    positivity
  have hden_sub : 0 < (1 + a) ^ (k + 1) - 1 := by
    have hlt : (1 : ℝ) < (1 + a) ^ (k + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero k)
    linarith
  have hlhs_pos : 0 < √(k + 1) / √(2 * π * m) *
      ((1 + 2 * a) ^ (1 / 2 : ℝ) * (1 + a) * a ^ (((((k + 1 : ℕ) : ℝ)) - 2) / 2) /
        ((1 + a) ^ (k + 1) - 1)) *
      ((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    positivity
  have hmul :
      √(k + 1) / √(2 * π * m) *
          ((1 + 2 * a) ^ (1 / 2 : ℝ) * (1 + a) * a ^ (((((k + 1 : ℕ) : ℝ)) - 2) / 2) /
            ((1 + a) ^ (k + 1) - 1)) *
          ((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2) =
        ((1 / √(2 * π * m * (paramT a * (1 - paramT a)))) ^ (k + 1) *
            (1 / (1 - (paramQ a) ^ (k + 1)))) /
          (1 / (√(k + 1) *
            (√(2 * π * (paramT a * m) * (paramP a * paramQ a))) ^ k)) := by
    refine (sq_eq_sq₀ hlhs_pos.le hrhs_pos.le).mp ?_
    have hsq_rpow1 : ((1 + 2 * a) ^ (1 / 2 : ℝ)) ^ 2 = 1 + 2 * a := by
      rw [← rpow_two, ← rpow_mul hp2.le]
      norm_num
    have hsq_rpow2 : (a ^ (((((k + 1 : ℕ) : ℝ)) - 2) / 2)) ^ 2 * a ^ 2 = a ^ (k + 1) := by
      rw [← rpow_two, ← rpow_mul ha.le, show (((k + 1 : ℕ) : ℝ) - 2) / 2 * 2 =
          ((k + 1 : ℕ) : ℝ) - 2 by ring]
      rw [show a ^ 2 = a ^ (2 : ℝ) by norm_num, ← rpow_add ha]
      rw [show (((k + 1 : ℕ) : ℝ) - 2) + 2 = ((k + 1 : ℕ) : ℝ) by ring, rpow_natCast]
    have hsq_rpow3 : (((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2)) ^ 2 =
        ((1 + 2 * a) / (1 + a)) ^ (k + 1) := by
      rw [← rpow_two, ← rpow_mul (by positivity)]
      rw [show (((k + 1 : ℕ) : ℝ) / 2) * 2 = ((k + 1 : ℕ) : ℝ) by ring, rpow_natCast]
    have hsq1 : (√(k + 1)) ^ 2 = ((k + 1 : ℕ) : ℝ) := by
      rw [sq_sqrt (by positivity)]; push_cast; rfl
    have hsq2 : (√(2 * π * m)) ^ 2 = 2 * π * m :=
      sq_sqrt (by positivity)
    have hsq3 : (√(2 * π * m * (paramT a * (1 - paramT a)))) ^ 2 =
        2 * π * m * (paramT a * (1 - paramT a)) := by
      rw [sq_sqrt]; rw [ht1]; positivity
    have hsq4 : (√(2 * π * (paramT a * m) * (paramP a * paramQ a))) ^ 2 =
        2 * π * (paramT a * m) * (paramP a * paramQ a) :=
      sq_sqrt (by positivity)
    have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    apply mul_right_cancel₀ ha2_ne
    simp only [mul_pow, div_pow, one_div, inv_pow]
    rw [← pow_mul, ← pow_mul]
    rw [show (k + 1) * 2 = 2 * (k + 1) by ring, pow_mul, hsq3]
    rw [show k * 2 = 2 * k by ring, pow_mul, hsq4]
    simp only [one_div] at hsq_rpow1
    rw [hsq_rpow1, hsq_rpow3, hsq1, hsq2, div_pow]
    have hlhs' :
        (((k + 1 : ℕ) : ℝ) / (2 * π * m) *
          (((1 + 2 * a) * (1 + a) ^ 2 * (a ^ ((((k + 1 : ℕ) : ℝ) - 2) / 2)) ^ 2) /
            ((1 + a) ^ (k + 1) - 1) ^ 2) *
          ((1 + 2 * a) ^ (k + 1) / (1 + a) ^ (k + 1))) * a ^ 2 =
        ((k + 1 : ℕ) : ℝ) / (2 * π * m) *
          (((1 + 2 * a) * (1 + a) ^ 2 * ((a ^ ((((k + 1 : ℕ) : ℝ) - 2) / 2)) ^ 2 * a ^ 2)) /
            ((1 + a) ^ (k + 1) - 1) ^ 2) *
          ((1 + 2 * a) ^ (k + 1) / (1 + a) ^ (k + 1)) := by ring
    rw [hlhs', hsq_rpow2, hq_exp]
    unfold paramT paramP paramQ
    rw [show 1 - a / (1 + 2 * a) = (1 + a) / (1 + 2 * a) by field_simp; ring]
    have hpow_step : (2 * π * m * (a / (1 + 2 * a) * ((1 + a) / (1 + 2 * a)))) ^ (k + 1) =
        (2 * π * m) * (a / (1 + 2 * a) * ((1 + a) / (1 + 2 * a))) *
          (2 * π * m * (a / (1 + 2 * a) * ((1 + a) / (1 + 2 * a)))) ^ k := by
      rw [pow_succ']
    have hbase : 2 * π * (a / (1 + 2 * a) * m) * (a / (1 + a) * (1 / (1 + a))) =
        (2 * π * m * (a / (1 + 2 * a) * ((1 + a) / (1 + 2 * a)))) *
          ((a * (1 + 2 * a)) / (1 + a) ^ 3) := by
      field_simp
    rw [hpow_step, hbase, mul_pow]
    have hpi_ne : (2 * π * m) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ha.ne'
    have h1a_ne : (1 + a) ≠ 0 := hp1.ne'
    have h12a_ne : (1 + 2 * a) ≠ 0 := hp2.ne'
    have hsub_ne : (1 + a) ^ (k + 1) - 1 ≠ 0 := hden_sub.ne'
    have hpowk_ne : (2 * π * (m : ℝ) * (a / (1 + 2 * a) * ((1 + a) / (1 + 2 * a)))) ^ k ≠ 0 := by
      positivity
    simp only [div_pow, mul_pow, ← pow_mul]
    field_simp
    rw [pow_succ a k, pow_succ (1 + 2 * a) k, pow_succ (1 + a) k]
    field_simp
    rw [show (1 + a) ^ (3 * k) = ((1 + a) ^ k) ^ 3 by rw [← pow_mul, mul_comm 3 k]]
    ring
  calc
    √((k + 1 : ℕ) : ℝ) / √(2 * π * m) *
        ((1 + 2 * a) ^ (1 / 2 : ℝ) * (1 + a) * a ^ (((((k + 1 : ℕ) : ℝ)) - 2) / 2) /
          ((1 + a) ^ (k + 1) - 1)) *
        (((1 + 2 * a) / (1 + a)) ^ (m * (k + 1)) *
          ((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2))
      = ((1 + 2 * a) / (1 + a)) ^ (m * (k + 1)) *
          (√((k + 1 : ℕ) : ℝ) / √(2 * π * m) *
            ((1 + 2 * a) ^ (1 / 2 : ℝ) * (1 + a) * a ^ (((((k + 1 : ℕ) : ℝ)) - 2) / 2) /
              ((1 + a) ^ (k + 1) - 1)) *
            ((1 + 2 * a) / (1 + a)) ^ (((k + 1 : ℕ) : ℝ) / 2)) := by ring
    _ = ((1 + 2 * a) / (1 + a)) ^ (m * (k + 1)) * _ := by
        simpa [Nat.succ_eq_add_one] using
          congrArg (((1 + 2 * a) / (1 + a)) ^ (m * (k + 1)) * ·) hmul

private lemma normDen_ge_inv_pow {l : ℕ} {a : ℝ} (_hl : 0 < l) (ha : 0 < a) (r : ℕ) :
    ((r + 1 : ℝ) ^ l)⁻¹ ≤ normDen l a r := by
  have hp0 := (paramP_pos ha).le
  have hp1 := (paramP_lt_one ha).le
  have hsum : ∑ i ∈ range (r + 1), binomP r (paramP a) i = 1 :=
    binomP_sum_eq_one r (paramP a)
  have hex : ∃ i ∈ range (r + 1), ((r + 1 : ℝ))⁻¹ ≤ binomP r (paramP a) i := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ i ∈ range (r + 1), binomP r (paramP a) i <
        ∑ _i ∈ range (r + 1), ((r + 1 : ℝ))⁻¹ :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos r)⟩ hnone
    have hconst : ∑ _i ∈ range (r + 1), ((r + 1 : ℝ))⁻¹ = 1 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    linarith
  obtain ⟨i₀, hi₀, hge⟩ := hex
  have hpow : ((r + 1 : ℝ) ^ l)⁻¹ ≤ binomP r (paramP a) i₀ ^ l := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hge l
  exact hpow.trans (single_le_sum (f := fun i => binomP r (paramP a) i ^ l)
    (fun i _ => pow_nonneg (binomP_nonneg hp0 hp1 i) l) hi₀)

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  calc _ = |(∑ i ∈ range 2, (-u) ^ (i + 1) / (i + 1)) + log (1 - -u)| := by
        congr 1; simp [sum_range_succ]; ring
    _ ≤ |-u| ^ 3 / (1 - |-u|) := abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith) 2
    _ ≤ _ := by rw [abs_neg, div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg u) 3]

private lemma prod3_sub_one_le {a b c η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) (hc : |c - 1| ≤ η) :
    |a * b * c - 1| ≤ 7 * η := by
  have hid : a * b * c - 1 =
      (a - 1) * (b - 1) * (c - 1) + (a - 1) * (b - 1) + (a - 1) * (c - 1) +
        (b - 1) * (c - 1) + (a - 1) + (b - 1) + (c - 1) := by ring
  rw [hid]
  have h7 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ,
      |x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ x₇
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇,
      abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆,
      abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄,
      abs_add_le (x₁ + x₂) x₃,
      abs_add_le x₁ x₂]
  refine (h7 _ _ _ _ _ _ _).trans ?_
  simp only [abs_mul]
  have h2 : ∀ x y : ℝ, |x| ≤ η → |y| ≤ η → |x| * |y| ≤ η := fun x y hx hy =>
    (mul_le_mul hx hy (abs_nonneg y) hη).trans (by nlinarith)
  have h3 : |(a - 1)| * |(b - 1)| * |(c - 1)| ≤ η := by
    refine (mul_le_mul (h2 _ _ ha hb) hc (abs_nonneg _) hη).trans ?_
    nlinarith
  linarith [h2 _ _ ha hb, h2 _ _ ha hc, h2 _ _ hb hc]

private lemma stirling_F1_bound {n k : ℕ} {δ : ℝ} (hk_pos : 0 < k) (hnk_pos : 0 < n - k)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ √π / 4)
    (hSn : |stirlingSeq n - √π| < δ)
    (hSk : |stirlingSeq k - √π| < δ)
    (hSnk : |stirlingSeq (n - k) - √π| < δ) :
    |√π * stirlingSeq n /
        (stirlingSeq k * stirlingSeq (n - k)) - 1| ≤
      6 * δ / √π := by
  have hS_pos : ∀ m : ℕ, 0 < m → 0 < stirlingSeq m := fun m _ => by
    unfold stirlingSeq; positivity
  have hsp_pos : 0 < √π := sqrt_pos.mpr pi_pos
  have hSnk_lo : √π - δ ≤ stirlingSeq (n - k) := by
    linarith [(abs_lt.mp hSnk).1]
  have hSk_lo : √π - δ ≤ stirlingSeq k := by
    linarith [(abs_lt.mp hSk).1]
  have hSnk_hi : stirlingSeq (n - k) ≤ √π + δ := by
    linarith [(abs_lt.mp hSnk).2]
  have hprod_lo : (3 / 4 * √π) ^ 2 ≤
      stirlingSeq k * stirlingSeq (n - k) := by
    have hk1 : 3 / 4 * √π ≤ stirlingSeq k := by linarith
    have hnk1 : 3 / 4 * √π ≤ stirlingSeq (n - k) := by linarith
    rw [sq]
    exact mul_le_mul hk1 hnk1 (by positivity) (hS_pos k hk_pos).le
  have hnum_diff :
      |√π * stirlingSeq n -
          stirlingSeq k * stirlingSeq (n - k)| ≤
        3 * √π * δ + δ ^ 2 := by
    have hid : √π * stirlingSeq n -
          stirlingSeq k * stirlingSeq (n - k) =
        √π * (stirlingSeq n - √π) -
          (stirlingSeq k - √π) * stirlingSeq (n - k) -
          √π * (stirlingSeq (n - k) - √π) := by ring
    rw [hid]
    have h_tri : ∀ x y z : ℝ, |x - y - z| ≤ |x| + |y| + |z| := fun x y z => by
      linarith [abs_sub (x - y) z, abs_sub x y]
    refine (h_tri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsp_pos]
    have ha1 : √π * |stirlingSeq n - √π| ≤
        √π * δ := mul_le_mul_of_nonneg_left hSn.le hsp_pos.le
    have ha2 : |stirlingSeq k - √π| * |stirlingSeq (n - k)| ≤
        √π * δ + δ ^ 2 := by
      rw [abs_of_pos (hS_pos (n - k) hnk_pos)]
      have hmul := mul_le_mul hSk.le hSnk_hi (hS_pos _ hnk_pos).le hδ_pos.le
      have hdist : δ * (√π + δ) = √π * δ + δ ^ 2 := by ring
      linarith
    have ha3 : √π * |stirlingSeq (n - k) - √π| ≤
        √π * δ := mul_le_mul_of_nonneg_left hSnk.le hsp_pos.le
    linarith
  have hF1_eq : |√π * stirlingSeq n /
        (stirlingSeq k * stirlingSeq (n - k)) - 1| =
      |√π * stirlingSeq n -
          stirlingSeq k * stirlingSeq (n - k)| /
        (stirlingSeq k * stirlingSeq (n - k)) := by
    rw [div_sub_one (mul_ne_zero (hS_pos k hk_pos).ne' (hS_pos (n - k) hnk_pos).ne'),
      abs_div, abs_of_pos (mul_pos (hS_pos k hk_pos) (hS_pos (n - k) hnk_pos))]
  rw [hF1_eq]
  have hden_pos : 0 < (3 / 4 * √π) ^ 2 := by positivity
  calc |√π * stirlingSeq n -
          stirlingSeq k * stirlingSeq (n - k)| /
        (stirlingSeq k * stirlingSeq (n - k))
      ≤ (3 * √π * δ + δ ^ 2) / (3 / 4 * √π) ^ 2 :=
        div_le_div₀ (by positivity) hnum_diff hden_pos hprod_lo
    _ ≤ (13 / 4 * √π * δ) / (3 / 4 * √π) ^ 2 := by
        have hδsq : δ ^ 2 ≤ (√π / 4) * δ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hδ_le hδ_pos.le
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ ≤ 6 * δ / √π := by
        have hsqpi : (√π) ^ 2 = π := sq_sqrt pi_pos.le
        have hrat : (13 / 4 * √π * δ) / (3 / 4 * √π) ^ 2 =
            52 / 9 * δ / √π := by
          rw [mul_pow, hsqpi]
          field_simp
          rw [hsqpi]
          ring
        rw [hrat]
        exact div_le_div_of_nonneg_right (by linarith [hδ_pos]) hsp_pos.le

private lemma stirling_F2_bound {α M σ c δ : ℝ} {n k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc_pos : 0 < c) (hσ_pos : 0 < σ) (hM : 0 < M) (hδ_pos : 0 < δ)
    (hn_pos : (0 : ℝ) < n) (hsq_ge1 : 1 ≤ √n) (hk_pos : 0 < k) (hk_lt_n : k < n)
    (hk : |(k : ℝ) - α * n| ≤ M * σ * √n)
    (hk_bounds : c * n / 2 ≤ k ∧ c * n / 2 ≤ ((n - k : ℕ) : ℝ))
    (h5a : 16 * (M * σ) ^ 2 / (c ^ 2 * δ) ≤ √n)
    (h5b : 16 * M * σ / (c ^ 2 * δ) ≤ √n) :
    |√(α * (1 - α) * (n : ℝ) ^ 2 / ((k : ℝ) * ((n - k : ℕ) : ℝ))) - 1| ≤ δ / 2 := by
  let t : ℝ := (k : ℝ) - α * n
  let F2 : ℝ := √(α * (1 - α) * (n : ℝ) ^ 2 / ((k : ℝ) * ((n - k : ℕ) : ℝ)))
  have hkn : k ≤ n := hk_lt_n.le
  have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hk_lt_n
  have hsqn_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have hk_eq : (k : ℝ) = α * n + t := by dsimp only [t]; ring
  have hnk_eq : ((n - k : ℕ) : ℝ) = (1 - α) * n - t := by
    rw [Nat.cast_sub hkn]; dsimp only [t]; ring
  have hprod_eq : (k : ℝ) * ((n - k : ℕ) : ℝ) =
      α * (1 - α) * (n : ℝ) ^ 2 + (1 - 2 * α) * n * t - t ^ 2 := by
    rw [hk_eq, hnk_eq]; ring
  have ht_le : |t| ≤ M * σ * √n := hk
  have hdiff_den :
      |α * (1 - α) * (n : ℝ) ^ 2 - (k : ℝ) * ((n - k : ℕ) : ℝ)| ≤
        M * σ * (n : ℝ) * √n + (M * σ) ^ 2 * n := by
    rw [hprod_eq]
    have hsub : α * (1 - α) * (n : ℝ) ^ 2 -
          (α * (1 - α) * (n : ℝ) ^ 2 + (1 - 2 * α) * n * t - t ^ 2) =
        -(1 - 2 * α) * n * t + t ^ 2 := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn_pos, abs_pow]
    have h12α : |1 - 2 * α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hterm1 : |1 - 2 * α| * (n : ℝ) * |t| ≤ 1 * (n : ℝ) * (M * σ * √n) := by
      gcongr
    have hterm2 : |t| ^ 2 ≤ (M * σ * √n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg t) ht_le 2
    have hsq_eq : (M * σ * √n) ^ 2 = (M * σ) ^ 2 * n := by
      rw [mul_pow, sq_sqrt hn_pos.le]
    linarith
  have hprod_ge : c ^ 2 * (n : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
    calc c ^ 2 * (n : ℝ) ^ 2 / 4 = (c * n / 2) * (c * n / 2) := by ring
      _ ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) :=
          mul_le_mul hk_bounds.1 hk_bounds.2 (by positivity) (by positivity)
  have hsq_err : |F2 ^ 2 - 1| ≤ δ / 2 := by
    dsimp only [F2]
    have hk_rpos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hnk_rpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos
    have hknk_pos : 0 < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos hk_rpos hnk_rpos
    have hnum_nn : 0 ≤ α * (1 - α) * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)) (sq_nonneg _)
    rw [sq_sqrt (div_nonneg hnum_nn hknk_pos.le), div_sub_one hknk_pos.ne',
      abs_div, abs_of_pos hknk_pos]
    have hden_p : 0 < c ^ 2 * (n : ℝ) ^ 2 / 4 := by positivity
    have hA : 4 * M * σ / (c ^ 2 * √n) ≤ δ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5b' : 16 * M * σ ≤ √n * (c ^ 2 * δ) :=
        (div_le_iff₀ (by positivity)).mp h5b
      linarith
    have hB : 4 * (M * σ) ^ 2 / (c ^ 2 * n) ≤ δ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5a' : 16 * (M * σ) ^ 2 ≤ √n * (c ^ 2 * δ) :=
        (div_le_iff₀ (by positivity)).mp h5a
      have hsq_le_n : √n ≤ n := by
        calc √n = √n * 1 := (mul_one _).symm
          _ ≤ √n * √n := mul_le_mul_of_nonneg_left hsq_ge1 hsqn_pos.le
          _ = n := mul_self_sqrt hn_pos.le
      have h5a'' : 16 * (M * σ) ^ 2 ≤ n * (c ^ 2 * δ) :=
        h5a'.trans (mul_le_mul_of_nonneg_right hsq_le_n (by positivity))
      linarith
    calc |α * (1 - α) * (n : ℝ) ^ 2 - (k : ℝ) * ((n - k : ℕ) : ℝ)| /
          ((k : ℝ) * ((n - k : ℕ) : ℝ))
        ≤ (M * σ * (n : ℝ) * √n + (M * σ) ^ 2 * n) / (c ^ 2 * (n : ℝ) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hdiff_den hden_p hprod_ge
      _ = 4 * M * σ / (c ^ 2 * √n) + 4 * (M * σ) ^ 2 / (c ^ 2 * n) := by
          have hsq : √n ^ 2 = n := sq_sqrt hn_pos.le
          have h1 : (M * σ * (n : ℝ) * √n) / (c ^ 2 * (n : ℝ) ^ 2 / 4) =
              4 * M * σ / (c ^ 2 * √n) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc M * σ * (n : ℝ) * √n * (c ^ 2 * √n)
                = M * σ * c ^ 2 * (n : ℝ) * (√n ^ 2) := by ring
              _ = M * σ * c ^ 2 * (n : ℝ) * (n : ℝ) := by rw [hsq]
              _ = 4 * M * σ * (c ^ 2 * (n : ℝ) ^ 2 / 4) := by ring
          have h2 : ((M * σ) ^ 2 * (n : ℝ)) / (c ^ 2 * (n : ℝ) ^ 2 / 4) =
              4 * (M * σ) ^ 2 / (c ^ 2 * n) := by
            have hcne : c ≠ 0 := hc_pos.ne'
            have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
          rw [add_div, h1, h2]
      _ ≤ δ / 4 + δ / 4 := add_le_add hA hB
      _ = δ / 2 := by ring
  have hF2_nn : 0 ≤ F2 := sqrt_nonneg _
  calc |F2 - 1| ≤ |F2 - 1| * (F2 + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [hF2_nn])
    _ = |(F2 - 1) * (F2 + 1)| := by rw [abs_mul, abs_of_pos (show 0 < F2 + 1 by linarith [hF2_nn])]
    _ = |F2 ^ 2 - 1| := by rw [show (F2 - 1) * (F2 + 1) = F2 ^ 2 - 1 by ring]
    _ ≤ δ / 2 := hsq_err

private lemma stirling_F3_bound {α M σ c δ : ℝ} {n k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc_pos : 0 < c) (hc_le1 : c ≤ α) (hc_le2 : c ≤ 1 - α)
    (hσ_pos : 0 < σ) (hM : 0 < M) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hn_pos : (0 : ℝ) < n) (hk_lt_n : k < n) (hk : |(k : ℝ) - α * n| ≤ M * σ * √n)
    (h2 : 4 * M * σ / c ≤ √n)
    (h4 : (6 * (M * σ) ^ 3 / c ^ 3) / δ ≤ √n) :
    |((α * n / k) ^ k * ((1 - α) * n / ((n - k : ℕ) : ℝ)) ^ (n - k)) /
        exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α)))) - 1| ≤ 2 * δ := by
  let t : ℝ := (k : ℝ) - α * n
  let X : ℝ := (M * σ) ^ 3 / (c ^ 3 * √n)
  have hkn : k ≤ n := hk_lt_n.le
  have hsqn_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have key : ∀ β : ℝ, c ≤ β → |t / (β * n)| ≤ 1 / 2 ∧ |(n : ℝ) * (t / (β * n)) ^ 3| ≤ X := by
    intro β hβ
    have hβn : 0 < β * n := by have := hc_pos.trans_le hβ; positivity
    have hb : |t / (β * n)| ≤ M * σ / (c * √n) := by
      rw [abs_div, abs_of_pos hβn, div_le_div_iff₀ hβn (by positivity)]
      calc |t| * (c * √n) ≤ (M * σ * √n) * (c * √n) := by gcongr
        _ = M * σ * (c * n) := by linear_combination (M * σ * c) * mul_self_sqrt hn_pos.le
        _ ≤ M * σ * (β * n) := by gcongr
    have hMc : M * σ / (c * √n) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ hc_pos).mp h2]
    refine ⟨by linarith, ?_⟩
    rw [abs_mul, abs_pow, abs_of_pos hn_pos]
    calc (n : ℝ) * |t / (β * n)| ^ 3 ≤ n * (M * σ / (c * √n)) ^ 3 := by gcongr
      _ = X := by
        dsimp only [X]
        rw [div_pow, mul_pow c, show (√n) ^ 3 = n * √n by rw [pow_succ, sq_sqrt hn_pos.le]]
        field_simp
  obtain ⟨hu1_le, hu1_cube⟩ := key α hc_le1
  obtain ⟨hu2_le, hu2_cube⟩ := key (1 - α) hc_le2
  let u1 : ℝ := t / (α * n)
  let u2 : ℝ := -(t / ((1 - α) * n))
  replace hu2_le : |u2| ≤ 1 / 2 := by rwa [abs_neg]
  have hk_eq : (k : ℝ) = α * n + t := by dsimp only [t]; ring
  have hnk_eq : ((n - k : ℕ) : ℝ) = (1 - α) * n - t := by
    rw [Nat.cast_sub hkn]; dsimp only [t]; ring
  have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1u1 : 1 + u1 = (k : ℝ) / (α * n) := by
    dsimp only [u1]; rw [hk_eq]; field_simp
  have h1u2 : 1 + u2 = ((n - k : ℕ) : ℝ) / ((1 - α) * n) := by
    dsimp only [u2]; rw [hnk_eq]; field_simp; ring
  have hu1_pos : 0 < 1 + u1 := by linarith [(abs_le.mp hu1_le).1]
  have hu2_pos : 0 < 1 + u2 := by linarith [(abs_le.mp hu2_le).1]
  have hF3_exp : (α * n / k) ^ k * ((1 - α) * n / ((n - k : ℕ) : ℝ)) ^ (n - k) =
      exp (-((k : ℝ) * log (1 + u1) + ((n - k : ℕ) : ℝ) * log (1 + u2))) := by
    rw [exp_neg, exp_add, exp_nat_mul, exp_nat_mul, exp_log hu1_pos,
      exp_log hu2_pos, h1u1, h1u2, mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rw [hF3_exp, ← exp_sub]
  have hquad_eq :
      (k : ℝ) * (u1 - u1 ^ 2 / 2) + ((n - k : ℕ) : ℝ) * (u2 - u2 ^ 2 / 2) -
        t ^ 2 / (2 * n * (α * (1 - α))) =
      -((n : ℝ) * (t / (α * n)) ^ 3) * (α / 2) + (n * (t / ((1 - α) * n)) ^ 3) * ((1 - α) / 2) := by
    dsimp only [u1, u2]
    rw [hk_eq, hnk_eq]
    have ha_ne : α ≠ 0 := hα0.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring
  have e1 : |(k : ℝ) * (log (1 + u1) - (u1 - u1 ^ 2 / 2))| ≤ 2 * X := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (by exact_mod_cast hkn) (abs_log_one_add_sub_le hu1_le) (abs_nonneg _)
      hn_pos.le).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hn_pos] at hu1_cube
    linarith
  have e2 : |((n - k : ℕ) : ℝ) * (log (1 + u2) - (u2 - u2 ^ 2 / 2))| ≤ 2 * X := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (by exact_mod_cast Nat.sub_le n k) (abs_log_one_add_sub_le hu2_le)
      (abs_nonneg _) hn_pos.le).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hn_pos] at hu2_cube
    dsimp only [u2]
    rw [abs_neg]
    linarith
  have hsum6 : 6 * X ≤ δ := by
    have := (div_le_iff₀ hδ_pos).mp h4
    rw [show 6 * X = (6 * (M * σ) ^ 3 / c ^ 3) / √n by ring, div_le_iff₀ hsqn_pos]
    linarith
  have hexp_diff :
      |-((k : ℝ) * log (1 + u1) + ((n - k : ℕ) : ℝ) * log (1 + u2)) -
          (-t ^ 2 / (2 * n * (α * (1 - α))))| ≤ δ := by
    rw [show -((k : ℝ) * log (1 + u1) + ((n - k : ℕ) : ℝ) * log (1 + u2)) -
          (-t ^ 2 / (2 * n * (α * (1 - α)))) =
        -((k : ℝ) * (log (1 + u1) - (u1 - u1 ^ 2 / 2))) -
          ((n - k : ℕ) : ℝ) * (log (1 + u2) - (u2 - u2 ^ 2 / 2)) -
          ((k : ℝ) * (u1 - u1 ^ 2 / 2) + ((n - k : ℕ) : ℝ) * (u2 - u2 ^ 2 / 2) -
            t ^ 2 / (2 * n * (α * (1 - α)))) by ring, hquad_eq]
    have e3 : |-((n : ℝ) * (t / (α * n)) ^ 3) * (α / 2) +
        (n * (t / ((1 - α) * n)) ^ 3) * ((1 - α) / 2)| ≤ X := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < α / 2),
        abs_of_pos (by linarith : (0 : ℝ) < (1 - α) / 2)]
      linarith [mul_le_mul_of_nonneg_right hu1_cube (by linarith : 0 ≤ α / 2),
        mul_le_mul_of_nonneg_right hu2_cube (by linarith : 0 ≤ (1 - α) / 2),
        (abs_nonneg _).trans hu1_cube]
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith
  exact (abs_exp_sub_one_le (hexp_diff.trans (by linarith))).trans (by linarith)

private lemma binom_stirling_unif {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ,
      |(k : ℝ) - α * n| ≤ M * √(α * (1 - α)) * √n →
      0 < k ∧ k < n ∧
        |√(2 * π * n) * √(α * (1 - α)) * binomP n α k /
          exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α)))) - 1| ≤ ε := by
  let σ : ℝ := √(α * (1 - α))
  have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hα0 (sub_pos.mpr hα1))
  let c : ℝ := min α (1 - α)
  have hc_pos : 0 < c := lt_min hα0 (sub_pos.mpr hα1)
  have hc_le1 : c ≤ α := min_le_left _ _
  have hc_le2 : c ≤ 1 - α := min_le_right _ _
  let δ : ℝ := min (min (ε / 30) (1 / 4)) (√π / 4)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp tendsto_stirlingSeq_sqrt_pi δ hδ_pos
  have hsq_tendsto : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let Cpow : ℝ := 6 * (M * σ) ^ 3 / c ^ 3
  let B₁ : ℝ := max (2 * K₀ / c + 2) (4 * M * σ / c + 2)
  let B₂ : ℝ := max (4 * (M * σ) ^ 2 / c ^ 2 + 2) (Cpow / δ + 2)
  let B₃ : ℝ := max (16 * (M * σ) ^ 2 / (c ^ 2 * δ) + 2) (16 * M * σ / (c ^ 2 * δ) + 2)
  let B₀ : ℝ := max B₁ (max B₂ B₃)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsq_tendsto.eventually_ge_atTop B₀)
  refine ⟨max N₀ 4, fun n hn k hk => ?_⟩
  have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn : B₀ ≤ √n := hN₀ n hnN
  have h1 : 2 * K₀ / c ≤ √n :=
    le_trans (by linarith [le_max_left (2 * K₀ / c + 2) (4 * M * σ / c + 2)])
      ((le_max_left B₁ _).trans hsqn)
  have h2 : 4 * M * σ / c ≤ √n :=
    le_trans (by linarith [le_max_right (2 * K₀ / c + 2) (4 * M * σ / c + 2)])
      ((le_max_left B₁ _).trans hsqn)
  have h4 : Cpow / δ ≤ √n :=
    le_trans (by linarith [le_max_right (4 * (M * σ) ^ 2 / c ^ 2 + 2) (Cpow / δ + 2)])
      ((le_trans (le_max_left B₂ B₃) (le_max_right B₁ _)).trans hsqn)
  have h5a : 16 * (M * σ) ^ 2 / (c ^ 2 * δ) ≤ √n := by
    have hB3 := le_max_left (16 * (M * σ) ^ 2 / (c ^ 2 * δ) + 2) (16 * M * σ / (c ^ 2 * δ) + 2)
    have : 16 * (M * σ) ^ 2 / (c ^ 2 * δ) + 2 ≤ √n :=
      le_trans hB3 ((le_trans (le_max_right B₂ B₃) (le_max_right B₁ _)).trans hsqn)
    linarith
  have h5b : 16 * M * σ / (c ^ 2 * δ) ≤ √n := by
    have hB3 := le_max_right (16 * (M * σ) ^ 2 / (c ^ 2 * δ) + 2) (16 * M * σ / (c ^ 2 * δ) + 2)
    have : 16 * M * σ / (c ^ 2 * δ) + 2 ≤ √n :=
      le_trans hB3 ((le_trans (le_max_right B₂ B₃) (le_max_right B₁ _)).trans hsqn)
    linarith
  have hms : M * σ * √n ≤ c * n / 4 := by
    have h2' : 4 * M * σ ≤ c * √n := by linarith [(div_le_iff₀ hc_pos).mp h2]
    calc M * σ * √n = (4 * M * σ) * √n / 4 := by ring
      _ ≤ (c * √n) * √n / 4 := by gcongr
      _ = c * n / 4 := by rw [mul_assoc, mul_self_sqrt hn_pos.le]
  have hk_bounds : c * n / 2 ≤ k ∧ c * n / 2 ≤ ((n - k : ℕ) : ℝ) := by
    have hab := abs_le.mp hk
    have hkl : α * n - M * σ * √n ≤ k := by linarith
    have hku : (k : ℝ) ≤ α * n + M * σ * √n := by linarith
    have hc_le : 3 * c * n / 4 ≤ k := by
      have : c * n ≤ α * n := mul_le_mul_of_nonneg_right hc_le1 hn_pos.le
      linarith
    have hnc_le : 3 * c * n / 4 ≤ (n : ℝ) - k := by
      have : c * n ≤ (1 - α) * n := mul_le_mul_of_nonneg_right hc_le2 hn_pos.le
      linarith
    have hkn : k ≤ n := by
      by_contra hbad
      have : (n : ℝ) < k := by exact_mod_cast (by omega : n < k)
      linarith [show 0 < c * n / 4 by positivity]
    rw [Nat.cast_sub hkn]
    exact ⟨by linarith [show 0 < c * n / 4 by positivity],
      by linarith [show 0 < c * n / 4 by positivity]⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp only [Nat.cast_zero] at hk_bounds
    linarith [show 0 < c * n / 2 by positivity]
  have hnk_pos : 0 < n - k := by
    by_contra hnk0
    have : n - k = 0 := by omega
    rw [this, Nat.cast_zero] at hk_bounds
    linarith [show 0 < c * n / 2 by positivity]
  have hk_lt_n : k < n := by omega
  refine ⟨hk_pos, hk_lt_n, ?_⟩
  have hsq_ge1 : 1 ≤ √n := by
    calc (1 : ℝ) ≤ √4 := by norm_num
      _ ≤ √n := sqrt_le_sqrt (by exact_mod_cast hn4)
  have hK₀_le_cn : (K₀ : ℝ) ≤ c * n / 2 := by
    have h1' : 2 * K₀ ≤ c * √n := by linarith [(div_le_iff₀ hc_pos).mp h1]
    calc (K₀ : ℝ) ≤ (c * √n) / 2 := by linarith
      _ = (c * √n * 1) / 2 := by ring
      _ ≤ (c * √n * √n) / 2 := by gcongr
      _ = c * n / 2 := by rw [mul_assoc, mul_self_sqrt hn_pos.le]
  have hK₀_n : K₀ ≤ n := by
    have hcn : c * n ≤ 1 * n := mul_le_mul_of_nonneg_right (hc_le1.trans hα1.le) hn_pos.le
    have : (K₀ : ℝ) ≤ n := by linarith [hK₀_le_cn, hcn]
    exact_mod_cast this
  have hk_ge_K₀ : K₀ ≤ k := by exact_mod_cast (hK₀_le_cn.trans hk_bounds.1)
  have hnk_ge_K₀ : K₀ ≤ n - k := by exact_mod_cast (hK₀_le_cn.trans hk_bounds.2)
  have hSn : |stirlingSeq n - √π| < δ := by
    simpa [dist_eq] using hK₀ n hK₀_n
  have hSk : |stirlingSeq k - √π| < δ := by
    simpa [dist_eq] using hK₀ k hk_ge_K₀
  have hSnk : |stirlingSeq (n - k) - √π| < δ := by
    simpa [dist_eq] using hK₀ (n - k) hnk_ge_K₀
  have hS_pos : ∀ m : ℕ, 0 < m → 0 < stirlingSeq m := fun m _ => by
    unfold stirlingSeq; positivity
  have hfac : ∀ m : ℕ, 0 < m →
      (Nat.factorial m : ℝ) =
        stirlingSeq m * √(2 * m) * ((m : ℝ) ^ m / (exp 1) ^ m) := by
    intro m _
    unfold stirlingSeq
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [div_pow]; field_simp
  have hch_eq : (n.choose k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    have h' : (n.choose k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) =
        (Nat.factorial n : ℝ) := by
      have hnat : n.choose k * Nat.factorial k * Nat.factorial (n - k) = Nat.factorial n :=
        Nat.choose_mul_factorial_mul_factorial hk_lt_n.le
      rw [← mul_assoc]
      exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) h'
  let F1 : ℝ := √π * stirlingSeq n /
    (stirlingSeq k * stirlingSeq (n - k))
  let F2 : ℝ := √(α * (1 - α) * (n : ℝ) ^ 2 / ((k : ℝ) * ((n - k : ℕ) : ℝ)))
  let F3 : ℝ := (α * n / k) ^ k * ((1 - α) * n / ((n - k : ℕ) : ℝ)) ^ (n - k)
  have hdecomp : √(2 * π * n) * σ * binomP n α k = F1 * F2 * F3 := by
    unfold binomP
    rw [hch_eq, hfac n (by omega), hfac k hk_pos, hfac (n - k) hnk_pos]
    have hexp_n : (exp 1) ^ k * (exp 1) ^ (n - k) = (exp 1) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hk_lt_n.le]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hSk_ne : stirlingSeq k ≠ 0 := (hS_pos k hk_pos).ne'
    have hSnk_ne : stirlingSeq (n - k) ≠ 0 := (hS_pos (n - k) hnk_pos).ne'
    have hsqrt_eq :
        √(2 * π * n) * σ * √(2 * n) /
          (√(2 * k) * √(2 * ((n - k : ℕ) : ℝ))) = √π * F2 := by
      dsimp only [F2, σ]
      have h1' : √(2 * π * n) * √(2 * n) = √π * (2 * n) := by
        rw [show 2 * π * n = π * (2 * n) by ring, sqrt_mul pi_pos.le,
          mul_assoc, mul_self_sqrt (by positivity)]
      have h2' : √(2 * k) * √(2 * ((n - k : ℕ) : ℝ)) =
          2 * √((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
        rw [sqrt_mul (by norm_num) k, sqrt_mul (by norm_num) ((n - k : ℕ) : ℝ)]
        rw [show √2 * √k * (√2 * √((n - k : ℕ) : ℝ)) =
          (√2 * √2) * (√k * √((n - k : ℕ) : ℝ)) by ring]
        rw [mul_self_sqrt (by norm_num), ← sqrt_mul (by positivity)]
      rw [mul_assoc (√(2 * π * n)) σ (√(2 * n)), mul_comm σ (√(2 * n)),
        ← mul_assoc (√(2 * π * n)) (√(2 * n)) σ, h1', h2']
      have h3' : √(α * (1 - α)) * (2 * n) / (2 * √(k * ((n - k : ℕ) : ℝ))) =
          √(α * (1 - α) * (n : ℝ) ^ 2 / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
        have hαm : 0 ≤ α * (1 - α) := mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
        rw [sqrt_div (mul_nonneg hαm (sq_nonneg _)), sqrt_mul hαm, sqrt_sq hn_pos.le]
        ring
      calc √π * (2 * n) * √(α * (1 - α)) /
            (2 * √((k : ℝ) * ((n - k : ℕ) : ℝ)))
          = √π *
              (√(α * (1 - α)) * (2 * n) / (2 * √((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
            ring
        _ = √π * _ := by rw [h3']
    have hpow_eq :
        ((n : ℝ) ^ n / (exp 1) ^ n) /
          (((k : ℝ) ^ k / (exp 1) ^ k) * (((n - k : ℕ) : ℝ) ^ (n - k) / (exp 1) ^ (n - k))) *
          α ^ k * (1 - α) ^ (n - k) = F3 := by
      dsimp only [F3]
      have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_lt_n.le]
      rw [hsplit, div_pow, div_pow, mul_pow, mul_pow]
      have hexp_ne : (exp 1) ^ n ≠ 0 := by positivity
      have hexp_k_ne : (exp 1) ^ k ≠ 0 := by positivity
      have hexp_nk_ne : (exp 1) ^ (n - k) ≠ 0 := by positivity
      field_simp
      rw [hexp_n]
    calc √(2 * π * n) * σ *
          (stirlingSeq n * √(2 * n) * ((n : ℝ) ^ n / (exp 1) ^ n) /
            (stirlingSeq k * √(2 * k) * ((k : ℝ) ^ k / (exp 1) ^ k) *
              (stirlingSeq (n - k) * √(2 * ((n - k : ℕ) : ℝ)) *
                (((n - k : ℕ) : ℝ) ^ (n - k) / (exp 1) ^ (n - k)))) *
            α ^ k * (1 - α) ^ (n - k))
        = (stirlingSeq n / (stirlingSeq k * stirlingSeq (n - k))) *
            (√(2 * π * n) * σ * √(2 * n) /
              (√(2 * k) * √(2 * ((n - k : ℕ) : ℝ)))) *
            (((n : ℝ) ^ n / (exp 1) ^ n) /
              (((k : ℝ) ^ k / (exp 1) ^ k) *
                (((n - k : ℕ) : ℝ) ^ (n - k) / (exp 1) ^ (n - k))) *
              α ^ k * (1 - α) ^ (n - k)) := by ring
      _ = F1 * F2 * F3 := by
          rw [hsqrt_eq, hpow_eq]
          dsimp only [F1]
          ring
  have hF1_bound : |F1 - 1| ≤ 6 * δ / √π :=
    stirling_F1_bound hk_pos hnk_pos hδ_pos (min_le_right _ _) hSn hSk hSnk
  have hF2_bound : |F2 - 1| ≤ δ / 2 :=
    stirling_F2_bound hα0 hα1 hc_pos hσ_pos hM hδ_pos hn_pos hsq_ge1 hk_pos hk_lt_n hk
      hk_bounds h5a h5b
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hF3_bound : |F3 / exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α)))) - 1| ≤ 2 * δ :=
    stirling_F3_bound hα0 hα1 hc_pos hc_le1 hc_le2 hσ_pos hM hδ_pos hδ_half hn_pos hk_lt_n hk h2 h4
  have hcomb :
      √(2 * π * n) * σ * binomP n α k /
        exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α)))) =
      F1 * F2 * (F3 / exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α))))) := by
    rw [hdecomp]
    ring
  rw [hcomb]
  have hsp_ge : (3 / 2 : ℝ) ≤ √π := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact sqrt_le_sqrt (by linarith [pi_gt_three])
  have hη_F1 : |F1 - 1| ≤ 4 * δ := hF1_bound.trans (by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 4 * δ * (3 / 2 : ℝ) ≤ 4 * δ * √π :=
      mul_le_mul_of_nonneg_left hsp_ge (by positivity)
    linarith)
  have hη_F2 : |F2 - 1| ≤ 4 * δ := hF2_bound.trans (by linarith [hδ_pos])
  have hη_F3 : |F3 / exp (-((k : ℝ) - α * n) ^ 2 / (2 * n * (α * (1 - α)))) - 1| ≤ 4 * δ :=
    hF3_bound.trans (by linarith [hδ_pos])
  have h4δ1 : 4 * δ ≤ 1 := by
    have : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine (prod3_sub_one_le (by positivity) h4δ1 hη_F1 hη_F2 hη_F3).trans ?_
  have : δ ≤ ε / 30 := (min_le_left _ _).trans (min_le_left _ _)
  linarith

private lemma gaussian_riemann_sum_close {b M h x₀ : ℝ} (hb : 0 < b) (hM : 0 < M) (hh : 0 < h)
    (hMh : 2 * h ≤ M) (hx₀ : M / h + 1 ≤ x₀) :
    |h * ∑ i ∈ Icc ⌈x₀ - M / h⌉₊ ⌊x₀ + M / h⌋₊,
        exp (-b * (((i : ℝ) - x₀) * h) ^ 2) -
      ∫ x in (-M)..M, exp (-b * x ^ 2)| ≤ 6 * h := by
  let g : ℝ → ℝ := fun x => exp (-b * x ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v =>
    hg_cont.intervalIntegrable u v
  have hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩
  have hg_mono : MonotoneOn g (Set.Iic 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
    exact exp_le_exp.mpr (by nlinarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    exact exp_le_exp.mpr (by nlinarith)
  let a_lo : ℕ := ⌈x₀ - M / h⌉₊
  let a_hi : ℕ := ⌊x₀ + M / h⌋₊
  let m₀ : ℕ := ⌊x₀⌋₊
  let y : ℕ → ℝ := fun i => ((i : ℝ) - x₀) * h
  have hx₀_pos : 0 < x₀ := by have : 0 < M / h := div_pos hM hh; linarith
  have hx_sub_pos : 0 < x₀ - M / h := by linarith
  have hx_add_nn : 0 ≤ x₀ + M / h := by have : 0 < M / h := div_pos hM hh; linarith
  have ha_lo_ge : x₀ - M / h ≤ a_lo := Nat.le_ceil _
  have ha_lo_lt : (a_lo : ℝ) < x₀ - M / h + 1 := Nat.ceil_lt_add_one hx_sub_pos.le
  have hm₀_le : (m₀ : ℝ) ≤ x₀ := Nat.floor_le hx₀_pos.le
  have hm₀_lt : x₀ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one x₀
  have ha_hi_le : (a_hi : ℝ) ≤ x₀ + M / h := Nat.floor_le hx_add_nn
  have ha_hi_lt : x₀ + M / h < (a_hi : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2mh : 2 ≤ M / h := (le_div_iff₀ hh).mpr hMh
  have ha_lo_lt_m₀ : a_lo ≤ m₀ := by
    have : (a_lo : ℝ) < (m₀ : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hm₀_succ_le_hi : m₀ + 1 ≤ a_hi := by
    have : ((m₀ + 1 : ℕ) : ℝ) ≤ x₀ + M / h := by push_cast; linarith
    exact Nat.le_floor this
  have hy_lo_ge : -M ≤ y a_lo := by
    dsimp only [y]
    have hlo : -(M / h) ≤ (a_lo : ℝ) - x₀ := by linarith
    calc -M = -(M / h) * h := by field_simp
      _ ≤ ((a_lo : ℝ) - x₀) * h := mul_le_mul_of_nonneg_right hlo hh.le
  have hy_lo_lt : y a_lo < -M + h := by
    dsimp only [y]
    have hlo : (a_lo : ℝ) - x₀ < -(M / h) + 1 := by linarith
    calc ((a_lo : ℝ) - x₀) * h < (-(M / h) + 1) * h := mul_lt_mul_of_pos_right hlo hh
      _ = -M + h := by field_simp
  have hy_hi_le : y a_hi ≤ M := by
    dsimp only [y]
    have hhi : (a_hi : ℝ) - x₀ ≤ M / h := by linarith
    calc ((a_hi : ℝ) - x₀) * h ≤ (M / h) * h := mul_le_mul_of_nonneg_right hhi hh.le
      _ = M := by field_simp
  have hy_hi_gt : M - h < y a_hi := by
    dsimp only [y]
    have hhi : M / h - 1 < (a_hi : ℝ) - x₀ := by linarith
    calc M - h = (M / h - 1) * h := by field_simp
      _ < ((a_hi : ℝ) - x₀) * h := mul_lt_mul_of_pos_right hhi hh
  have hy_step : ∀ i : ℕ, y (i + 1) = y i + h := fun i => by
    dsimp only [y]; push_cast; ring
  have hy_m₀_le : y m₀ ≤ 0 := by
    dsimp only [y]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  have hy_m₀_gt : -h < y m₀ := by
    dsimp only [y]; nlinarith
  have hy_m₀1_pos : 0 < y (m₀ + 1) := by
    dsimp only [y]; push_cast; exact mul_pos (by linarith) hh
  have hy_m₀1_le : y (m₀ + 1) ≤ h := by
    dsimp only [y]; push_cast; nlinarith
  have hcell_lo : ∀ i ∈ Ico a_lo m₀,
      h * g (y i) ≤ ∫ x in y i..y (i + 1), g x ∧
        ∫ x in y i..y (i + 1), g x ≤ h * g (y (i + 1)) := by
    intro i hi
    have him : i + 1 ≤ m₀ := (mem_Ico.mp hi).2
    have hy1 : y (i + 1) ≤ 0 := by
      dsimp only [y]
      have : ((i + 1 : ℕ) : ℝ) ≤ m₀ := by exact_mod_cast him
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    have hy01 : y i ≤ y (i + 1) := by rw [hy_step]; linarith
    have hconst_lo : h * g (y i) = ∫ _ in y i..y (i + 1), g (y i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    have hconst_hi : h * g (y (i + 1)) = ∫ _ in y i..y (i + 1), g (y (i + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    constructor
    · rw [hconst_lo]
      refine intervalIntegral.integral_mono_on hy01 intervalIntegrable_const (hg_int _ _) fun x hx => ?_
      exact hg_mono (hy01.trans hy1) (hx.2.trans hy1) hx.1
    · rw [hconst_hi]
      refine intervalIntegral.integral_mono_on hy01 (hg_int _ _) intervalIntegrable_const fun x hx => ?_
      exact hg_mono (hx.2.trans hy1) hy1 hx.2
  have hcell_hi : ∀ i ∈ Ico (m₀ + 1) a_hi,
      h * g (y (i + 1)) ≤ ∫ x in y i..y (i + 1), g x ∧
        ∫ x in y i..y (i + 1), g x ≤ h * g (y i) := by
    intro i hi
    have hmi : m₀ + 1 ≤ i := (mem_Ico.mp hi).1
    have hy0 : 0 ≤ y i := by
      dsimp only [y]
      have : ((m₀ + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hmi
      push_cast at this
      exact mul_nonneg (by linarith) hh.le
    have hy01 : y i ≤ y (i + 1) := by rw [hy_step]; linarith
    have hconst_lo : h * g (y (i + 1)) = ∫ _ in y i..y (i + 1), g (y (i + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    have hconst_hi : h * g (y i) = ∫ _ in y i..y (i + 1), g (y i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    constructor
    · rw [hconst_lo]
      refine intervalIntegral.integral_mono_on hy01 intervalIntegrable_const (hg_int _ _) fun x hx => ?_
      exact hg_anti (hy0.trans hx.1) (hy0.trans hy01) hx.2
    · rw [hconst_hi]
      refine intervalIntegral.integral_mono_on hy01 (hg_int _ _) intervalIntegrable_const fun x hx => ?_
      exact hg_anti hy0 (hy0.trans hx.1) hx.1
  have hI_lo_ge : h * ∑ i ∈ Ico a_lo m₀, g (y i) ≤ ∫ x in y a_lo..y m₀, g x := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico ha_lo_lt_m₀]
    · exact sum_le_sum fun i hi => (hcell_lo i hi).1
    · intro k _; exact hg_int _ _
  have hI_lo_le : ∫ x in y a_lo..y m₀, g x ≤ h * ∑ i ∈ Ico a_lo m₀, g (y (i + 1)) := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico ha_lo_lt_m₀]
    · exact sum_le_sum fun i hi => (hcell_lo i hi).2
    · intro k _; exact hg_int _ _
  have hI_hi_ge : h * ∑ i ∈ Ico (m₀ + 1) a_hi, g (y (i + 1)) ≤
      ∫ x in y (m₀ + 1)..y a_hi, g x := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hm₀_succ_le_hi]
    · exact sum_le_sum fun i hi => (hcell_hi i hi).1
    · intro k _; exact hg_int _ _
  have hI_hi_le : ∫ x in y (m₀ + 1)..y a_hi, g x ≤
      h * ∑ i ∈ Ico (m₀ + 1) a_hi, g (y i) := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hm₀_succ_le_hi]
    · exact sum_le_sum fun i hi => (hcell_hi i hi).2
    · intro k _; exact hg_int _ _
  have hgap : ∀ u v : ℝ, u ≤ v → v - u ≤ h →
      0 ≤ ∫ x in u..v, g x ∧ ∫ x in u..v, g x ≤ h := by
    intro u v huv hvh
    constructor
    · exact intervalIntegral.integral_nonneg huv fun x _ => (hg_range x).1
    · calc ∫ x in u..v, g x ≤ ∫ _ in u..v, (1 : ℝ) :=
            intervalIntegral.integral_mono_on huv (hg_int u v) intervalIntegrable_const
              fun x _ => (hg_range x).2
        _ = v - u := by simp
        _ ≤ h := hvh
  have hgap1 := hgap (-M) (y a_lo) hy_lo_ge (by linarith)
  have hgap2 := hgap (y m₀) (y (m₀ + 1)) (by rw [hy_step]; linarith) (by rw [hy_step]; linarith)
  have hgap3 := hgap (y a_hi) M hy_hi_le (by linarith)
  have hsplit_int : ∫ x in (-M)..M, g x =
      (∫ x in (-M)..y a_lo, g x) + (∫ x in y a_lo..y m₀, g x) +
        (∫ x in y m₀..y (m₀ + 1), g x) + (∫ x in y (m₀ + 1)..y a_hi, g x) +
        (∫ x in y a_hi..M, g x) := by
    have s1 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y a_lo))
      (hg_int (y a_lo) (y m₀))).symm
    have s2 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y m₀))
      (hg_int (y m₀) (y (m₀ + 1)))).symm
    have s3 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y (m₀ + 1)))
      (hg_int (y (m₀ + 1)) (y a_hi))).symm
    have s4 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y a_hi))
      (hg_int (y a_hi) M)).symm
    linarith
  have hsum_split :
      ∑ i ∈ Icc a_lo a_hi, g (y i) =
        (∑ i ∈ Ico a_lo m₀, g (y i)) + g (y m₀) +
          (g (y (m₀ + 1)) + ∑ i ∈ Ico (m₀ + 1) a_hi, g (y (i + 1))) := by
    have hIcc1 : Icc a_lo a_hi = Icc a_lo m₀ ∪ Icc (m₀ + 1) a_hi := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc a_lo m₀) (Icc (m₀ + 1) a_hi) :=
      disjoint_left.mpr fun i h1 h2 => by
        simp only [mem_Icc] at h1 h2; omega
    have hpart1 : ∑ i ∈ Icc a_lo m₀, g (y i) =
        (∑ i ∈ Ico a_lo m₀, g (y i)) + g (y m₀) := by
      rw [← Ico_insert_right ha_lo_lt_m₀, sum_insert (by simp)]
      ring
    have hpart2 : ∑ i ∈ Icc (m₀ + 1) a_hi, g (y i) =
        g (y (m₀ + 1)) + ∑ i ∈ Ico (m₀ + 1) a_hi, g (y (i + 1)) := by
      have hbi : ∑ i ∈ Icc (m₀ + 1) a_hi, g (y i) =
          g (y (m₀ + 1)) + ∑ i ∈ Ioc (m₀ + 1) a_hi, g (y i) := by
        rw [← Ioc_insert_left hm₀_succ_le_hi, sum_insert (by simp)]
      have hshift : ∑ i ∈ Ico (m₀ + 1) a_hi, g (y (i + 1)) =
          ∑ i ∈ Ioc (m₀ + 1) a_hi, g (y i) := by
        refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi; simp only [mem_Ioc]; omega
        · intro i _ j _ h; omega
        · intro b hb; simp only [mem_Ioc] at hb
          exact ⟨b - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hbi, hshift]
    rw [hIcc1, sum_union hdisj, hpart1, hpart2]
  have hsum_split2 :
      ∑ i ∈ Icc a_lo a_hi, g (y i) =
        (g (y a_lo) + ∑ i ∈ Ico a_lo m₀, g (y (i + 1))) +
          ((∑ i ∈ Ico (m₀ + 1) a_hi, g (y i)) + g (y a_hi)) := by
    have hIcc1 : Icc a_lo a_hi = Icc a_lo m₀ ∪ Icc (m₀ + 1) a_hi := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc a_lo m₀) (Icc (m₀ + 1) a_hi) :=
      disjoint_left.mpr fun i h1 h2 => by
        simp only [mem_Icc] at h1 h2; omega
    have hpart1 : ∑ i ∈ Icc a_lo m₀, g (y i) =
        g (y a_lo) + ∑ i ∈ Ico a_lo m₀, g (y (i + 1)) := by
      have hbi : ∑ i ∈ Icc a_lo m₀, g (y i) =
          g (y a_lo) + ∑ i ∈ Ioc a_lo m₀, g (y i) := by
        rw [← Ioc_insert_left ha_lo_lt_m₀, sum_insert (by simp)]
      have hshift : ∑ i ∈ Ico a_lo m₀, g (y (i + 1)) =
          ∑ i ∈ Ioc a_lo m₀, g (y i) := by
        refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi; simp only [mem_Ioc]; omega
        · intro i _ j _ h; omega
        · intro b hb; simp only [mem_Ioc] at hb
          exact ⟨b - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hbi, hshift]
    have hpart2 : ∑ i ∈ Icc (m₀ + 1) a_hi, g (y i) =
        (∑ i ∈ Ico (m₀ + 1) a_hi, g (y i)) + g (y a_hi) := by
      rw [← Ico_insert_right hm₀_succ_le_hi, sum_insert (by simp)]
      ring
    rw [hIcc1, sum_union hdisj, hpart1, hpart2]
  change |h * ∑ i ∈ Icc a_lo a_hi, g (y i) - ∫ x in (-M)..M, g x| ≤ 6 * h
  rw [abs_le]
  constructor
  · have halo_nn : 0 ≤ h * g (y a_lo) := mul_nonneg hh.le (hg_range (y a_lo)).1
    have hahi_nn : 0 ≤ h * g (y a_hi) := mul_nonneg hh.le (hg_range (y a_hi)).1
    have hsplit2 : h * ∑ i ∈ Icc a_lo a_hi, g (y i) =
        h * g (y a_lo) + h * ∑ i ∈ Ico a_lo m₀, g (y (i + 1)) +
          h * ∑ i ∈ Ico (m₀ + 1) a_hi, g (y i) + h * g (y a_hi) := by
      rw [hsum_split2]; ring
    linarith [hgap1.2, hgap2.2, hgap3.2, hI_lo_le, hI_hi_le, hsplit_int, hsplit2, hh]
  · have hm₀_ub : h * g (y m₀) ≤ h :=
      mul_le_of_le_one_right hh.le (hg_range (y m₀)).2
    have hm₀1_ub : h * g (y (m₀ + 1)) ≤ h :=
      mul_le_of_le_one_right hh.le (hg_range (y (m₀ + 1))).2
    have hsplit1 : h * ∑ i ∈ Icc a_lo a_hi, g (y i) =
        h * ∑ i ∈ Ico a_lo m₀, g (y i) + h * g (y m₀) +
          h * g (y (m₀ + 1)) + h * ∑ i ∈ Ico (m₀ + 1) a_hi, g (y (i + 1)) := by
      rw [hsum_split]; ring
    linarith [hgap1.1, hgap2.1, hgap3.1, hI_lo_ge, hI_hi_ge, hsplit_int, hsplit1, hh]

private lemma normDen_eq_one_of_one {a : ℝ} (r : ℕ) : normDen 1 a r = 1 := by
  unfold normDen
  simp only [pow_one]
  exact binomP_sum_eq_one r (paramP a)

private lemma pow_ratio_close_of_close {l : ℕ} {s e δs ε₀ : ℝ}
    (hl : 0 < l) (hs_nn : 0 ≤ s) (he_pos : 0 < e) (hδs_pos : 0 < δs)
    (hδs_l4 : (l : ℝ) * δs ≤ 1 / 4) (hδs_eps : (l : ℝ) * δs ≤ ε₀ / 32) (hε₀_pos : 0 < ε₀)
    (hr_diff : |s / e - 1| ≤ δs) :
    |s ^ l / e ^ l - 1| ≤ ε₀ / 16 := by
  have hδs_half : δs ≤ 1 / 2 := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h1 : δs ≤ (l : ℝ) * δs := le_mul_of_one_le_left hδs_pos.le hl1
    linarith
  have hq_nn : 0 ≤ s / e := div_nonneg hs_nn he_pos.le
  have hsub_ub : (1 + δs) ^ l - 1 ≤ ε₀ / 16 := by
    have hlδ_nn : 0 ≤ (l : ℝ) * δs := mul_nonneg (Nat.cast_nonneg l) hδs_pos.le
    have hexp1 : 1 + δs ≤ exp δs := by linarith [add_one_le_exp δs]
    have hexp2 : (1 + δs) ^ l ≤ exp ((l : ℝ) * δs) := by
      calc (1 + δs) ^ l ≤ (exp δs) ^ l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l : ℝ) * δs) := by rw [← exp_nat_mul]
    have hexp3 : exp ((l : ℝ) * δs) - 1 ≤ 2 * ((l : ℝ) * δs) := by
      have h1 := abs_exp_sub_one_le (by rw [abs_of_nonneg hlδ_nn]; linarith [hδs_l4])
      rw [abs_of_nonneg hlδ_nn] at h1
      exact (abs_le.mp h1).2
    linarith
  have hsub_lb : 1 - (1 - δs) ^ l ≤ ε₀ / 16 := by
    have h1d : 0 ≤ 1 - δs := by linarith [hδs_half]
    have hber : ∀ m : ℕ, 1 - (m : ℝ) * δs ≤ (1 - δs) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        push_cast
        have hmul := mul_le_mul_of_nonneg_left ih h1d
        have hid : (1 - δs) * (1 - (k : ℝ) * δs) =
            1 - ((k : ℝ) + 1) * δs + (k : ℝ) * δs ^ 2 := by ring
        have hsq : 0 ≤ (k : ℝ) * δs ^ 2 := by positivity
        linarith
    linarith [hber l]
  have hq_lo : 1 - δs ≤ s / e := by linarith [(abs_le.mp hr_diff).1]
  have hq_hi : s / e ≤ 1 + δs := by linarith [(abs_le.mp hr_diff).2]
  have h1d : 0 ≤ 1 - δs := by linarith [hδs_half]
  have hpow_lo : (1 - δs) ^ l ≤ (s / e) ^ l := pow_le_pow_left₀ h1d hq_lo l
  have hpow_hi : (s / e) ^ l ≤ (1 + δs) ^ l := pow_le_pow_left₀ hq_nn hq_hi l
  rw [div_pow] at hpow_lo hpow_hi
  rw [abs_le]
  constructor <;> linarith

private lemma normDen_bulk_close {l r a_lo a_hi : ℕ} {α σ M h δs ε₀ : ℝ}
    (hl2 : 2 ≤ l) (hp0 : 0 < α) (hp1 : α < 1) (hσ_pos : 0 < σ) (hM_pos : 0 < M)
    (hh_pos : 0 < h) (hMh : 2 * h ≤ M) (hx₀_ge : M / h + 1 ≤ α * r)
    (hh_def : h = 1 / (σ * √r))
    (hσ_def : σ = √(α * (1 - α))) (hr_pos : (0 : ℝ) < r)
    (hδs_pos : 0 < δs) (hδs_l4 : (l : ℝ) * δs ≤ 1 / 4) (hδs_eps : (l : ℝ) * δs ≤ ε₀ / 32)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (ha_lo_def : a_lo = ⌈α * r - M / h⌉₊) (ha_hi_def : a_hi = ⌊α * r + M / h⌋₊)
    (h_err_h : 48 * √l / (√(2 * π) * σ * ε₀) ≤ √r)
    (hM_bulk : |(√l / √(2 * π)) *
        (∫ x in (-M)..M, exp (-((l : ℝ) / 2) * x ^ 2)) - 1| < ε₀ / 4)
    (hterm_ratio : ∀ i ∈ Icc a_lo a_hi,
        |(√(2 * π * r) * σ * binomP r α i) /
          exp (-((i : ℝ) - α * r) ^ 2 / (2 * r * (α * (1 - α)))) - 1| ≤ δs) :
    |(∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) *
        (√l * (√(2 * π * r) * σ) ^ (l - 1)) - 1| ≤ ε₀ / 2 := by
  have hl : 0 < l := Nat.lt_of_lt_of_le (by norm_num) hl2
  let b : ℝ := (l : ℝ) / 2
  have hb_pos : 0 < b := by positivity
  have hsqr_pos : 0 < √r := sqrt_pos.mpr hr_pos
  let W : ℝ := √(2 * π * r) * σ
  have hW_pos : 0 < W := by positivity
  have hW_eq_h : W = √(2 * π) / h := by
    dsimp only [W]
    rw [hh_def, show 2 * π * (r : ℝ) = (2 * π) * (r : ℝ) by ring,
      sqrt_mul (by positivity)]
    field_simp
  let S : ℕ → ℝ := fun i => W * binomP r α i
  let E : ℕ → ℝ := fun i => exp (-((i : ℝ) - α * r) ^ 2 / (2 * r * (α * (1 - α))))
  have hterm_pow : ∀ i ∈ Icc a_lo a_hi, |(S i) ^ l / (E i) ^ l - 1| ≤ ε₀ / 16 :=
    fun i hi => pow_ratio_close_of_close hl
      (mul_nonneg hW_pos.le (binomP_nonneg hp0.le hp1.le i)) (exp_pos _)
      hδs_pos hδs_l4 hδs_eps hε₀_pos (hterm_ratio i hi)
  have hE_eq : ∀ i : ℕ, (E i) ^ l = exp (-b * (((i : ℝ) - α * r) * h) ^ 2) := by
    intro i
    dsimp only [E, b]
    rw [hh_def, ← exp_nat_mul]
    congr 1
    have hσ2 : α * (1 - α) = σ ^ 2 := by
      rw [hσ_def]
      exact (sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le).symm
    rw [hσ2]
    have hne : σ ≠ 0 := hσ_pos.ne'
    have hrne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hsqne : √r ≠ 0 := hsqr_pos.ne'
    field_simp
    rw [sq_sqrt hr_pos.le]
    ring
  let C : ℝ := √l / √(2 * π)
  have hC_pos : 0 < C := by positivity
  let R_sum : ℝ := h * ∑ i ∈ Icc a_lo a_hi, exp (-b * (((i : ℝ) - α * r) * h) ^ 2)
  let I_val : ℝ := ∫ x in (-M)..M, exp (-b * x ^ 2)
  have hRiem := gaussian_riemann_sum_close hb_pos hM_pos hh_pos hMh hx₀_ge
  have hRiem' : |C * R_sum - C * I_val| ≤ ε₀ / 8 := by
    have hmul : C * R_sum - C * I_val = C * (R_sum - I_val) := by ring
    rw [hmul, abs_mul, abs_of_pos hC_pos]
    have h6Ch : C * (6 * h) ≤ ε₀ / 8 := by
      have hstep : C * (6 * h) =
          6 * √l / (√(2 * π) * σ * √r) := by
        dsimp only [C]; rw [hh_def]; ring
      rw [hstep]
      have h1' : 48 * √l ≤ √r * (√(2 * π) * σ * ε₀) :=
        (div_le_iff₀ (by positivity)).mp h_err_h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 6 * √l * 8 = 48 * √l := by ring
        _ ≤ √r * (√(2 * π) * σ * ε₀) := h1'
        _ = ε₀ * (√(2 * π) * σ * √r) := by ring
    calc C * |R_sum - I_val| ≤ C * (6 * h) := by
          gcongr
          simpa only [R_sum, I_val, ha_lo_def, ha_hi_def] using hRiem
      _ ≤ ε₀ / 8 := h6Ch
  have hCR_close : |C * R_sum - 1| ≤ 3 * ε₀ / 8 := by
    calc |C * R_sum - 1|
        = |(C * R_sum - C * I_val) + (C * I_val - 1)| := by ring_nf
      _ ≤ |C * R_sum - C * I_val| + |C * I_val - 1| := abs_add_le _ _
      _ ≤ ε₀ / 8 + ε₀ / 4 := add_le_add hRiem' (by simpa only [C, I_val, b] using hM_bulk.le)
      _ = 3 * ε₀ / 8 := by ring
  have hCR_le2 : C * R_sum ≤ 2 := by
    linarith [(abs_le.mp hCR_close).2, hε₀_le1]
  have hB_eq : (∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) =
      C * (h * ∑ i ∈ Icc a_lo a_hi, (S i) ^ l) := by
    have hW_ne : W ≠ 0 := hW_pos.ne'
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hpi_ne : √(2 * π) ≠ 0 := by positivity
    calc (∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1))
        = (∑ i ∈ Icc a_lo a_hi, (binomP r α i ^ l * W ^ l)) * (√l / W) := by
            have hWl : W ^ l = W ^ (l - 1) * W := by
              conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
            rw [sum_mul, sum_mul]
            refine sum_congr rfl fun i _ => ?_
            have hWcancel : W * (√l / W) = √l := mul_div_cancel₀ _ hW_ne
            rw [hWl]
            calc binomP r α i ^ l * (√l * W ^ (l - 1))
                = binomP r α i ^ l * (W ^ (l - 1) * (W * (√l / W))) := by
                    rw [hWcancel]; ring
              _ = binomP r α i ^ l * (W ^ (l - 1) * W) * (√l / W) := by ring
      _ = C * (h * ∑ i ∈ Icc a_lo a_hi, (S i) ^ l) := by
            have hS_pow : ∀ i : ℕ, binomP r α i ^ l * W ^ l = (S i) ^ l := fun i => by
              dsimp only [S]; ring
            simp_rw [hS_pow]
            dsimp only [C]
            rw [hW_eq_h]
            field_simp
  have hB_R : |(∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) -
      C * R_sum| ≤ ε₀ / 8 := by
    rw [hB_eq, ← mul_sub, abs_mul, abs_of_pos hC_pos]
    have hsum_diff : |h * ∑ i ∈ Icc a_lo a_hi, (S i) ^ l - R_sum| ≤ (ε₀ / 16) * R_sum := by
      have h1 : h * ∑ i ∈ Icc a_lo a_hi, (S i) ^ l - R_sum =
          h * ∑ i ∈ Icc a_lo a_hi, ((S i) ^ l - (E i) ^ l) := by
        dsimp only [R_sum]
        simp_rw [← hE_eq, sum_sub_distrib]
        ring
      rw [h1, abs_mul, abs_of_pos hh_pos]
      have h2 : |∑ i ∈ Icc a_lo a_hi, ((S i) ^ l - (E i) ^ l)| ≤
          ∑ i ∈ Icc a_lo a_hi, |(S i) ^ l - (E i) ^ l| :=
        abs_sum_le_sum_abs _ _
      have h3 : ∑ i ∈ Icc a_lo a_hi, |(S i) ^ l - (E i) ^ l| ≤
          (ε₀ / 16) * ∑ i ∈ Icc a_lo a_hi, (E i) ^ l := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hEi : 0 < (E i) ^ l := pow_pos (exp_pos _) l
        have hident : (S i) ^ l - (E i) ^ l = ((S i) ^ l / (E i) ^ l - 1) * (E i) ^ l := by
          field_simp [hEi.ne']
        rw [hident, abs_mul, abs_of_pos hEi]
        exact mul_le_mul_of_nonneg_right (hterm_pow i hi) hEi.le
      calc h * |∑ i ∈ Icc a_lo a_hi, ((S i) ^ l - (E i) ^ l)|
          ≤ h * ∑ i ∈ Icc a_lo a_hi, |(S i) ^ l - (E i) ^ l| :=
            mul_le_mul_of_nonneg_left h2 hh_pos.le
        _ ≤ h * ((ε₀ / 16) * ∑ i ∈ Icc a_lo a_hi, (E i) ^ l) :=
            mul_le_mul_of_nonneg_left h3 hh_pos.le
        _ = (ε₀ / 16) * R_sum := by
            dsimp only [R_sum]
            simp_rw [← hE_eq]
            ring
    calc C * |h * ∑ i ∈ Icc a_lo a_hi, (S i) ^ l - R_sum|
        ≤ C * ((ε₀ / 16) * R_sum) := mul_le_mul_of_nonneg_left hsum_diff hC_pos.le
      _ = (ε₀ / 16) * (C * R_sum) := by ring
      _ ≤ (ε₀ / 16) * 2 := mul_le_mul_of_nonneg_left hCR_le2 (by positivity)
      _ = ε₀ / 8 := by ring
  calc |(∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) - 1|
      = |((∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) -
          C * R_sum) + (C * R_sum - 1)| := by ring_nf
    _ ≤ |(∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) -
          C * R_sum| + |C * R_sum - 1| := abs_add_le _ _
    _ ≤ ε₀ / 8 + 3 * ε₀ / 8 := add_le_add hB_R hCR_close
    _ = ε₀ / 2 := by ring

private lemma normDen_tails_small {l r a_lo a_hi : ℕ} {α σ M h δs ε₀ : ℝ}
    (hl2 : 2 ≤ l) (hp0 : 0 < α) (hp1 : α < 1) (hσ_pos : 0 < σ) (hh_pos : 0 < h)
    (hMh : 2 * h ≤ M) (hM_ge3 : 3 ≤ M)
    (hx₀_ge : M / h + 1 ≤ α * r) (hMh_eq : M / h = M * σ * √r)
    (hσ_def : σ = √(α * (1 - α))) (h1_le_σr : 1 ≤ σ * √r)
    (hr_pos : (0 : ℝ) < r) (hδs_pos : 0 < δs) (hδs_l4 : (l : ℝ) * δs ≤ 1 / 4)
    (ha_lo_def : a_lo = ⌈α * r - M / h⌉₊) (ha_hi_def : a_hi = ⌊α * r + M / h⌋₊)
    (ha_lo_le_hi : a_lo ≤ a_hi) (ha_hi_lt_r : a_hi < r)
    (hM_tail : 2 * √l * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) < ε₀ / 8)
    (hterm_ratio : ∀ i ∈ Icc a_lo a_hi,
        |(√(2 * π * r) * σ * binomP r α i) /
          exp (-((i : ℝ) - α * r) ^ 2 / (2 * r * (α * (1 - α)))) - 1| ≤ δs) :
    (∑ i ∈ range a_lo, binomP r α i ^ l) *
        (√l * (√(2 * π * r) * σ) ^ (l - 1)) ≤ ε₀ / 8 ∧
      (∑ i ∈ Ioc a_hi r, binomP r α i ^ l) *
        (√l * (√(2 * π * r) * σ) ^ (l - 1)) ≤ ε₀ / 8 := by
  have hl_pos : (0 : ℝ) < l := by positivity
  have hsqrt_l_pos : 0 < √l := sqrt_pos.mpr hl_pos
  let W : ℝ := √(2 * π * r) * σ
  have hW_pos : 0 < W := by positivity
  let S : ℕ → ℝ := fun i => W * binomP r α i
  let E : ℕ → ℝ := fun i => exp (-((i : ℝ) - α * r) ^ 2 / (2 * r * (α * (1 - α))))
  have hM1_nn : 0 ≤ M - 1 := by linarith
  have hM2_div : 2 ≤ M / h := (le_div_iff₀ hh_pos).mpr hMh
  have hpow_ub_l : (1 + δs) ^ l ≤ 2 := by
    have hlδ_nn : 0 ≤ (l : ℝ) * δs := mul_nonneg (Nat.cast_nonneg l) hδs_pos.le
    have hexp1 : 1 + δs ≤ exp δs := by linarith [add_one_le_exp δs]
    have hexp2 : (1 + δs) ^ l ≤ exp ((l : ℝ) * δs) := by
      calc (1 + δs) ^ l ≤ (exp δs) ^ l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l : ℝ) * δs) := by rw [← exp_nat_mul]
    have hexp3 : |exp ((l : ℝ) * δs) - 1| ≤ 2 * ((l : ℝ) * δs) := by
      have habs := abs_exp_sub_one_le (by rw [abs_of_nonneg hlδ_nn]; linarith [hδs_l4])
      rwa [abs_of_nonneg hlδ_nn] at habs
    linarith [(abs_le.mp hexp3).2, hδs_l4]
  have ha_lo_dist : (M - 1) * σ * √r ≤ |((a_lo : ℝ) - α * r)| := by
    have ha_lo_le : (a_lo : ℝ) < α * r - M / h + 1 := by
      rw [ha_lo_def]
      exact Nat.ceil_lt_add_one (by linarith [hx₀_ge])
    have h1' : α * r - (a_lo : ℝ) ≥ M * σ * √r - 1 := by rw [← hMh_eq]; linarith
    have h2' : α * r - (a_lo : ℝ) ≤ |((a_lo : ℝ) - α * r)| := by
      calc α * r - (a_lo : ℝ) = -((a_lo : ℝ) - α * r) := by ring
        _ ≤ |((a_lo : ℝ) - α * r)| := neg_le_abs _
    have hsub : (M - 1) * σ * √r = M * σ * √r - σ * √r := by ring
    linarith [h1_le_σr]
  have ha_hi_dist : (M - 1) * σ * √r ≤ |((a_hi : ℝ) - α * r)| := by
    have ha_hi_gt : α * r + M / h - 1 < (a_hi : ℝ) := by
      rw [ha_hi_def]
      linarith [Nat.lt_floor_add_one (α * r + M / h)]
    have h1' : (a_hi : ℝ) - α * r ≥ M * σ * √r - 1 := by rw [← hMh_eq]; linarith
    have h2' : (a_hi : ℝ) - α * r ≤ |((a_hi : ℝ) - α * r)| := le_abs_self _
    have hsub : (M - 1) * σ * √r = M * σ * √r - σ * √r := by ring
    linarith [h1_le_σr]
  have ha_lo_r : a_lo ≤ r := le_trans ha_lo_le_hi ha_hi_lt_r.le
  have ha_lo_mode : (a_lo : ℝ) ≤ (r + 1 : ℝ) * α := by
    have hlo : (a_lo : ℝ) < α * r - M / h + 1 := by
      rw [ha_lo_def]
      exact Nat.ceil_lt_add_one (by linarith [hx₀_ge])
    have hrα : (r + 1 : ℝ) * α = α * r + α := by ring
    linarith [hlo, hM2_div, hp0, hrα]
  have ha_hi_mode : (r + 1 : ℝ) * α ≤ (a_hi : ℝ) + 1 := by
    have hhi : α * r + M / h < (a_hi : ℝ) + 1 := by
      rw [ha_hi_def]
      exact Nat.lt_floor_add_one _
    have hrα : (r + 1 : ℝ) * α = α * r + α := by ring
    linarith [hhi, hM2_div, hp1, hrα]
  have hE_tail_bound : ∀ k : ℕ, (M - 1) * σ * √r ≤ |(k : ℝ) - α * r| →
      E k ≤ exp (-(M - 1) ^ 2 / 2) := by
    intro k hk
    dsimp only [E]
    apply exp_le_exp.mpr
    have hden_pos : 0 < 2 * (r : ℝ) * (α * (1 - α)) := by
      have : 0 < 1 - α := sub_pos.mpr hp1
      positivity
    have hσ2 : α * (1 - α) = σ ^ 2 := by
      rw [hσ_def]
      exact (sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le).symm
    have hden_pos' : 0 < 2 * (r : ℝ) * σ ^ 2 := by positivity
    rw [hσ2, div_le_div_iff₀ hden_pos' (by norm_num)]
    have hsq : ((M - 1) * σ * √r) ^ 2 ≤ |(k : ℝ) - α * r| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk 2
    rw [sq_abs] at hsq
    have hval : ((M - 1) * σ * √r) ^ 2 = (M - 1) ^ 2 * σ ^ 2 * r := by
      rw [mul_pow, mul_pow, sq_sqrt hr_pos.le]
    have hmul2 : (M - 1) ^ 2 * (2 * (r : ℝ) * σ ^ 2) = 2 * ((M - 1) ^ 2 * σ ^ 2 * r) := by ring
    linarith [hval, hsq, hmul2]
  have hS_pow_bound : ∀ k ∈ Icc a_lo a_hi,
      (M - 1) * σ * √r ≤ |(k : ℝ) - α * r| →
      √l * (S k) ^ (l - 1) ≤ ε₀ / 8 := by
    intro k hk hdist
    have hSk_le : S k ≤ (1 + δs) * E k := by
      have hEi : 0 < E k := exp_pos _
      have hst := (abs_le.mp (hterm_ratio k hk)).2
      have h1 : S k / E k ≤ 1 + δs := by linarith
      exact (div_le_iff₀ hEi).mp h1
    have h1d_pow : (1 + δs) ^ (l - 1) ≤ 2 :=
      (pow_le_pow_right₀ (by linarith [hδs_pos]) (Nat.sub_le l 1)).trans hpow_ub_l
    have hEk_pow : (E k) ^ (l - 1) ≤ exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) := by
      calc (E k) ^ (l - 1)
          ≤ (exp (-(M - 1) ^ 2 / 2)) ^ (l - 1) :=
            pow_le_pow_left₀ (exp_pos _).le (hE_tail_bound k hdist) (l - 1)
        _ = exp (((l - 1 : ℕ) : ℝ) * (-(M - 1) ^ 2 / 2)) := by rw [← exp_nat_mul]
        _ = exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) := by ring_nf
    have hSk_pow : (S k) ^ (l - 1) ≤
        2 * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) := by
      calc (S k) ^ (l - 1)
          ≤ ((1 + δs) * E k) ^ (l - 1) :=
            pow_le_pow_left₀ (mul_nonneg hW_pos.le (binomP_nonneg hp0.le hp1.le k)) hSk_le _
        _ = (1 + δs) ^ (l - 1) * (E k) ^ (l - 1) := mul_pow _ _ _
        _ ≤ 2 * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) :=
            mul_le_mul h1d_pow hEk_pow (pow_nonneg (exp_pos _).le _) (by norm_num)
    calc √l * (S k) ^ (l - 1)
        ≤ √l * (2 * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hSk_pow hsqrt_l_pos.le
      _ = 2 * √l * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) := by ring
      _ ≤ ε₀ / 8 := hM_tail.le
  constructor
  · have hsum_le : ∑ i ∈ range a_lo, binomP r α i ^ l ≤ (binomP r α a_lo) ^ (l - 1) := by
      have h1 : ∑ i ∈ range a_lo, binomP r α i ^ l ≤
          ∑ i ∈ range a_lo, (binomP r α a_lo) ^ (l - 1) * binomP r α i := by
        refine sum_le_sum fun i hi => ?_
        have hia : i ≤ a_lo := (mem_range.mp hi).le
        have hbi : binomP r α i ≤ binomP r α a_lo :=
          binomP_mono_left hp0 hp1 hia ha_lo_r ha_lo_mode
        have hl1 : l = (l - 1) + 1 := by omega
        conv_lhs => rw [hl1, pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (binomP_nonneg hp0.le hp1.le i) hbi (l - 1))
          (binomP_nonneg hp0.le hp1.le i)
      have h2 : ∑ i ∈ range a_lo, binomP r α i ≤ 1 := by
        calc ∑ i ∈ range a_lo, binomP r α i
            ≤ ∑ i ∈ range (r + 1), binomP r α i :=
              sum_le_sum_of_subset_of_nonneg
                (range_mono (by omega))
                (fun _ _ _ => binomP_nonneg hp0.le hp1.le _)
          _ = 1 := binomP_sum_eq_one r α
      calc ∑ i ∈ range a_lo, binomP r α i ^ l
          ≤ ∑ i ∈ range a_lo, (binomP r α a_lo) ^ (l - 1) * binomP r α i := h1
        _ = (binomP r α a_lo) ^ (l - 1) * ∑ i ∈ range a_lo, binomP r α i := by
            rw [mul_sum]
        _ ≤ (binomP r α a_lo) ^ (l - 1) * 1 :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (binomP_nonneg hp0.le hp1.le a_lo) _)
        _ = (binomP r α a_lo) ^ (l - 1) := mul_one _
    calc (∑ i ∈ range a_lo, binomP r α i ^ l) * (√l * W ^ (l - 1))
        ≤ (binomP r α a_lo) ^ (l - 1) * (√l * W ^ (l - 1)) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = √l * (S a_lo) ^ (l - 1) := by dsimp only [S]; rw [mul_pow]; ring
      _ ≤ ε₀ / 8 :=
          hS_pow_bound a_lo (mem_Icc.mpr ⟨le_rfl, ha_lo_le_hi⟩) ha_lo_dist
  · have hsum_le : ∑ i ∈ Ioc a_hi r, binomP r α i ^ l ≤ (binomP r α a_hi) ^ (l - 1) := by
      have h1 : ∑ i ∈ Ioc a_hi r, binomP r α i ^ l ≤
          ∑ i ∈ Ioc a_hi r, (binomP r α a_hi) ^ (l - 1) * binomP r α i := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hai, hir⟩ := mem_Ioc.mp hi
        have hbi : binomP r α i ≤ binomP r α a_hi :=
          binomP_anti_right hp0 hp1 hai.le hir ha_hi_mode
        have hl1 : l = (l - 1) + 1 := by omega
        conv_lhs => rw [hl1, pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (binomP_nonneg hp0.le hp1.le i) hbi (l - 1))
          (binomP_nonneg hp0.le hp1.le i)
      have h2 : ∑ i ∈ Ioc a_hi r, binomP r α i ≤ 1 := by
        calc ∑ i ∈ Ioc a_hi r, binomP r α i
            ≤ ∑ i ∈ range (r + 1), binomP r α i :=
              sum_le_sum_of_subset_of_nonneg
                (fun i hi => mem_range.mpr (by
                  have := (mem_Ioc.mp hi).2; omega))
                (fun _ _ _ => binomP_nonneg hp0.le hp1.le _)
          _ = 1 := binomP_sum_eq_one r α
      calc ∑ i ∈ Ioc a_hi r, binomP r α i ^ l
          ≤ ∑ i ∈ Ioc a_hi r, (binomP r α a_hi) ^ (l - 1) * binomP r α i := h1
        _ = (binomP r α a_hi) ^ (l - 1) * ∑ i ∈ Ioc a_hi r, binomP r α i := by
            rw [mul_sum]
        _ ≤ (binomP r α a_hi) ^ (l - 1) * 1 :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (binomP_nonneg hp0.le hp1.le a_hi) _)
        _ = (binomP r α a_hi) ^ (l - 1) := mul_one _
    calc (∑ i ∈ Ioc a_hi r, binomP r α i ^ l) * (√l * W ^ (l - 1))
        ≤ (binomP r α a_hi) ^ (l - 1) * (√l * W ^ (l - 1)) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = √l * (S a_hi) ^ (l - 1) := by dsimp only [S]; rw [mul_pow]; ring
      _ ≤ ε₀ / 8 :=
          hS_pow_bound a_hi (mem_Icc.mpr ⟨ha_lo_le_hi, le_rfl⟩) ha_hi_dist

private lemma tendsto_normDen {l : ℕ} {a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    Tendsto (fun r : ℕ => normDen l a r *
        (√l * (√(2 * π * r * (paramP a * paramQ a))) ^ (l - 1)))
      atTop (𝓝 1) := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · simp only [Nat.cast_one, sqrt_one, Nat.sub_self, pow_zero, mul_one,
      normDen_eq_one_of_one]
    exact tendsto_const_nhds
  · have hp0 := paramP_pos ha
    have hp1 := paramP_lt_one ha
    have hq_eq : 1 - paramP a = paramQ a := one_sub_paramP ha
    let α := paramP a
    let σ := √(α * (1 - α))
    have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
    let b : ℝ := (l : ℝ) / 2
    have hb_pos : 0 < b := by positivity
    have hint : Integrable (fun x : ℝ => exp (-b * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb_pos
    have hI_lim : Tendsto (fun M : ℝ => ∫ x in (-M)..M, exp (-b * x ^ 2)) atTop
        (𝓝 (∫ x : ℝ, exp (-b * x ^ 2))) :=
      intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have hI_val : ∫ x : ℝ, exp (-b * x ^ 2) = √(π / b) :=
      integral_gaussian b
    have h_const_lim :
        Tendsto (fun M : ℝ =>
            (√l / √(2 * π)) * ∫ x in (-M)..M, exp (-b * x ^ 2))
          atTop (𝓝 1) := by
      have hprod1 : (√l / √(2 * π)) * √(π / b) = 1 := by
        have hb_eq : π / b = 2 * π / l := by dsimp only [b]; field_simp
        rw [hb_eq, sqrt_div (by positivity)]
        field_simp
      rw [← hprod1]
      exact tendsto_const_nhds.mul (hI_lim.trans (by rw [hI_val]))
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε₀ : ℝ := min ε 1
    have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
    have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
    have hε₀_leε : ε₀ ≤ ε := min_le_left _ _
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_const_lim (ε₀ / 4) (by positivity)
    have htail_lim :
        Tendsto (fun M : ℝ => 2 * √l * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2))
          atTop (𝓝 0) := by
      have hm1 : Tendsto (fun M : ℝ => M - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_id
      have hm_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) / 2 := by
        have : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
        linarith
      have hsq : Tendsto (fun M : ℝ => (((l - 1 : ℕ) : ℝ) / 2) * (M - 1) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop hm_pos ((tendsto_pow_atTop (by norm_num)).comp hm1)
      have hexp_lim :
          Tendsto (fun M : ℝ => exp (-((((l - 1 : ℕ) : ℝ) / 2) * (M - 1) ^ 2)))
            atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hsq
      have hmul := tendsto_const_nhds (x := 2 * √l).mul hexp_lim
      simp only [mul_zero] at hmul
      refine hmul.congr fun M => ?_
      ring_nf
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_lim (ε₀ / 8) (by positivity)
    let M : ℝ := max (max M₀ M₁) 3
    have hM_ge3 : 3 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by linarith
    have hM_bulk : |(√l / √(2 * π)) *
        (∫ x in (-M)..M, exp (-b * x ^ 2)) - 1| < ε₀ / 4 := by
      rw [← dist_eq]
      exact hM₀ M (le_trans (le_max_left _ _) (le_max_left _ _))
    have hM_tail : 2 * √l * exp (-((l - 1 : ℕ) : ℝ) * (M - 1) ^ 2 / 2) < ε₀ / 8 := by
      have h := hM₁ M (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      exact h
    let δs : ℝ := min (ε₀ / (32 * l)) (1 / (4 * l))
    have hδs_pos : 0 < δs := by positivity
    obtain ⟨N₁, hN₁⟩ := binom_stirling_unif hp0 hp1 (M := M + 1) (ε := δs) (by positivity) hδs_pos
    have hsq_tendsto : Tendsto (fun r : ℕ => √(r : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    let B_r : ℝ := max (max (2 / (M * σ)) ((M + 2) / min α (1 - α)))
      (max (48 * √l / (√(2 * π) * σ * ε₀)) (1 / σ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsq_tendsto.eventually_ge_atTop B_r)
    refine ⟨max N₁ (max N₂ 16), fun r hr => ?_⟩
    have hrN1 : N₁ ≤ r := (le_max_left _ _).trans hr
    have hrN2 : N₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hr16 : 16 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have hr_pos : (0 : ℝ) < r := by positivity
    have hsqr_pos : 0 < √r := sqrt_pos.mpr hr_pos
    have hBr : B_r ≤ √r := hN₂ r hrN2
    have h_step_h : 2 / (M * σ) ≤ √r :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hBr)
    have h_x0_ge : (M + 2) / min α (1 - α) ≤ √r :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hBr)
    have h_err_h : 48 * √l / (√(2 * π) * σ * ε₀) ≤ √r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hBr)
    have h_sig_r : 1 / σ ≤ √r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hBr)
    have h1_le_σr : 1 ≤ σ * √r := by
      have h1' : 1 ≤ √r * σ := (div_le_iff₀ hσ_pos).mp h_sig_r
      linarith
    let h : ℝ := 1 / (σ * √r)
    have hh_pos : 0 < h := by positivity
    have hMh_eq : M / h = M * σ * √r := by dsimp only [h]; field_simp
    have hMh : 2 * h ≤ M := by
      have h2' : 2 ≤ √r * (M * σ) := (div_le_iff₀ (mul_pos hM_pos hσ_pos)).mp h_step_h
      have h2'' : 2 / M ≤ σ * √r := (div_le_iff₀ hM_pos).mpr (by linarith)
      dsimp only [h]
      rw [mul_one_div]
      exact (div_le_iff₀ (mul_pos hσ_pos hsqr_pos)).mpr (by
        calc 2 = (2 / M) * M := by field_simp
          _ ≤ (σ * √r) * M := mul_le_mul_of_nonneg_right h2'' hM_pos.le
          _ = M * (σ * √r) := by ring)
    have hσ_le1 : σ ≤ 1 := by
      dsimp only [σ]
      calc √(α * (1 - α)) ≤ √1 :=
            sqrt_le_sqrt (mul_le_one₀ hp1.le (by linarith) (by linarith))
        _ = 1 := sqrt_one
    have h4_le_sqr : 4 ≤ √r := by
      calc (4 : ℝ) = √16 := by norm_num
        _ ≤ √r := sqrt_le_sqrt (by exact_mod_cast hr16)
    have hm1 : M + 2 ≤ √r * min α (1 - α) :=
      (div_le_iff₀ (lt_min hp0 (sub_pos.mpr hp1))).mp h_x0_ge
    have hx₀_ge : M / h + 1 ≤ α * r := by
      have hm2 : (M + 2) * √r ≤ α * r := by
        calc (M + 2) * √r ≤ (√r * min α (1 - α)) * √r :=
              mul_le_mul_of_nonneg_right hm1 hsqr_pos.le
          _ = min α (1 - α) * (√r * √r) := by ring
          _ = min α (1 - α) * r := by rw [mul_self_sqrt hr_pos.le]
          _ ≤ α * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le
      have hms : M * σ * √r ≤ M * √r := by
        calc M * σ * √r = M * √r * σ := by ring
          _ ≤ M * √r * 1 := mul_le_mul_of_nonneg_left hσ_le1 (by positivity)
          _ = M * √r := mul_one _
      have h1_le : M * σ * √r + 1 ≤ (M + 2) * √r := by
        linarith [hms, h4_le_sqr]
      rw [hMh_eq]
      linarith [h1_le, hm2]
    have h_hi_lt_r : α * r + M / h ≤ r - 1 := by
      have hm2 : (M + 2) * √r ≤ (1 - α) * r := by
        calc (M + 2) * √r ≤ (√r * min α (1 - α)) * √r :=
              mul_le_mul_of_nonneg_right hm1 hsqr_pos.le
          _ = min α (1 - α) * (√r * √r) := by ring
          _ = min α (1 - α) * r := by rw [mul_self_sqrt hr_pos.le]
          _ ≤ (1 - α) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
      have hms : M * σ * √r ≤ M * √r := by
        calc M * σ * √r = M * √r * σ := by ring
          _ ≤ M * √r * 1 := mul_le_mul_of_nonneg_left hσ_le1 (by positivity)
          _ = M * √r := mul_one _
      have h1_le : M * σ * √r + 1 ≤ (M + 2) * √r := by
        linarith [hms, h4_le_sqr]
      rw [hMh_eq]
      linarith [h1_le, hm2]
    let a_lo : ℕ := ⌈α * r - M / h⌉₊
    let a_hi : ℕ := ⌊α * r + M / h⌋₊
    have ha_hi_lt_r : a_hi < r := by
      have h1 : (a_hi : ℝ) ≤ α * r + M / h := Nat.floor_le (by positivity)
      have h2 : (a_hi : ℝ) < r := by linarith
      exact_mod_cast h2
    have hM2_div : 2 ≤ M / h := (le_div_iff₀ hh_pos).mpr hMh
    have ha_lo_le_hi : a_lo ≤ a_hi := by
      have hlo : (a_lo : ℝ) < α * r - M / h + 1 := Nat.ceil_lt_add_one (by linarith)
      have hhi : α * r + M / h < (a_hi : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (a_lo : ℝ) < (a_hi : ℝ) := by linarith
      exact_mod_cast this.le
    have hIcc_dist : ∀ i ∈ Icc a_lo a_hi, |(i : ℝ) - α * r| ≤ (M + 1) * σ * √r := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      have h1r : (a_lo : ℝ) ≤ i := by exact_mod_cast h1
      have h2r : (i : ℝ) ≤ a_hi := by exact_mod_cast h2
      have h1' : α * r - M / h ≤ i := (Nat.le_ceil _).trans h1r
      have h2' : (i : ℝ) ≤ α * r + M / h := h2r.trans (Nat.floor_le (by positivity))
      have hσr_le : M * σ * √r ≤ (M + 1) * σ * √r := by
        have hnn : 0 ≤ σ * √r := mul_nonneg hσ_pos.le hsqr_pos.le
        linarith
      rw [hMh_eq] at h1' h2'
      rw [abs_le]
      constructor <;> linarith
    have hScale_eq :
        √l * (√(2 * π * r * (paramP a * paramQ a))) ^ (l - 1) =
          √l * (√(2 * π * r) * σ) ^ (l - 1) := by
      have hs : √(2 * π * r * (paramP a * paramQ a)) =
          √(2 * π * r) * σ := by
        dsimp only [σ, α]
        rw [hq_eq, sqrt_mul (by positivity)]
      rw [hs]
    rw [hScale_eq]
    let W : ℝ := √(2 * π * r) * σ
    have hsplit_den : normDen l a r =
        (∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) +
          (∑ i ∈ range a_lo, binomP r α i ^ l) +
          (∑ i ∈ Ioc a_hi r, binomP r α i ^ l) := by
      have h1 : range (r + 1) =
          range a_lo ∪ (Icc a_lo a_hi ∪ Ioc a_hi r) := by
        ext i; simp only [mem_union, mem_range, mem_Icc, mem_Ioc]
        omega
      have hd1 : Disjoint (range a_lo) (Icc a_lo a_hi ∪ Ioc a_hi r) :=
        disjoint_left.mpr fun i h1 h2 => by
          simp only [mem_union, mem_range, mem_Icc, mem_Ioc] at h1 h2
          omega
      have hd2 : Disjoint (Icc a_lo a_hi) (Ioc a_hi r) :=
        disjoint_left.mpr fun i h1 h2 => by
          simp only [mem_Icc, mem_Ioc] at h1 h2
          omega
      unfold normDen
      dsimp only [α]
      rw [h1, sum_union hd1, sum_union hd2]
      ring
    have hterm_ratio : ∀ i ∈ Icc a_lo a_hi,
        |(W * binomP r α i) / exp (-((i : ℝ) - α * r) ^ 2 / (2 * r * (α * (1 - α)))) - 1| ≤
          δs := by
      intro i hi
      have hst := hN₁ r hrN1 i (hIcc_dist i hi)
      have hWeq : W = √(2 * π * r) * √(α * (1 - α)) := rfl
      simpa only [hWeq, σ] using hst.2.2
    have hδs_l4 : (l : ℝ) * δs ≤ 1 / 4 := by
      have h1 : δs ≤ 1 / (4 * l) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hδs_eps : (l : ℝ) * δs ≤ ε₀ / 32 := by
      have h1 : δs ≤ ε₀ / (32 * l) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hbulk_close := normDen_bulk_close hl2 hp0 hp1 hσ_pos hM_pos hh_pos hMh hx₀_ge rfl rfl
      hr_pos hδs_pos hδs_l4 hδs_eps hε₀_pos hε₀_le1 rfl rfl h_err_h hM_bulk hterm_ratio
    obtain ⟨hL_tail, hU_tail⟩ := normDen_tails_small hl2 hp0 hp1 hσ_pos hh_pos hMh hM_ge3 hx₀_ge hMh_eq
      rfl h1_le_σr hr_pos hδs_pos hδs_l4 rfl rfl ha_lo_le_hi ha_hi_lt_r hM_tail hterm_ratio
    have hL_nn : 0 ≤ (∑ i ∈ range a_lo, binomP r α i ^ l) * (√l * W ^ (l - 1)) :=
      mul_nonneg (sum_nonneg fun _ _ => pow_nonneg (binomP_nonneg hp0.le hp1.le _) l)
        (by positivity)
    have hU_nn : 0 ≤ (∑ i ∈ Ioc a_hi r, binomP r α i ^ l) * (√l * W ^ (l - 1)) :=
      mul_nonneg (sum_nonneg fun _ _ => pow_nonneg (binomP_nonneg hp0.le hp1.le _) l)
        (by positivity)
    rw [dist_eq, hsplit_den, add_mul, add_mul]
    have htot :
        |(∑ i ∈ Icc a_lo a_hi, binomP r α i ^ l) * (√l * W ^ (l - 1)) +
          (∑ i ∈ range a_lo, binomP r α i ^ l) * (√l * W ^ (l - 1)) +
          (∑ i ∈ Ioc a_hi r, binomP r α i ^ l) * (√l * W ^ (l - 1)) - 1| ≤
          3 * ε₀ / 4 := by
      rw [abs_le]
      have hb_le := abs_le.mp hbulk_close
      constructor <;> linarith
    exact lt_of_le_of_lt htot (by linarith [hε₀_pos, hε₀_leε])

private lemma binomP_lower_tail {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m i : ℕ, (i : ℝ) ≤ (α - δ) * m → binomP m α i ≤ ρ ^ m := by
  let φ : ℝ → ℝ := fun t => (1 - α + α * exp (-t)) * exp ((α - δ) * t)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hderiv1 : HasDerivAt (fun t : ℝ => 1 - α + α * exp (-t)) (-α) 0 := by
    have h1 := ((hasDerivAt_neg (0 : ℝ)).exp.const_mul α).const_add (1 - α)
    simpa using h1
  have hderiv2 : HasDerivAt (fun t : ℝ => exp ((α - δ) * t)) (α - δ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (α - δ)).exp
    simpa using h1
  have hderiv : HasDerivAt φ (-δ) 0 := by
    have hmul : HasDerivAt φ ((-α) * exp ((α - δ) * 0) +
        (1 - α + α * exp (-0)) * (α - δ)) 0 := hderiv1.mul hderiv2
    rw [mul_zero, exp_zero, neg_zero, exp_zero] at hmul
    convert hmul using 1
    ring
  have htend : Tendsto (fun t : ℝ => ‖t - 0‖⁻¹ * ‖φ t - φ 0 - (t - 0) • (-δ)‖) (𝓝 0) (𝓝 0) :=
    hasDerivAt_iff_tendsto.mp hderiv
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp htend (δ / 2) (by positivity)
  let t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := by positivity
  have ht_lt : dist t 0 < r := by
    rw [dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval := hr ht_lt
  rw [dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hval
  simp only [sub_zero, smul_eq_mul, norm_eq_abs, abs_of_pos ht_pos] at hval
  have hbound : |φ t - 1 + t * δ| < t * (δ / 2) := by
    have h2 : t * (t⁻¹ * |φ t - 1 + t * δ|) < t * (δ / 2) :=
      mul_lt_mul_of_pos_left (by
        simpa [hφ0, sub_neg_eq_add, mul_comm t (-δ), mul_neg, sub_eq_add_neg, add_assoc,
          mul_comm t δ] using hval) ht_pos
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h2
  have hφt_lt1 : φ t < 1 := by
    have := (abs_lt.mp hbound).2
    linarith [mul_pos ht_pos hδ]
  have hφt_pos : 0 < φ t := by
    dsimp only [φ]
    have : 0 < 1 - α := sub_pos.mpr hα1
    positivity
  refine ⟨φ t, hφt_pos, hφt_lt1, fun m i hi => ?_⟩
  by_cases him : i ≤ m
  · have hmgf : ∑ j ∈ range (m + 1), binomP m α j * exp (-t * j) =
        (1 - α + α * exp (-t)) ^ m := by
      have hadd := (add_pow (α * exp (-t)) (1 - α) m).symm
      calc ∑ j ∈ range (m + 1), binomP m α j * exp (-t * j)
          = ∑ j ∈ range (m + 1),
              (α * exp (-t)) ^ j * (1 - α) ^ (m - j) * (m.choose j : ℝ) := by
            refine sum_congr rfl fun j _ => ?_
            unfold binomP
            rw [mul_pow, ← exp_nat_mul]
            ring_nf
        _ = (α * exp (-t) + (1 - α)) ^ m := hadd
        _ = (1 - α + α * exp (-t)) ^ m := by ring
    have hsingle : binomP m α i * exp (-t * i) ≤ (1 - α + α * exp (-t)) ^ m := by
      rw [← hmgf]
      exact single_le_sum (f := fun j => binomP m α j * exp (-t * (j : ℝ)))
        (fun j _ => mul_nonneg (binomP_nonneg hα0.le hα1.le j) (exp_pos _).le)
        (mem_range.mpr (Nat.lt_succ_of_le him))
    have hexp_ge : exp (-t * ((α - δ) * m)) ≤ exp (-t * i) :=
      exp_le_exp.mpr (by nlinarith)
    have hbi_le : binomP m α i * exp (-t * ((α - δ) * m)) ≤
        (1 - α + α * exp (-t)) ^ m :=
      (mul_le_mul_of_nonneg_left hexp_ge (binomP_nonneg hα0.le hα1.le i)).trans hsingle
    have hexp_pos : 0 < exp (-t * ((α - δ) * m)) := exp_pos _
    calc binomP m α i
        ≤ (1 - α + α * exp (-t)) ^ m / exp (-t * ((α - δ) * m)) :=
          (le_div_iff₀ hexp_pos).mpr hbi_le
      _ = (1 - α + α * exp (-t)) ^ m * exp ((α - δ) * t * m) := by
          rw [div_eq_mul_inv, ← exp_neg]; ring_nf
      _ = (φ t) ^ m := by
          dsimp only [φ]
          rw [mul_pow, ← exp_nat_mul]
          ring_nf
  · unfold binomP
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact pow_nonneg hφt_pos.le m

private lemma x_div_asymptotic_eq {m l r : ℕ} {a : ℝ} (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a)
    (hrm : r ≤ m) (hr_pos : 0 < r) :
    x m l a r / asymptotic m l a =
      (normNum m l a r * (√(2 * π * m * (paramT a * (1 - paramT a)))) ^ l *
        (1 - (paramQ a) ^ l)) *
        (1 / (normDen l a r * (√l * (√(2 * π * r * (paramP a * paramQ a))) ^ (l - 1)))) *
        (√(r / (paramT a * m))) ^ (l - 1) := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0 : ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σm : ℝ := √(2 * π * m * (θ * (1 - θ)))
  let σr0 : ℝ := √(2 * π * (θ * m) * (p * q))
  let S : ℝ := √(2 * π * r * (p * q))
  have h1mθ : 0 < 1 - θ := sub_pos.mpr ht1
  have hσr0_pos : 0 < σr0 := by positivity
  have hS_pos : 0 < S := by positivity
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hsig_eq : S / σr0 = √(r / (θ * m)) := by
    dsimp only [S, σr0]
    rw [← sqrt_div (by positivity)]
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hx_eq : x m l a r / asymptotic m l a =
      normNum m l a r * (1 / normDen l a r) * (1 / asymNorm m l a) := by
    rw [x_eq_normalized ha hl hrm, asymptotic_eq_normalized hm_pos hl ha]
    have hpow_ne : ((1 + 2 * a) / (1 + a)) ^ (m * l) ≠ 0 := by positivity
    field_simp
  have h1asym : 1 / asymNorm m l a = (1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1)) := by
    have h1mql_pos : 0 < 1 - q ^ l := sub_pos.mpr (pow_lt_one₀ hq0.le (paramQ_lt_one ha) hl.ne')
    have hσm_pos : 0 < σm := by positivity
    have hhl_ne : (√l * σr0 ^ (l - 1)) ≠ 0 := by positivity
    dsimp only [asymNorm]
    change 1 / (((1 / σm) ^ l * (1 / (1 - q ^ l))) / (1 / (√l * σr0 ^ (l - 1)))) =
      (1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1))
    rw [div_pow, one_pow, div_div_eq_mul_div, div_eq_div_iff (by positivity) hhl_ne]
    rw [one_mul, one_div_mul_cancel hhl_ne]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ = ((1 - q ^ l) * (1 / (1 - q ^ l))) * (σm ^ l * (1 / σm ^ l)) := by
          rw [mul_one_div_cancel h1mql_pos.ne', mul_one_div_cancel (pow_ne_zero l hσm_pos.ne')]
      _ = (1 - q ^ l) * σm ^ l * (1 / σm ^ l * (1 / (1 - q ^ l))) := by ring
  rw [hx_eq, h1asym, ← hsig_eq, div_pow]
  calc normNum m l a r * (1 / normDen l a r) *
        ((1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1)))
      = (normNum m l a r * σm ^ l * (1 - q ^ l)) / (normDen l a r * √l * σr0 ^ (l - 1)) := by
          ring
    _ = ((normNum m l a r * σm ^ l * (1 - q ^ l)) * S ^ (l - 1)) /
          ((normDen l a r * √l * σr0 ^ (l - 1)) * S ^ (l - 1)) := by
          rw [mul_div_mul_right _ _ (by positivity)]
    _ = (normNum m l a r * σm ^ l * (1 - q ^ l)) *
          (1 / (normDen l a r * (√l * S ^ (l - 1)))) * (S ^ (l - 1) / σr0 ^ (l - 1)) := by
          ring

private lemma main_lower_bound {m l r₀ K N₁ N_den : ℕ} {a ε₀ u : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hr₀_pos : 0 < r₀) (hr₀_le_m : r₀ ≤ m)
    (hK_le_r₀ : K ≤ r₀) (hNden_le_r₀ : N_den ≤ r₀) (hmN1 : N₁ ≤ m)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hu_pos : 0 < u) (hu_half : u ≤ 1 / 4)
    (h1mu_pow : 1 - ε₀ / 32 ≤ (1 - u) ^ l) (h1mu2_pow : 1 - ε₀ / 64 ≤ (1 - 2 * u) ^ l)
    (hK_sum : (1 - ε₀ / 32) / (1 - (paramQ a) ^ l) ≤
      ∑ j ∈ range (K + 1), (paramQ a) ^ (j * l))
    (hK_σm : (K + 1 : ℝ) / √(paramT a * (1 - paramT a)) ≤ √m)
    (hK_u : (K + 1 : ℝ) ^ 2 / (2 * u * (√(paramT a * (1 - paramT a))) ^ 2) ≤ m)
    (h1_θu : 1 / (paramT a * u) ≤ m) (hr₀_def : r₀ = ⌊paramT a * m⌋₊)
    (hN₁ : ∀ n : ℕ, N₁ ≤ n → ∀ k : ℕ,
      |(k : ℝ) - paramT a * n| ≤ 1 * √(paramT a * (1 - paramT a)) * √n →
      0 < k ∧ k < n ∧
        |√(2 * π * n) * √(paramT a * (1 - paramT a)) * binomP n (paramT a) k /
          exp (-((k : ℝ) - paramT a * n) ^ 2 / (2 * n * (paramT a * (1 - paramT a)))) - 1| ≤ u)
    (hN_den : ∀ r : ℕ, N_den ≤ r →
      dist (normDen l a r * (√l * (√(2 * π * r * (paramP a * paramQ a))) ^ (l - 1))) 1 <
        ε₀ / 32) :
    1 - ε₀ / 2 ≤ x m l a r₀ / asymptotic m l a := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0 : ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σθ : ℝ := √(θ * (1 - θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q ^ l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have h1mql_pos : 0 < 1 - q ^ l := sub_pos.mpr hql_lt1
  let σm : ℝ := √(2 * π * m * (θ * (1 - θ)))
  have hσm_pos : 0 < σm := by
    have : 0 < 1 - θ := sub_pos.mpr ht1
    positivity
  rw [x_div_asymptotic_eq hm_pos hl ha hr₀_le_m hr₀_pos]
  have hA_lb : 1 - ε₀ / 16 ≤ normNum m l a r₀ * σm ^ l * (1 - q ^ l) := by
    have hterm_lb : ∀ j ∈ range (K + 1),
        (1 - ε₀ / 32) * q ^ (j * l) ≤ (σm * binomP m θ (r₀ - j)) ^ l * q ^ (j * l) := by
      intro j hj
      have hjk : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjr : j ≤ r₀ := hjk.trans hK_le_r₀
      have hdist : |((r₀ - j : ℕ) : ℝ) - θ * m| ≤ 1 * σθ * √m := by
        rw [Nat.cast_sub hjr]
        have h1 : (r₀ : ℝ) ≤ θ * m := by rw [hr₀_def]; exact Nat.floor_le (by positivity)
        have h2 : θ * m < (r₀ : ℝ) + 1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
        have h3 : (j : ℝ) ≤ K := by exact_mod_cast hjk
        have h4 : (K + 1 : ℝ) ≤ σθ * √m := by
          have := (div_le_iff₀ hσθ_pos).mp hK_σm
          linarith
        rw [abs_le]
        constructor <;> linarith
      have hst := hN₁ m hmN1 (r₀ - j) hdist
      have hst_lb : 1 - u ≤ σm * binomP m θ (r₀ - j) /
          exp (-(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) := by
        have := (abs_le.mp hst.2.2).1
        have hσmeq : σm = √(2 * π * m) * √(paramT a * (1 - paramT a)) := by
          dsimp only [σm, θ]
          rw [sqrt_mul (by positivity)]
        rw [hσmeq]
        linarith
      have hexp_pos : 0 < exp (-(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) :=
        exp_pos _
      have hst_mul : (1 - u) *
          exp (-(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) ≤
          σm * binomP m θ (r₀ - j) := (le_div_iff₀ hexp_pos).mp hst_lb
      have hexp_lb : 1 - u ≤
          exp (-(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) := by
        have harg_le : (((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ))) ≤ u := by
          have h1 : (r₀ : ℝ) ≤ θ * m := by rw [hr₀_def]; exact Nat.floor_le (by positivity)
          have h2 : θ * m < (r₀ : ℝ) + 1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
          have h3 : (j : ℝ) ≤ K := by exact_mod_cast hjk
          have habs : |((r₀ - j : ℕ) : ℝ) - θ * m| ≤ K + 1 := by
            rw [Nat.cast_sub hjr, abs_le]
            constructor <;> linarith
          have hsq : (((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 ≤ (K + 1 : ℝ) ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hσ2 : θ * (1 - θ) = σθ ^ 2 :=
            (sq_sqrt (mul_pos ht0 (sub_pos.mpr ht1)).le).symm
          have hku' : (K + 1 : ℝ) ^ 2 ≤ m * (2 * u * σθ ^ 2) := (div_le_iff₀ (by positivity)).mp hK_u
          rw [hσ2, div_le_iff₀ (by positivity)]
          linarith [hsq, hku']
        have hneg := add_one_le_exp
          (-((((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))))
        rw [show -(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ))) =
            -((((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) by ring]
        linarith
      have hprod_lb : 1 - 2 * u ≤ σm * binomP m θ (r₀ - j) := by
        have h1u : 0 ≤ 1 - u := by linarith [hu_half]
        have hmul : (1 - u) * (1 - u) ≤
            (1 - u) * exp (-(((r₀ - j : ℕ) : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) :=
          mul_le_mul_of_nonneg_left hexp_lb h1u
        have hsq1 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
          have : (1 - u) * (1 - u) = 1 - 2 * u + u ^ 2 := by ring
          linarith [sq_nonneg u]
        exact hsq1.trans (hmul.trans hst_mul)
      have hpow_lb : 1 - ε₀ / 32 ≤ (σm * binomP m θ (r₀ - j)) ^ l :=
        (by linarith [hε₀_pos] : 1 - ε₀ / 32 ≤ 1 - ε₀ / 64).trans
          (h1mu2_pow.trans (pow_le_pow_left₀ (by linarith [hu_half]) hprod_lb l))
      exact mul_le_mul_of_nonneg_right hpow_lb (pow_nonneg hq0.le _)
    have hsub_sum : ∑ j ∈ range (K + 1), (binomP m θ (r₀ - j) ^ l * q ^ (j * l)) ≤
        normNum m l a r₀ := by
      unfold normNum
      change ∑ j ∈ range (K + 1), binomP m θ (r₀ - j) ^ l * q ^ (j * l) ≤
        ∑ i ∈ range (r₀ + 1), binomP m θ i ^ l * q ^ ((r₀ - i) * l)
      have h_eq : ∑ j ∈ range (K + 1), binomP m θ (r₀ - j) ^ l * q ^ (j * l) =
          ∑ i ∈ image (fun j => r₀ - j) (range (K + 1)),
            binomP m θ i ^ l * q ^ ((r₀ - i) * l) := by
        rw [sum_image]
        · refine sum_congr rfl fun j hj => ?_
          have hjk : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hjr : j ≤ r₀ := hjk.trans hK_le_r₀
          rw [Nat.sub_sub_self hjr]
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx' : x ≤ r₀ := (Nat.lt_succ_iff.mp (mem_range.mp hx)).trans hK_le_r₀
          have hy' : y ≤ r₀ := (Nat.lt_succ_iff.mp (mem_range.mp hy)).trans hK_le_r₀
          omega
      rw [h_eq]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ?_)
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        have hj' : j < K + 1 := mem_range.mp hj
        exact mem_range.mpr (by omega)
      · exact mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le i) l) (pow_nonneg hq0.le _)
    have hsum_scaled :
        (1 - ε₀ / 32) * ∑ j ∈ range (K + 1), q ^ (j * l) ≤ normNum m l a r₀ * σm ^ l := by
      calc (1 - ε₀ / 32) * ∑ j ∈ range (K + 1), q ^ (j * l)
          = ∑ j ∈ range (K + 1), (1 - ε₀ / 32) * q ^ (j * l) := mul_sum _ _ _
        _ ≤ ∑ j ∈ range (K + 1), (σm * binomP m θ (r₀ - j)) ^ l * q ^ (j * l) :=
            sum_le_sum hterm_lb
        _ = (∑ j ∈ range (K + 1), binomP m θ (r₀ - j) ^ l * q ^ (j * l)) * σm ^ l := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_pow]; ring
        _ ≤ normNum m l a r₀ * σm ^ l := mul_le_mul_of_nonneg_right hsub_sum (by positivity)
    calc 1 - ε₀ / 16
        ≤ (1 - ε₀ / 32) * (1 - ε₀ / 32) := by
          have hsq : (1 - ε₀ / 32) * (1 - ε₀ / 32) = 1 - ε₀ / 16 + (ε₀ / 32) ^ 2 := by ring
          linarith [sq_nonneg (ε₀ / 32)]
      _ = (1 - ε₀ / 32) * (((1 - ε₀ / 32) / (1 - q ^ l)) * (1 - q ^ l)) := by
          field_simp [h1mql_pos.ne']
      _ ≤ ((1 - ε₀ / 32) * ∑ j ∈ range (K + 1), q ^ (j * l)) * (1 - q ^ l) := by
          have hK_sum' : (1 - ε₀ / 32) / (1 - q ^ l) ≤ ∑ j ∈ range (K + 1), q ^ (j * l) := hK_sum
          have h1mε32 : 0 ≤ 1 - ε₀ / 32 := by linarith [hε₀_le1]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_sum' h1mε32) h1mql_pos.le
      _ ≤ (normNum m l a r₀ * σm ^ l) * (1 - q ^ l) :=
          mul_le_mul_of_nonneg_right hsum_scaled h1mql_pos.le
      _ = normNum m l a r₀ * σm ^ l * (1 - q ^ l) := by ring
  have hB_lb : 1 - ε₀ / 32 ≤
      1 / (normDen l a r₀ * (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1))) := by
    have hnd := hN_den r₀ hNden_le_r₀
    rw [dist_eq] at hnd
    have hnd_ub : normDen l a r₀ * (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1)) ≤
        1 + ε₀ / 32 := by linarith [(abs_lt.mp hnd).2]
    have h1 : 1 - ε₀ / 32 ≤ 1 / (1 + ε₀ / 32) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : (1 - ε₀ / 32) * (1 + ε₀ / 32) = 1 - (ε₀ / 32) ^ 2 := by ring
      linarith [sq_nonneg (ε₀ / 32)]
    have hnd_pos : 0 < normDen l a r₀ *
        (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1)) := by
      have : 0 < normDen l a r₀ := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r₀)
      positivity
    exact h1.trans (one_div_le_one_div_of_le hnd_pos hnd_ub)
  have hC_lb : 1 - ε₀ / 32 ≤ (√(r₀ / (θ * m))) ^ (l - 1) := by
    have hr0_ub : (r₀ : ℝ) / (θ * m) ≤ 1 := by
      rw [div_le_one (mul_pos ht0 hm_rpos), hr₀_def]
      exact Nat.floor_le (by positivity)
    have hr0_lb : 1 - u ≤ (r₀ : ℝ) / (θ * m) := by
      have h2 : θ * m < (r₀ : ℝ) + 1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
      have h3 : 1 / (θ * m) ≤ u := by
        have := (div_le_iff₀ (mul_pos ht0 hu_pos)).mp h1_θu
        rw [div_le_iff₀ (mul_pos ht0 hm_rpos)]
        linarith
      have h4 : (r₀ : ℝ) / (θ * m) ≥ 1 - 1 / (θ * m) := by
        have hθm_pos : 0 < θ * m := mul_pos ht0 hm_rpos
        have heq : (1 : ℝ) - 1 / (θ * m) = (θ * m - 1) / (θ * m) := by
          nth_rewrite 1 [← div_self hθm_pos.ne']
          rw [div_sub_div_same]
        rw [ge_iff_le, heq]
        exact div_le_div_of_nonneg_right (by linarith) hθm_pos.le
      linarith
    have hsq_ge : 1 - u ≤ √((r₀ : ℝ) / (θ * m)) := by
      have hnn : 0 ≤ (r₀ : ℝ) / (θ * m) := by positivity
      calc 1 - u ≤ (r₀ : ℝ) / (θ * m) := hr0_lb
        _ = √(((r₀ : ℝ) / (θ * m)) ^ 2) := (sqrt_sq hnn).symm
        _ ≤ √((r₀ : ℝ) / (θ * m)) := by
            apply sqrt_le_sqrt
            rw [sq]
            exact (mul_le_mul_of_nonneg_left hr0_ub hnn).trans_eq (mul_one _)
    have h1u_le1 : 1 - u ≤ 1 := by linarith [hu_pos]
    exact h1mu_pow.trans ((pow_le_pow_of_le_one (by linarith [hu_half]) h1u_le1 (Nat.sub_le l 1)).trans
      (pow_le_pow_left₀ (by linarith [hu_half]) hsq_ge (l - 1)))
  have hA_nn : 0 ≤ normNum m l a r₀ * σm ^ l * (1 - q ^ l) := by
    unfold normNum
    have : 0 ≤ ∑ i ∈ range (r₀ + 1), binomP m (paramT a) i ^ l * (paramQ a) ^ ((r₀ - i) * l) :=
      sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le _) l)
        (pow_nonneg hq0.le _)
    positivity
  have h16_lb : 1 - ε₀ / 16 ≤ 1 - ε₀ / 32 := by linarith
  have hAB : (1 - ε₀ / 16) ^ 2 ≤ (normNum m l a r₀ * σm ^ l * (1 - q ^ l)) *
      (1 / (normDen l a r₀ * (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1)))) :=
    by rw [sq]; exact mul_le_mul hA_lb (h16_lb.trans hB_lb) (by linarith [hε₀_le1]) hA_nn
  have hABC : (1 - ε₀ / 16) ^ 3 ≤ (normNum m l a r₀ * σm ^ l * (1 - q ^ l)) *
      (1 / (normDen l a r₀ * (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1)))) *
      (√(r₀ / (θ * m))) ^ (l - 1) := by
    have hB_nn : 0 ≤ 1 / (normDen l a r₀ * (√l * (√(2 * π * r₀ * (p * q))) ^ (l - 1))) := by
      have : 0 < normDen l a r₀ := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r₀)
      positivity
    rw [show (1 - ε₀ / 16) ^ 3 = (1 - ε₀ / 16) ^ 2 * (1 - ε₀ / 16) by ring]
    exact mul_le_mul hAB (h16_lb.trans hC_lb) (by linarith [hε₀_le1]) (mul_nonneg hA_nn hB_nn)
  have hcube : 1 - ε₀ / 2 ≤ (1 - ε₀ / 16) ^ 3 := by
    have hid : (1 - ε₀ / 16) ^ 3 - (1 - ε₀ / 2) =
        (ε₀ / 16) * (5 + 3 * (ε₀ / 16) - (ε₀ / 16) ^ 2) := by ring
    have hsq : (ε₀ / 16) ^ 2 ≤ 1 := by
      rw [sq]
      exact mul_le_one₀ (by linarith [hε₀_le1]) (by positivity) (by linarith [hε₀_le1])
    have hpos : 0 ≤ 5 + 3 * (ε₀ / 16) - (ε₀ / 16) ^ 2 := by linarith [hsq, hε₀_pos]
    have hmul := mul_nonneg (by positivity : 0 ≤ ε₀ / 16) hpos
    linarith
  exact hcube.trans hABC

private lemma main_upper_mid {m l r K N₁ N_den : ℕ} {a ε₀ u δ : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hrm : r ≤ m) (hmN1 : N₁ ≤ m)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hu_pos : 0 < u) (hδ_pos : 0 < δ)
    (hδ_lt_θ : δ ≤ paramT a / 2) (hδ_θu : δ ≤ paramT a * u) (h1u_pow : (1 + u) ^ l ≤ 1 + ε₀ / 32)
    (hK_σm : (K + 1 : ℝ) / √(paramT a * (1 - paramT a)) ≤ √m)
    (hNden_m : (N_den : ℝ) / (paramT a - δ) ≤ m)
    (hmid : (paramT a - δ) * m ≤ r ∧ (r : ℝ) ≤ (paramT a + δ) * m)
    (hN₁ : ∀ n : ℕ, N₁ ≤ n → ∀ k : ℕ,
      |(k : ℝ) - paramT a * n| ≤ 1 * √(paramT a * (1 - paramT a)) * √n →
      0 < k ∧ k < n ∧
        |√(2 * π * n) * √(paramT a * (1 - paramT a)) * binomP n (paramT a) k /
          exp (-((k : ℝ) - paramT a * n) ^ 2 / (2 * n * (paramT a * (1 - paramT a)))) - 1| ≤ u)
    (hN_den : ∀ r : ℕ, N_den ≤ r →
      dist (normDen l a r * (√l * (√(2 * π * r * (paramP a * paramQ a))) ^ (l - 1))) 1 <
        ε₀ / 32) :
    x m l a r / asymptotic m l a ≤ 1 + ε₀ / 2 := by
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0 : ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σθ : ℝ := √(θ * (1 - θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q ^ l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have hql_pos : 0 < q ^ l := pow_pos hq0 l
  have h1mql_pos : 0 < 1 - q ^ l := sub_pos.mpr hql_lt1
  let σm : ℝ := √(2 * π * m * (θ * (1 - θ)))
  have hσm_pos : 0 < σm := by
    have : 0 < 1 - θ := sub_pos.mpr ht1
    positivity
  have hr_pos : 0 < r := by
    have : 0 < (θ - δ) * m := mul_pos (by linarith [hδ_lt_θ]) hm_rpos
    have : (0 : ℝ) < r := lt_of_lt_of_le this hmid.1
    exact_mod_cast this
  have hNden_le_r : N_den ≤ r := by
    have h1 : (N_den : ℝ) ≤ (θ - δ) * m := by
      linarith [(div_le_iff₀ (by linarith [hδ_lt_θ])).mp hNden_m]
    exact_mod_cast h1.trans hmid.1
  rw [x_div_asymptotic_eq hm_pos hl ha hrm hr_pos]
  have hA_ub : normNum m l a r * σm ^ l * (1 - q ^ l) ≤ 1 + ε₀ / 32 := by
    let k_m : ℕ := ⌊(m + 1 : ℝ) * θ⌋₊
    have hk_mode : ∀ i : ℕ, binomP m θ i ≤ binomP m θ k_m := fun i => binomP_le_mode ht0 ht1 i
    have hkm_dist : |(k_m : ℝ) - θ * m| ≤ 1 * σθ * √m := by
      have h1 : (k_m : ℝ) ≤ (m + 1 : ℝ) * θ := Nat.floor_le (by positivity)
      have h2 : (m + 1 : ℝ) * θ < (k_m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : (K + 1 : ℝ) ≤ σθ * √m := by
        linarith [(div_le_iff₀ hσθ_pos).mp hK_σm]
      have h1K : (1 : ℝ) ≤ K + 1 := by exact_mod_cast Nat.succ_pos K
      have hm1 : (m + 1 : ℝ) * θ = θ * m + θ := by ring
      rw [abs_le]
      constructor <;> linarith [h1, h2, h4, h1K, ht0, ht1, hm1]
    have hst := hN₁ m hmN1 k_m hkm_dist
    have hst_ub : σm * binomP m θ k_m ≤ 1 + u := by
      have h1 : σm * binomP m θ k_m /
          exp (-((k_m : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) ≤ 1 + u := by
        have := (abs_le.mp hst.2.2).2
        have hσmeq : σm = √(2 * π * m) * √(paramT a * (1 - paramT a)) := by
          dsimp only [σm, θ]
          rw [sqrt_mul (by positivity)]
        rw [hσmeq]
        linarith
      have hexp_pos : 0 < exp (-((k_m : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) :=
        exp_pos _
      have hexp_le1 : exp (-((k_m : ℝ) - θ * m) ^ 2 / (2 * m * (θ * (1 - θ)))) ≤ 1 := by
        apply exp_le_one_iff.mpr
        have : 0 < 2 * (m : ℝ) * (θ * (1 - θ)) := mul_pos (by positivity) (mul_pos ht0 (sub_pos.mpr ht1))
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) this.le
      have hmul := (div_le_iff₀ hexp_pos).mp h1
      exact hmul.trans ((mul_le_mul_of_nonneg_left hexp_le1 (by positivity : 0 ≤ 1 + u)).trans_eq
        (mul_one _))
    have hpow_ub : (σm * binomP m θ k_m) ^ l ≤ 1 + ε₀ / 32 :=
      (pow_le_pow_left₀ (mul_nonneg hσm_pos.le (binomP_nonneg ht0.le ht1.le k_m)) hst_ub l).trans
        h1u_pow
    have hq_sum_ub : (∑ i ∈ range (r + 1), q ^ ((r - i) * l)) * (1 - q ^ l) ≤ 1 := by
      have hrev : ∑ i ∈ range (r + 1), q ^ ((r - i) * l) =
          ∑ j ∈ range (r + 1), (q ^ l) ^ j := by
        have h1 := sum_range_reflect (fun j => q ^ (j * l)) (r + 1)
        calc ∑ i ∈ range (r + 1), q ^ ((r - i) * l)
            = ∑ i ∈ range (r + 1), q ^ ((r + 1 - 1 - i) * l) := rfl
          _ = ∑ j ∈ range (r + 1), q ^ (j * l) := h1
          _ = ∑ j ∈ range (r + 1), (q ^ l) ^ j := by
              refine sum_congr rfl fun j _ => ?_
              rw [← pow_mul, mul_comm j l]
      rw [hrev]
      have hgeo := geom_sum_mul (q ^ l) (r + 1)
      have hsub : (∑ j ∈ range (r + 1), (q ^ l) ^ j) * (1 - q ^ l) =
          1 - (q ^ l) ^ (r + 1) := by linarith
      rw [hsub]
      have : 0 ≤ (q ^ l) ^ (r + 1) := pow_nonneg hql_pos.le _
      linarith
    have hnum_ub : normNum m l a r * σm ^ l ≤
        (σm * binomP m θ k_m) ^ l * ∑ i ∈ range (r + 1), q ^ ((r - i) * l) := by
      unfold normNum
      calc (∑ i ∈ range (r + 1), binomP m (paramT a) i ^ l * (paramQ a) ^ ((r - i) * l)) * σm ^ l
          = ∑ i ∈ range (r + 1), (σm * binomP m θ i) ^ l * q ^ ((r - i) * l) := by
              rw [sum_mul]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_pow]; ring
        _ ≤ ∑ i ∈ range (r + 1), (σm * binomP m θ k_m) ^ l * q ^ ((r - i) * l) := by
              refine sum_le_sum fun i _ => ?_
              have h1 : σm * binomP m θ i ≤ σm * binomP m θ k_m :=
                mul_le_mul_of_nonneg_left (hk_mode i) hσm_pos.le
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (mul_nonneg hσm_pos.le (binomP_nonneg ht0.le ht1.le i)) h1 l)
                (pow_nonneg hq0.le _)
        _ = (σm * binomP m θ k_m) ^ l * ∑ i ∈ range (r + 1), q ^ ((r - i) * l) := by
              rw [← mul_sum]
    calc normNum m l a r * σm ^ l * (1 - q ^ l)
        ≤ ((σm * binomP m θ k_m) ^ l * ∑ i ∈ range (r + 1), q ^ ((r - i) * l)) *
            (1 - q ^ l) := mul_le_mul_of_nonneg_right hnum_ub h1mql_pos.le
      _ = (σm * binomP m θ k_m) ^ l *
            ((∑ i ∈ range (r + 1), q ^ ((r - i) * l)) * (1 - q ^ l)) := by ring
      _ ≤ (σm * binomP m θ k_m) ^ l * 1 :=
            mul_le_mul_of_nonneg_left hq_sum_ub (pow_nonneg (mul_nonneg hσm_pos.le
              (binomP_nonneg ht0.le ht1.le k_m)) l)
      _ ≤ 1 + ε₀ / 32 := by linarith
  have hB_ub : 1 / (normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1))) ≤
      1 + ε₀ / 16 := by
    have hnd := hN_den r hNden_le_r
    rw [dist_eq] at hnd
    have hnd_lb : 1 - ε₀ / 32 ≤
        normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1)) := by
      linarith [(abs_lt.mp hnd).1]
    have hpos_lhs : 0 < 1 - ε₀ / 32 := by linarith [hε₀_le1]
    have h1 : 1 / (normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1))) ≤
        1 / (1 - ε₀ / 32) := one_div_le_one_div_of_le hpos_lhs hnd_lb
    have h2 : 1 / (1 - ε₀ / 32) ≤ 1 + ε₀ / 16 := by
      rw [div_le_iff₀ hpos_lhs]
      have hmul : (1 + ε₀ / 16) * (1 - ε₀ / 32) = 1 + ε₀ / 32 - ε₀ ^ 2 / 512 := by ring
      have hsq : ε₀ ^ 2 ≤ ε₀ := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hε₀_le1 hε₀_pos.le).trans_eq (mul_one _)
      linarith
    exact h1.trans h2
  have hC_ub : (√(r / (θ * m))) ^ (l - 1) ≤ 1 + ε₀ / 32 := by
    have hr_ub : (r : ℝ) / (θ * m) ≤ 1 + u := by
      have hδm : δ * m ≤ θ * u * m := mul_le_mul_of_nonneg_right hδ_θu hm_rpos.le
      have hru : (r : ℝ) ≤ (1 + u) * (θ * m) := by linarith [hmid.2, hδm]
      exact (div_le_iff₀ (mul_pos ht0 hm_rpos)).mpr hru
    have hsq_le : √((r : ℝ) / (θ * m)) ≤ 1 + u := by
      calc √((r : ℝ) / (θ * m)) ≤ √(1 + u) := sqrt_le_sqrt hr_ub
        _ ≤ √((1 + u) ^ 2) := sqrt_le_sqrt (by
            have : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring
            linarith [sq_nonneg u, hu_pos])
        _ = 1 + u := sqrt_sq (by linarith [hu_pos])
    calc (√(r / (θ * m))) ^ (l - 1)
        ≤ (1 + u) ^ (l - 1) := pow_le_pow_left₀ (sqrt_nonneg _) hsq_le (l - 1)
      _ ≤ (1 + u) ^ l := pow_le_pow_right₀ (by linarith [hu_pos]) (Nat.sub_le l 1)
      _ ≤ 1 + ε₀ / 32 := h1u_pow
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hB_nn : 0 ≤ 1 / (normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1))) :=
    by positivity
  have h16_ub : 1 + ε₀ / 32 ≤ 1 + ε₀ / 16 := by linarith [hε₀_pos]
  have hAB : (normNum m l a r * σm ^ l * (1 - q ^ l)) *
      (1 / (normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1)))) ≤
      (1 + ε₀ / 16) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hA_ub.trans h16_ub) hB_ub hB_nn (by positivity)
  have hABC : (normNum m l a r * σm ^ l * (1 - q ^ l)) *
      (1 / (normDen l a r * (√l * (√(2 * π * r * (p * q))) ^ (l - 1)))) *
      (√(r / (θ * m))) ^ (l - 1) ≤ (1 + ε₀ / 16) ^ 3 := by
    rw [show (1 + ε₀ / 16) ^ 3 = (1 + ε₀ / 16) ^ 2 * (1 + ε₀ / 16) by ring]
    exact mul_le_mul hAB (hC_ub.trans h16_ub) (pow_nonneg (sqrt_nonneg _) _) (by positivity)
  have hcube : (1 + ε₀ / 16) ^ 3 ≤ 1 + ε₀ / 2 := by
    have hid : (1 + ε₀ / 2) - (1 + ε₀ / 16) ^ 3 =
        (ε₀ / 16) * (5 - 3 * (ε₀ / 16) - (ε₀ / 16) ^ 2) := by ring
    have hsq : (ε₀ / 16) ^ 2 ≤ ε₀ / 16 := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (by linarith [hε₀_le1] : ε₀ / 16 ≤ 1)
        (by positivity)).trans_eq (mul_one _)
    have hpos : 0 ≤ 5 - 3 * (ε₀ / 16) - (ε₀ / 16) ^ 2 := by linarith [hε₀_le1]
    have hmul := mul_nonneg (by positivity : 0 ≤ ε₀ / 16) hpos
    linarith
  exact hABC.trans hcube

private lemma main_upper_tail {m l r : ℕ} {a ε₀ δ ρ : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hrm : r ≤ m)
    (hρ_pos : 0 < ρ) (hmid_not : ¬ ((paramT a - δ) * m ≤ r ∧ (r : ℝ) ≤ (paramT a + δ) * m))
    (hρ₁ : ∀ m' i : ℕ, (i : ℝ) ≤ (paramT a - δ) * m' → binomP m' (paramT a) i ≤ ρ ^ m')
    (hρ₂ : ∀ m' i : ℕ, (paramT a + δ / 2) * m' ≤ i → binomP m' (paramT a) i ≤ ρ ^ m')
    (hρ₃ : exp ((δ / 2) * log (paramQ a)) ≤ ρ)
    (hpoly_small :
      ((1 - (paramQ a) ^ l) * (√(2 * π * (paramT a * (1 - paramT a))) + 1) ^ l /
          (√l * (√(2 * π * paramT a * (paramP a * paramQ a))) ^ (l - 1))) *
        (((m + 1 : ℝ) ^ (2 * l + 1)) * ρ ^ m) ≤ ε₀ / 2) :
    x m l a r / asymptotic m l a ≤ 1 + ε₀ / 2 := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0 : ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σm : ℝ := √(2 * π * m * (θ * (1 - θ)))
  let σr0 : ℝ := √(2 * π * (θ * m) * (p * q))
  have hσm_pos : 0 < σm := by
    have : 0 < 1 - θ := sub_pos.mpr ht1
    positivity
  have hql_lt1 : q ^ l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have h1mql_pos : 0 < 1 - q ^ l := sub_pos.mpr hql_lt1
  let c_asym : ℝ := √l * (√(2 * π * θ * (p * q))) ^ (l - 1)
  have hc_asym_pos : 0 < c_asym := by positivity
  let C_asym : ℝ := (1 - q ^ l) * (√(2 * π * (θ * (1 - θ))) + 1) ^ l / c_asym
  have htail_norm : normNum m l a r ≤ (m + 1 : ℝ) * ρ ^ m := by
    have hterm_tail : ∀ i ∈ range (r + 1),
        binomP m θ i ^ l * q ^ ((r - i) * l) ≤ ρ ^ m := by
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rcases not_and_or.mp hmid_not with hlo | hhi
      · have hlt : (r : ℝ) < (θ - δ) * m := lt_of_not_ge hlo
        have hi_le : (i : ℝ) ≤ (θ - δ) * m := by
          have : (i : ℝ) ≤ r := by exact_mod_cast hir
          linarith
        have hbi : binomP m θ i ≤ ρ ^ m := hρ₁ m i hi_le
        have hbi_pow : binomP m θ i ^ l ≤ binomP m θ i := by
          have hle1 : binomP m θ i ≤ 1 := binomP_le_one ht0.le ht1.le i
          have hnn : 0 ≤ binomP m θ i := binomP_nonneg ht0.le ht1.le i
          calc binomP m θ i ^ l ≤ binomP m θ i ^ 1 := pow_le_pow_of_le_one hnn hle1 hl
            _ = binomP m θ i := pow_one _
        have hq_le1 : q ^ ((r - i) * l) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        calc binomP m θ i ^ l * q ^ ((r - i) * l)
            ≤ binomP m θ i ^ l * 1 := mul_le_mul_of_nonneg_left hq_le1 (pow_nonneg
              (binomP_nonneg ht0.le ht1.le i) l)
          _ = binomP m θ i ^ l := mul_one _
          _ ≤ binomP m θ i := hbi_pow
          _ ≤ ρ ^ m := hbi
      · have hgt : (θ + δ) * m < r := lt_of_not_ge hhi
        by_cases hsplit : (i : ℝ) ≤ (θ + δ / 2) * m
        · have hdiff : (δ / 2) * m ≤ ((r - i : ℕ) : ℝ) := by
            rw [Nat.cast_sub hir]
            linarith
          have hq_exp : q ^ ((r - i) * l) ≤ ρ ^ m := by
            have hq_le1 : q ^ ((r - i) * l) ≤ q ^ (r - i) :=
              pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_right (r - i) hl)
            have hq_exp_eq : q ^ (r - i) = exp (((r - i : ℕ) : ℝ) * log q) := by
              rw [← rpow_natCast q (r - i), rpow_def_of_pos hq0]
              dsimp only [q]
              ring_nf
            have hρ₃_eq : (exp ((δ / 2) * log q)) ^ m =
                exp (((δ / 2) * m) * log q) := by
              rw [← exp_nat_mul]
              ring_nf
            have hlog_neg : log q < 0 := log_neg hq0 hq1
            have hexp_le : exp (((r - i : ℕ) : ℝ) * log q) ≤
                (exp ((δ / 2) * log q)) ^ m := by
              rw [hρ₃_eq]
              exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdiff hlog_neg.le)
            calc q ^ ((r - i) * l) ≤ q ^ (r - i) := hq_le1
              _ = exp (((r - i : ℕ) : ℝ) * log q) := hq_exp_eq
              _ ≤ (exp ((δ / 2) * log q)) ^ m := hexp_le
              _ ≤ ρ ^ m := pow_le_pow_left₀ (exp_pos _).le hρ₃ m
          have hbi_le1 : binomP m θ i ^ l ≤ 1 :=
            pow_le_one₀ (binomP_nonneg ht0.le ht1.le i) (binomP_le_one ht0.le ht1.le i)
          calc binomP m θ i ^ l * q ^ ((r - i) * l)
              ≤ 1 * q ^ ((r - i) * l) :=
                mul_le_mul_of_nonneg_right hbi_le1 (pow_nonneg hq0.le _)
            _ = q ^ ((r - i) * l) := one_mul _
            _ ≤ ρ ^ m := hq_exp
        · have hi_ge : (θ + δ / 2) * m ≤ i := le_of_lt (lt_of_not_ge hsplit)
          have hbi : binomP m θ i ≤ ρ ^ m := hρ₂ m i hi_ge
          have hbi_pow : binomP m θ i ^ l ≤ binomP m θ i := by
            have hle1 : binomP m θ i ≤ 1 := binomP_le_one ht0.le ht1.le i
            have hnn : 0 ≤ binomP m θ i := binomP_nonneg ht0.le ht1.le i
            calc binomP m θ i ^ l ≤ binomP m θ i ^ 1 := pow_le_pow_of_le_one hnn hle1 hl
              _ = binomP m θ i := pow_one _
          have hq_le1 : q ^ ((r - i) * l) ≤ 1 := pow_le_one₀ hq0.le hq1.le
          calc binomP m θ i ^ l * q ^ ((r - i) * l)
              ≤ binomP m θ i ^ l * 1 := mul_le_mul_of_nonneg_left hq_le1 (pow_nonneg
                (binomP_nonneg ht0.le ht1.le i) l)
            _ = binomP m θ i ^ l := mul_one _
            _ ≤ binomP m θ i := hbi_pow
            _ ≤ ρ ^ m := hbi
    unfold normNum
    calc ∑ i ∈ range (r + 1), binomP m (paramT a) i ^ l * (paramQ a) ^ ((r - i) * l)
        ≤ ∑ _i ∈ range (r + 1), ρ ^ m := sum_le_sum hterm_tail
      _ = (r + 1 : ℝ) * ρ ^ m := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (m + 1 : ℝ) * ρ ^ m := by
          have : (r + 1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.add_le_add_right hrm 1
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hρ_pos.le m)
  have hden_ub : 1 / normDen l a r ≤ (m + 1 : ℝ) ^ l := by
    have hpos : 0 < ((r + 1 : ℝ) ^ l)⁻¹ := by positivity
    have h1 : 1 / normDen l a r ≤ (r + 1 : ℝ) ^ l := by
      have := one_div_le_one_div_of_le hpos (normDen_ge_inv_pow hl ha r)
      simpa [one_div] using this
    have h2 : (r + 1 : ℝ) ^ l ≤ (m + 1 : ℝ) ^ l :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hrm 1) l
    exact h1.trans h2
  have hasym_inv_ub : 1 / asymNorm m l a ≤ C_asym * (m + 1 : ℝ) ^ l := by
    have hσm_ub : σm ≤ (√(2 * π * (θ * (1 - θ))) + 1) * (m + 1 : ℝ) := by
      have hsq : √(m : ℝ) ≤ m + 1 := by
        calc √(m : ℝ) ≤ √((m + 1 : ℝ) ^ 2) :=
              sqrt_le_sqrt (by
                have : (m + 1 : ℝ) ^ 2 = (m : ℝ) ^ 2 + 2 * m + 1 := by ring
                linarith [sq_nonneg (m : ℝ), hm_rpos])
          _ = m + 1 := sqrt_sq (by positivity)
      have hσmeq : σm = √(2 * π * (θ * (1 - θ))) * √m := by
        dsimp only [σm]
        rw [show 2 * π * m * (θ * (1 - θ)) = (2 * π * (θ * (1 - θ))) * m by ring,
          sqrt_mul (by
            have : 0 < 1 - θ := sub_pos.mpr ht1
            positivity)]
      rw [hσmeq]
      calc √(2 * π * (θ * (1 - θ))) * √m
          ≤ √(2 * π * (θ * (1 - θ))) * (m + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _)
        _ ≤ (√(2 * π * (θ * (1 - θ))) + 1) * (m + 1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc_lb : c_asym ≤ √l * σr0 ^ (l - 1) := by
      dsimp only [c_asym, σr0]
      have h1 : 2 * π * θ * (p * q) ≤ 2 * π * (θ * m) * (p * q) := by
        have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        calc 2 * π * θ * (p * q)
            = 2 * π * θ * (p * q) * 1 := (mul_one _).symm
          _ ≤ 2 * π * θ * (p * q) * m := mul_le_mul_of_nonneg_left h1m (by positivity)
          _ = 2 * π * (θ * m) * (p * q) := by ring
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h1) (l - 1))
        (sqrt_nonneg _)
    have h1asym : 1 / asymNorm m l a = (1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1)) := by
      have hhl_ne : (√l * σr0 ^ (l - 1)) ≠ 0 := by positivity
      dsimp only [asymNorm]
      change 1 / (((1 / σm) ^ l * (1 / (1 - q ^ l))) / (1 / (√l * σr0 ^ (l - 1)))) =
        (1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1))
      rw [div_pow, one_pow, div_div_eq_mul_div, div_eq_div_iff (by positivity) hhl_ne]
      rw [one_mul, one_div_mul_cancel hhl_ne]
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ = ((1 - q ^ l) * (1 / (1 - q ^ l))) * (σm ^ l * (1 / σm ^ l)) := by
            rw [mul_one_div_cancel h1mql_pos.ne', mul_one_div_cancel (pow_ne_zero l hσm_pos.ne')]
        _ = (1 - q ^ l) * σm ^ l * (1 / σm ^ l * (1 / (1 - q ^ l))) := by ring
    rw [h1asym]
    have hnum : (1 - q ^ l) * σm ^ l ≤
        (1 - q ^ l) * ((√(2 * π * (θ * (1 - θ))) + 1) ^ l * (m + 1 : ℝ) ^ l) := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσm_pos.le hσm_ub l) h1mql_pos.le
    calc (1 - q ^ l) * σm ^ l / (√l * σr0 ^ (l - 1))
        ≤ ((1 - q ^ l) * ((√(2 * π * (θ * (1 - θ))) + 1) ^ l *
            (m + 1 : ℝ) ^ l)) / c_asym := div_le_div₀ (by positivity) hnum hc_asym_pos hc_lb
      _ = C_asym * (m + 1 : ℝ) ^ l := by
          dsimp only [C_asym]; ring
  have hdiv_eq : x m l a r / asymptotic m l a =
      normNum m l a r * (1 / normDen l a r) * (1 / asymNorm m l a) := by
    rw [x_eq_normalized ha hl hrm, asymptotic_eq_normalized hm_pos hl ha]
    have hpow_ne : ((1 + 2 * a) / (1 + a)) ^ (m * l) ≠ 0 := by positivity
    field_simp
  have hnorm_nn : 0 ≤ normNum m l a r := by
    unfold normNum
    exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le _) l)
      (pow_nonneg hq0.le _)
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hden_nn : 0 ≤ 1 / normDen l a r := by positivity
  have hasym_inv_nn : 0 ≤ 1 / asymNorm m l a :=
    div_nonneg zero_le_one (asymNorm_pos hm_pos hl ha).le
  have hprod_bound : x m l a r / asymptotic m l a ≤
      C_asym * (((m + 1 : ℝ) ^ (2 * l + 1)) * ρ ^ m) := by
    rw [hdiv_eq]
    calc normNum m l a r * (1 / normDen l a r) * (1 / asymNorm m l a)
        ≤ ((m + 1 : ℝ) * ρ ^ m) * ((m + 1 : ℝ) ^ l) * (C_asym * (m + 1 : ℝ) ^ l) := by
          refine mul_le_mul (mul_le_mul htail_norm hden_ub hden_nn (by positivity))
            hasym_inv_ub hasym_inv_nn (by positivity)
      _ = C_asym * (((m + 1 : ℝ) ^ (2 * l + 1)) * ρ ^ m) := by
          rw [show 2 * l + 1 = 1 + l + l by omega, pow_add, pow_add, pow_one]
          ring
  linarith [hprod_bound, hpoly_small]

theorem max_asymptotic :
    ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a →
      Tendsto (fun m : ℕ => maxValue m l a / asymptotic m l a) atTop (𝓝 1) := by
  intro l hl a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀_leε : ε₀ ≤ ε := min_le_left _ _
  have hp0 := paramP_pos ha
  have hp1 := paramP_lt_one ha
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σθ : ℝ := √(θ * (1 - θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q ^ l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have hql_pos : 0 < q ^ l := pow_pos hq0 l
  have h1mql_pos : 0 < 1 - q ^ l := sub_pos.mpr hql_lt1
  let u : ℝ := min (ε₀ / (128 * l)) (1 / (16 * l))
  have hu_pos : 0 < u := by positivity
  have hlu16 : (l : ℝ) * u ≤ 1 / 16 := by
    have : u ≤ 1 / (16 * l) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hlu128 : (l : ℝ) * u ≤ ε₀ / 128 := by
    have : u ≤ ε₀ / (128 * l) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hu_half : u ≤ 1 / 4 := by
    have h1 : u ≤ 1 / (16 * (l : ℝ)) := min_le_right _ _
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : 1 / (16 * (l : ℝ)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1u_pow : (1 + u) ^ l ≤ 1 + ε₀ / 32 := by
    have hexp1 : 1 + u ≤ exp u := by linarith [add_one_le_exp u]
    have hexp2 : (1 + u) ^ l ≤ exp ((l : ℝ) * u) := by
      calc (1 + u) ^ l ≤ (exp u) ^ l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l : ℝ) * u) := by rw [← exp_nat_mul]
    have h1 := abs_exp_sub_one_le (by
      rw [abs_of_nonneg (show 0 ≤ (l : ℝ) * u by positivity)]; linarith [hlu16])
    rw [abs_of_nonneg (show 0 ≤ (l : ℝ) * u by positivity)] at h1
    linarith [(abs_le.mp h1).2, hlu128]
  have h1mu2_pow : 1 - ε₀ / 64 ≤ (1 - 2 * u) ^ l := by
    have h1u : 0 ≤ 1 - 2 * u := by linarith [hu_half]
    have hber : ∀ m : ℕ, 1 - (m : ℝ) * (2 * u) ≤ (1 - 2 * u) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        push_cast
        have hmul := mul_le_mul_of_nonneg_left ih h1u
        have : (1 - 2 * u) * (1 - (k : ℝ) * (2 * u)) =
            1 - ((k : ℝ) + 1) * (2 * u) + (k : ℝ) * (2 * u) ^ 2 := by ring
        have hsq : 0 ≤ (k : ℝ) * (2 * u) ^ 2 := by positivity
        linarith
    linarith [hber l, hlu128]
  have h1mu_pow : 1 - ε₀ / 32 ≤ (1 - u) ^ l :=
    le_trans (by linarith [hε₀_pos])
      (h1mu2_pow.trans (pow_le_pow_left₀ (by linarith [hu_half]) (by linarith [hu_pos]) l))
  let δ : ℝ := min (θ / 2) (min ((1 - θ) / 2) (θ * u))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_θ : δ ≤ θ / 2 := min_le_left _ _
  have hδ_θu : δ ≤ θ * u := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hql_pos.le hql_lt1).eventually
      (ge_mem_nhds (by positivity : 0 < ε₀ / 32)))
  have hK_sum : (1 - ε₀ / 32) / (1 - q ^ l) ≤
      ∑ j ∈ range (K + 1), q ^ (j * l) := by
    have hgeo : ∑ j ∈ range (K + 1), (q ^ l) ^ j =
        (1 - (q ^ l) ^ (K + 1)) / (1 - q ^ l) := by
      have := geom_sum_mul (q ^ l) (K + 1)
      have hsub : (∑ j ∈ range (K + 1), (q ^ l) ^ j) * (1 - q ^ l) =
          1 - (q ^ l) ^ (K + 1) := by linarith
      exact eq_div_of_mul_eq h1mql_pos.ne' hsub
    have hpow_le : (q ^ l) ^ (K + 1) ≤ ε₀ / 32 := hK (K + 1) (Nat.le_succ K)
    calc (1 - ε₀ / 32) / (1 - q ^ l)
        ≤ (1 - (q ^ l) ^ (K + 1)) / (1 - q ^ l) := by gcongr
      _ = ∑ j ∈ range (K + 1), (q ^ l) ^ j := hgeo.symm
      _ = ∑ j ∈ range (K + 1), q ^ (j * l) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm j l]
  obtain ⟨N₁, hN₁⟩ := binom_stirling_unif ht0 ht1 (M := 1) (ε := u) zero_lt_one hu_pos
  obtain ⟨N_den, hN_den⟩ := Metric.tendsto_atTop.mp (tendsto_normDen hl ha) (ε₀ / 32)
    (by positivity)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_lt1, hρ₁⟩ := binomP_lower_tail ht0 ht1 hδ_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_lt1, hρ₂'⟩ :=
    binomP_lower_tail (sub_pos.2 ht1) (by linarith) (by positivity : 0 < δ / 2)
  have hρ₂ : ∀ m' i : ℕ, (θ + δ / 2) * m' ≤ i → binomP m' θ i ≤ ρ₂ ^ m' := fun m' i hi => by
    rcases le_or_gt i m' with h | h
    · convert hρ₂' m' (m' - i) (by push_cast [Nat.cast_sub h]; linarith) using 1
      unfold binomP; rw [Nat.choose_symm h, Nat.sub_sub_self h, sub_sub_cancel]; ring
    · unfold binomP; rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
  let ρ₃ : ℝ := exp ((δ / 2) * log q)
  have hρ₃_pos : 0 < ρ₃ := exp_pos _
  have hρ₃_lt1 : ρ₃ < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (by positivity) (log_neg hq0 hq1))
  let ρ : ℝ := max ρ₁ (max ρ₂ ρ₃)
  have hρ_pos : 0 < ρ := lt_max_of_lt_left hρ₁_pos
  have hρ_lt1 : ρ < 1 := max_lt hρ₁_lt1 (max_lt hρ₂_lt1 hρ₃_lt1)
  let c_asym : ℝ := √l * (√(2 * π * θ * (p * q))) ^ (l - 1)
  let C_asym : ℝ := (1 - q ^ l) * (√(2 * π * (θ * (1 - θ))) + 1) ^ l / c_asym
  have hpoly_tend : Tendsto (fun m : ℕ => C_asym * (((m + 1 : ℝ) ^ (2 * l + 1)) * ρ ^ m))
      atTop (𝓝 0) := by
    simpa [pow_succ, ← mul_assoc, hρ_pos.ne'] using (((tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * l + 1)
        (abs_lt.2 ⟨by linarith, hρ_lt1⟩))).div_const ρ).const_mul C_asym
  obtain ⟨N_poly, hN_poly⟩ := eventually_atTop.mp
    (hpoly_tend.eventually (ge_mem_nhds (by positivity : 0 < ε₀ / 2)))
  let M_req : ℝ := max (max ((K + 1 : ℝ) / θ + 2) ((K + 1 : ℝ) / σθ + 2))
    (max (max ((K + 1 : ℝ) ^ 2 / (2 * u * σθ ^ 2) + 2) (1 / (θ * u) + 2))
      (max (N_den / (θ - δ) + 2) (2 / δ + 2)))
  let B_m : ℝ := max M_req (√M_req + 2)
  obtain ⟨N_sq, hN_sq⟩ := eventually_atTop.mp
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B_m)
  let M_cut : ℕ := max N₁ (max N_poly (max N_sq 4))
  refine ⟨M_cut, fun m hm => ?_⟩
  have hmN1 : N₁ ≤ m := (le_max_left _ _).trans hm
  have hmPoly : N_poly ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmSq : N_sq ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm4 : 4 ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < m := by positivity
  have hasym_pos : 0 < asymptotic m l a := by
    rw [asymptotic_eq_normalized hm_pos hl ha]
    have : 0 < (1 + 2 * a) / (1 + a) := by positivity
    exact mul_pos (pow_pos this _) (asymNorm_pos hm_pos hl ha)
  have hBm : B_m ≤ √m := hN_sq m hmSq
  have hMreq_sq : M_req ≤ √m := (le_max_left _ _).trans hBm
  have h1_le_sqm : 1 ≤ √m := by
    calc (1 : ℝ) ≤ √4 := by norm_num
      _ ≤ √m := sqrt_le_sqrt (by exact_mod_cast hm4)
  have hMreq_m : M_req ≤ m := by
    calc M_req ≤ √m := hMreq_sq
      _ = √m * 1 := (mul_one _).symm
      _ ≤ √m * √m := mul_le_mul_of_nonneg_left h1_le_sqm (by positivity)
      _ = m := mul_self_sqrt hm_rpos.le
  have hK_θm : (K + 1 : ℝ) / θ ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_left _ _).trans hMreq_m)
    linarith
  have hK_σm : (K + 1 : ℝ) / σθ ≤ √m := by
    have h1 := (le_max_right _ _).trans ((le_max_left _ _).trans hMreq_sq)
    linarith
  have hK_u : (K + 1 : ℝ) ^ 2 / (2 * u * σθ ^ 2) ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have h1_θu : 1 / (θ * u) ≤ m := by
    have h1 := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have hNden_m : N_den / (θ - δ) ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have hδ_m : 2 / δ ≤ m := by
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have h2_le_δm : 2 ≤ δ * m := by linarith [(div_le_iff₀ hδ_pos).mp hδ_m]
  let r₀ : ℕ := ⌊θ * m⌋₊
  have hr₀_le_m : r₀ ≤ m := by
    have h1 : (r₀ : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
    have h2 : θ * m < m := mul_lt_of_lt_one_left hm_rpos ht1
    exact_mod_cast h1.trans h2.le
  have hK_le_r₀ : K ≤ r₀ := by
    have h1 : (K + 1 : ℝ) ≤ θ * m := by linarith [(div_le_iff₀ ht0).mp hK_θm]
    have h2 : θ * m < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (K : ℝ) < (r₀ : ℝ) := by linarith
    exact_mod_cast h3.le
  have hr₀_ge_band : (θ - δ) * m ≤ r₀ := by
    have h2 : θ * m < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub : (θ - δ) * m ≤ θ * m - 2 := by
      have : (θ - δ) * m = θ * m - δ * m := by ring
      linarith [h2_le_δm]
    linarith [hsub, h2]
  have hr₀_pos : 0 < r₀ := by
    have : 0 < (θ - δ) * m := mul_pos (by linarith [hδ_lt_θ]) hm_rpos
    have : (0 : ℝ) < r₀ := lt_of_lt_of_le this hr₀_ge_band
    exact_mod_cast this
  have hNden_le_r₀ : N_den ≤ r₀ := by
    have h1 : (N_den : ℝ) ≤ (θ - δ) * m := by
      linarith [(div_le_iff₀ (by linarith [hδ_lt_θ])).mp hNden_m]
    exact_mod_cast h1.trans hr₀_ge_band
  have h_lower : 1 - ε₀ / 2 ≤ maxValue m l a / asymptotic m l a := by
    have hxr_le_max : x m l a r₀ / asymptotic m l a ≤ maxValue m l a / asymptotic m l a := by
      apply div_le_div_of_nonneg_right _ hasym_pos.le
      exact le_sup' (x m l a) (mem_range.mpr (Nat.lt_succ_of_le hr₀_le_m))
    exact (main_lower_bound hm_pos hl ha hr₀_pos hr₀_le_m hK_le_r₀ hNden_le_r₀ hmN1
      hε₀_pos hε₀_le1 hu_pos hu_half h1mu_pow h1mu2_pow hK_sum hK_σm hK_u h1_θu rfl
      hN₁ hN_den).trans hxr_le_max
  have h_upper_all : ∀ r ∈ range (m + 1),
      x m l a r / asymptotic m l a ≤ 1 + ε₀ / 2 := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    by_cases hmid : (θ - δ) * m ≤ r ∧ (r : ℝ) ≤ (θ + δ) * m
    · exact main_upper_mid hm_pos hl ha hrm hmN1 hε₀_pos hε₀_le1 hu_pos hδ_pos hδ_lt_θ hδ_θu
        h1u_pow hK_σm hNden_m hmid hN₁ hN_den
    · exact main_upper_tail hm_pos hl ha hrm hρ_pos hmid
        (fun m' i hi => (hρ₁ m' i hi).trans (pow_le_pow_left₀ hρ₁_pos.le (le_max_left _ _) m'))
        (fun m' i hi => (hρ₂ m' i hi).trans
          (pow_le_pow_left₀ hρ₂_pos.le ((le_max_left _ _).trans (le_max_right _ _)) m'))
        ((le_max_right _ _).trans (le_max_right _ _)) (hN_poly m hmPoly)
  have h_upper : maxValue m l a / asymptotic m l a ≤ 1 + ε₀ / 2 := by
    rw [div_le_iff₀ hasym_pos]
    unfold maxValue
    refine sup'_le _ _ fun r hr => ?_
    exact (div_le_iff₀ hasym_pos).mp (h_upper_all r hr)
  rw [dist_eq, abs_lt]
  constructor <;> linarith [hε₀_pos, hε₀_leε]

end OMA.Arxiv2604H4

theorem OMA.solution : OMA.R_arxiv_2604_14639_R3.H1 := by
  intro l hl a ha
  exact ⟨fun m hm => GPAlpha.unimodal m l hm hl a ha,
    GPBeta.logConcave l hl a ha,
    OMA.Arxiv2604H4.max_asymptotic l hl a ha⟩
