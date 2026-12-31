import OMAStatements.S_arxiv_2604_14639
import Mathlib

-- Credit: @Qwert-ly
-- Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1.

-- Independent reduction of Conjecture 1.1. The final namespace contains
-- both hypotheses and the deduction of the four clauses. The first three
-- source blocks prove (a), (b), (d) for positive real weights.
--
-- For (c) let n=r+1 and q=a^l. Equality at adjacent indices would give
-- q^n dividing the change of full row sums, whose first digit after
-- division by q is n^l-r^l modulo q. The next digits and moment estimates
-- exclude the central residue and all cubes. The other weights have an
-- explicit finite range at each a. At a=1 a lattice Gaussian comparison
-- and a dyadic prefix argument leave only even r and odd l.
-- See also the unit-weight work of @MonMothma1ABY in Left to Solve notes
-- 3200556, 3201075, 3201076 and 3201198, and the tests by @zainhash.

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

private def term (m l : ℕ) (a:ℝ) (i:ℕ) : ℝ :=
  ((m.choose i : ℝ)*a^i)^l

private def numerator (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r+1), term m l a i

private def denominator (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  numerator r l a r

private noncomputable def ratio (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  numerator m l a r/denominator l a r

private def UnimodalThrough (f : ℕ → ℝ) (m:ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r+1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r+1) ≤ f r)

private def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a:ℝ) (ha : 0 ≤ a) (i:ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a:ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a:ℝ) (ha : 0 ≤ a) (r:ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r+1))
  simpa only [numerator, term_zero] using h

theorem denominator_pos (l:ℕ) (a:ℝ) (ha : 0 ≤ a) (r:ℕ) :
    0 < denominator l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

end GPAlpha.Glasby

end

section

open scoped BigOperators Polynomial

namespace GPAlpha.Glasby

private noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n+1), Polynomial.monomial i ((n.choose i : ℝ)^l)

end GPAlpha.Glasby

end

section

namespace GPAlpha.Glasby

theorem term_pos_of_le (m l : ℕ) (a:ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem numerator_succ (m l : ℕ) (a:ℝ) (r:ℕ) :
    numerator m l a (r+1) = numerator m l a r+term m l a (r+1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem denominator_one (a:ℝ) (r:ℕ) :
    denominator 1 a r = (1+a)^r := by
  simpa [denominator, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

end GPAlpha.Glasby

end

section

namespace GPAlpha.GlasbyA

open scoped BigOperators

private def highPairA (r i j : ℕ) : ℝ :=
  ((r+1).choose i : ℝ)*(r-1).choose j

private def highPairB (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ)*r.choose j

private def highPairC (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ)*(r-1).choose j

private def binomialConvolutionAt (u v k i : ℕ) : ℝ :=
  if i ≤ k then (u.choose i : ℝ)*v.choose (k-i) else 0

private def highA (r k i : ℕ) : ℝ := binomialConvolutionAt (r+1) (r-1) k i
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
    (r:ℝ)*((r-1).choose j : ℝ) =
      ((r:ℝ)-j)*(r.choose j : ℝ) := by
  by_cases hj : j ≤ r
  · have hnat : (r-1).choose j*r = r.choose j*(r-j) := by
      simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r-1) j
    have hreal : ((r-1).choose j : ℝ)*(r:ℝ) =
        (r.choose j : ℝ)*((r:ℝ)-j) := by exact_mod_cast hnat
    nlinarith only [hreal]
  · have hjr : r < j := Nat.lt_of_not_ge hj
    have hprev : r-1 < j := (Nat.sub_le r 1).trans_lt hjr
    simp [Nat.choose_eq_zero_of_lt hjr, Nat.choose_eq_zero_of_lt hprev]

theorem highPairC_reflected_difference (r i j : ℕ) (hr : 1 ≤ r) :
    (r:ℝ)*(highPairC r i j-highPairC r j i) =
      ((i:ℝ)-j)*highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ)*((r:ℝ)*((r-1).choose j : ℝ)) -
        (r.choose j : ℝ)*((r:ℝ)*((r-1).choose i : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr, high_choose_down r i hr]; ring

theorem highPairC_reflected_order (r i j : ℕ) (hr : 1 ≤ r) (hij : i ≤ j) :
    highPairC r i j ≤ highPairC r j i := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hd := highPairC_reflected_difference r i j hr
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hij') (highPairB_nonneg r i j)
  apply (mul_le_mul_iff_right₀ hr0).mp
  nlinarith only [hd, hnonpos]

theorem highPairC_reflected_power_nonneg (r i j p : ℕ) (hr : 1 ≤ r) :
    0 ≤ ((i:ℝ)-j)*(highPairC r i j^p-highPairC r j i^p) := by
  by_cases hij : i ≤ j
  · have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hp := pow_le_pow_left₀ (highPairC_nonneg r i j)
      (highPairC_reflected_order r i j hr hij) p
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij') (sub_nonpos.mpr hp)
  · have hji : j ≤ i := (Nat.lt_of_not_ge hij).le
    have hji' : (j:ℝ) ≤ i := by exact_mod_cast hji
    have hp := pow_le_pow_left₀ (highPairC_nonneg r j i)
      (highPairC_reflected_order r j i hr hji) p
    exact mul_nonneg (sub_nonneg.mpr hji') (sub_nonneg.mpr hp)

theorem highPairC_weighted_mean (r k p : ℕ) (hr : 1 ≤ r) :
    (k:ℝ)/2*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ)*highPairC r q.1 q.2^p := by
  have hswap :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ)-q.2)*highPairC r q.2 q.1^p) =
      -(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ)-q.2)*highPairC r q.1 q.2^p) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((q.2 : ℝ)-q.1)*highPairC r q.1 q.2^p := by
        simpa only [Prod.fst_swap, Prod.snd_swap] using
          (Finset.Nat.sum_antidiagonal_swap (n := k)
            (f := fun q => ((q.2 : ℝ)-q.1)*highPairC r q.1 q.2^p))
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro q hq
        ring
  have hnonneg : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ)-q.2)*(highPairC r q.1 q.2^p-highPairC r q.2 q.1^p) := by
    exact Finset.sum_nonneg (fun q _ => highPairC_reflected_power_nonneg r q.1 q.2 p hr)
  simp_rw [mul_sub] at hnonneg
  rw [Finset.sum_sub_distrib, hswap] at hnonneg
  have hcenter : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ)-q.2)*highPairC r q.1 q.2^p := by linarith
  have htotal : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ)-q.2)*highPairC r q.1 q.2^p) =
      2*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ)*highPairC r q.1 q.2^p) -
        (k:ℝ)*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : (q.1 : ℝ)+q.2 = k := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hq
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
    (∑ i ∈ Finset.range (u+1), binomialConvolutionAt u v k i^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, ((u.choose q.1 : ℝ)*v.choose q.2)^p := by
  have hp0 : p ≠ 0 := by omega
  have hcut : (∑ i ∈ Finset.range (u+1), binomialConvolutionAt u v k i^p) =
      ∑ i ∈ Finset.range (k+1), binomialConvolutionAt u v k i^p := by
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
    (∑ i ∈ Finset.range (r+2), highA r k i^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p := by
  simpa only [highA, highPairA, Nat.add_assoc] using
    binomialConvolution_power_sum (r+1) (r-1) k p hp

theorem highB_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (r+1), highB r k i^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p :=
  binomialConvolution_power_sum r r k p hp

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

private def strongIncrementP (r l : ℕ) (a:ℝ) : ℝ :=
  ((r:ℝ)+1)^l*(denominator l a (r+1)-denominator l a r) *
      denominator l a (r-1) -
    (r:ℝ)^l*(denominator l a r-denominator l a (r-1))*denominator l a r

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

theorem actual_turanPoly_eval (l n : ℕ) (a:ℝ) :
    (turanPoly l n).eval (a^l) = denominator l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    denominator, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

private def strongIncrementPolynomial (r l : ℕ) : ℝ[X] :=
  Polynomial.C (((r:ℝ)+1)^l)*(turanPoly l (r+1)*turanPoly l (r-1)) -
    Polynomial.C ((r:ℝ)^l)*(turanPoly l r*turanPoly l r) -
    Polynomial.C (((r:ℝ)+1)^l-(r:ℝ)^l)*(turanPoly l r*turanPoly l (r-1))

theorem strongIncrementPolynomial_coeff (r l k : ℕ) (hl : 1 ≤ l) :
    (strongIncrementPolynomial r l).coeff k =
      ((r:ℝ)+1)^l*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^l) -
      (r:ℝ)^l*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^l) -
      (((r:ℝ)+1)^l-(r:ℝ)^l)*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^l) := by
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

theorem strongIncrementPolynomial_eval (r l : ℕ) (a:ℝ) :
    (strongIncrementPolynomial r l).eval (a^l) = strongIncrementP r l a := by
  simp only [strongIncrementPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, actual_turanPoly_eval, strongIncrementP]
  ring

theorem strongIncrementP_one_nonneg (r:ℕ) (hr : 1 ≤ r) (a:ℝ) (ha : 0 ≤ a) :
    0 ≤ strongIncrementP r 1 a := by
  have hprev : denominator 1 a r = (1+a)*denominator 1 a (r-1) := by
    simp only [denominator_one]
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hnext : denominator 1 a (r+1) = (1+a)*denominator 1 a r := by
    simp only [denominator_one, pow_succ']
  have hid : strongIncrementP r 1 a = a*denominator 1 a r*denominator 1 a (r-1) := by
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

private theorem young_one_core (k:ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x^(k+1)+(k:ℝ)*y^(k+1) -
      ((k:ℝ)+1)*x*y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x*(x^(k+1)+(k:ℝ)*y^(k+1) -
        ((k:ℝ)+1)*x*y^k) +
        ((k:ℝ)+1)*(x-y)^2*y^k := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_one (p:ℕ) (hp : 1 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p:ℝ)*y^(p-1)*(x-y) ≤ x^p-y^p := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k+1 := ⟨p-1, by omega⟩
  have h := young_one_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one, pow_add] at *
  nlinarith only [h]

private theorem young_square_core (k:ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 2*x^(k+2)+(k:ℝ)*y^(k+2) -
      ((k:ℝ)+2)*x^2*y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x*(2*x^(k+2)+(k:ℝ)*y^(k+2) -
        ((k:ℝ)+2)*x^2*y^k) +
        (x-y)^2*y^k*(((k:ℝ)+2)*x+((k:ℝ)+1)*y) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_square (p:ℕ) (hp : 2 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p:ℝ)*y^(p-2)*(x^2-y^2) ≤ 2*(x^p-y^p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k+2 := ⟨p-2, by omega⟩
  have h := young_square_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

private theorem young_fourth_core (k:ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 4*x^(k+4)+(k:ℝ)*y^(k+4) -
      ((k:ℝ)+4)*x^4*y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x*(4*x^(k+4)+(k:ℝ)*y^(k+4) -
        ((k:ℝ)+4)*x^4*y^k) +
        (x-y)^2*y^k *
          (((k:ℝ)+4)*x^3+((k:ℝ)+3)*x^2*y +
            ((k:ℝ)+2)*x*y^2+((k:ℝ)+1)*y^3) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_fourth (p:ℕ) (hp : 4 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p:ℝ)*y^(p-4)*(x^4-y^4) ≤ 4*(x^p-y^p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k+4 := ⟨p-4, by omega⟩
  have h := young_fourth_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

theorem four_power_sum_le_of_sq_prefix (p:ℕ) (hp : 2 ≤ p)
    (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2) (hy34 : y4 ≤ y3)
    (h1 : y1^2 ≤ x1^2)
    (h2 : y1^2+y2^2 ≤ x1^2+x2^2)
    (h3 : y1^2+y2^2+y3^2 ≤ x1^2+x2^2+x3^2)
    (h4 : y1^2+y2^2+y3^2+y4^2 ≤
      x1^2+x2^2+x3^2+x4^2) :
    y1^p+y2^p+y3^p+y4^p ≤ x1^p+x2^p+x3^p+x4^p := by
  let w1 := (p:ℝ)*y1^(p-2)
  let w2 := (p:ℝ)*y2^(p-2)
  let w3 := (p:ℝ)*y3^(p-2)
  let w4 := (p:ℝ)*y4^(p-2)
  have hw12 : 0 ≤ w1-w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2-w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw34 : 0 ≤ w3-w4 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy4 hy34 _) (Nat.cast_nonneg p))
  have hw4 : 0 ≤ w4 := by dsimp [w4]; positivity
  have hs : 0 ≤ w1*(x1^2-y1^2)+w2*(x2^2-y2^2) +
      w3*(x3^2-y3^2)+w4*(x4^2-y4^2) := by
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

theorem three_weighted_power_le_of_fourth_prefix (p:ℕ) (hp : 4 ≤ p)
    (a b c x1 x2 x3 y1 y2 y3 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2)
    (h1 : 0 ≤ a*(x1^4-y1^4))
    (h2 : 0 ≤ a*(x1^4-y1^4)+b*(x2^4-y2^4))
    (h3 : 0 ≤ a*(x1^4-y1^4)+b*(x2^4-y2^4)+c*(x3^4-y3^4)) :
    a*y1^p+b*y2^p+c*y3^p ≤
      a*x1^p+b*x2^p+c*x3^p := by
  let w1 := (p:ℝ)*y1^(p-4)
  let w2 := (p:ℝ)*y2^(p-4)
  let w3 := (p:ℝ)*y3^(p-4)
  have hw12 : 0 ≤ w1-w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2-w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw3 : 0 ≤ w3 := by dsimp [w3]; positivity
  have hs : 0 ≤ w1*(a*(x1^4-y1^4))+w2*(b*(x2^4-y2^4)) +
      w3*(c*(x3^4-y3^4)) := by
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

private def ringHigh (r u v : ℝ) : ℝ := (r+1)^2*u/(r*(v+1))

private def ringLow (r u v : ℝ) : ℝ := (r+1)^2*v/(r*(u+1))

private def pairRatio (u v : ℝ) : ℝ := u^2/(v+1)^2+v^2/(u+1)^2

theorem pairRatio_imbalance_lower (r w t : ℝ) (hr : 1 ≤ r)
    (hw : r/2 ≤ w) (hwr : w ≤ r) (ht : 0 ≤ t) (htr : t ≤ r-w) :
    2*(2*r+1)*t^2 ≤
      (r+1)^4*(pairRatio (w+t) (w-t)-2*w^2/(w+1)^2) := by
  have hr0 : 0 ≤ r := by linarith
  have hw0 : 0 ≤ w := by linarith
  have htw : t ≤ w := by linarith
  let a : ℝ := w+1
  let C : ℝ := 2*w+1
  let D : ℝ := a^2*(a^2-t^2)^2
  let N : ℝ := 2*C*t^2*(a^2*(4*w+1)+t^2)
  have ha : 0 < a := by dsimp [a]; linarith
  have hma : 0 < w-t+1 := by linarith
  have hpa : 0 < w+t+1 := by linarith
  have hat : 0 < a^2-t^2 := by dsimp [a]; nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hDfactor : D = (w+1)^2*(w-t+1)^2*(w+t+1)^2 := by
    dsimp [D, a]
    ring
  have hid :
      pairRatio (w+t) (w-t)-2*w^2/(w+1)^2 = N/D := by
    rw [hDfactor]
    dsimp [pairRatio, N, a, C]
    field_simp [ne_of_gt (show 0 < w+1 by linarith), ne_of_gt hma, ne_of_gt hpa]
    ring
  have hsq : (a^2-t^2)^2 ≤ a^4 := by
    have h := pow_le_pow_left₀ hat.le
      (show a^2-t^2 ≤ a^2 by nlinarith [sq_nonneg t]) 2
    nlinarith only [h]
  have haA : a ≤ r+1 := by dsimp [a]; linarith
  have hp4 : a^4 ≤ (r+1)^4 := pow_le_pow_left₀ ha.le haA 4
  have hDbound : D ≤ (r+1)^4*a^2 := by
    calc
      D ≤ a^2*a^4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
      _ ≤ a^2*(r+1)^4 := mul_le_mul_of_nonneg_left hp4 (sq_nonneg a)
      _ = _ := by ring
  have hcoef : 2*r+1 ≤ C*(4*w+1) := by
    dsimp [C]
    nlinarith
  have hm : (2*r+1)*D ≤
      (C*(4*w+1))*((r+1)^4*a^2) :=
    mul_le_mul hcoef hDbound hD.le (by dsimp [C]; positivity)
  have hND : 2*(2*r+1)*t^2*D ≤ (r+1)^4*N := by
    calc
      _ = (2*t^2)*((2*r+1)*D) := by ring
      _ ≤ (2*t^2) *
          ((C*(4*w+1))*((r+1)^4*a^2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (r+1)^4*(2*C*t^2*(a^2*(4*w+1))) := by ring
      _ ≤ (r+1)^4*N := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg t)) (by dsimp [C]; positivity)
  rw [hid, ← mul_div_assoc]
  exact (le_div_iff₀ hD).2 hND

theorem balanced_low_polynomial_nonneg (r w : ℝ) (hr : 1 ≤ r)
    (hw : 2*r/3 ≤ w) (hwr : w ≤ r) :
    0 ≤ (r+1)^4*w^2-r^4*(w+1)^2 -
      (2*r+1)*w^2*(w+1)^2 := by
  let z : ℝ := w-2*r/3
  let G : ℝ := (2*r+1)*w^3+(2*r^2+5*r+2)*w^2 -
    (2*r^3+r^2)*w-r^3
  have hr0 : 0 ≤ r := by linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hGid : G =
      (2*r+1)*z^3+(6*r^2+7*r+2)*z^2 +
      (10*r^3/3+7*r^2+8*r/3)*z +
      4*r^4/27+23*r^3/27+8*r^2/9 := by
    dsimp [G, z]
    ring
  have hG : 0 ≤ G := by rw [hGid]; positivity
  have h := mul_nonneg (sub_nonneg.mpr hwr) hG
  convert h using 1 <;> first | (dsimp only [G]; ring) | ring | rfl

theorem low_ring_total_sq (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r) (hlo : 4*r/3 ≤ u+v) :
    2*r^2+((r+1)*u/r)^2+((r+1)*v/r)^2 ≤
      ringHigh r u v^2+ringLow r u v^2+u^2+v^2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  let w : ℝ := (u+v)/2
  let t : ℝ := (u-v)/2
  have hw : 2*r/3 ≤ w := by dsimp [w]; linarith
  have hwr : w ≤ r := by dsimp [w]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htr : t ≤ r-w := by dsimp [t, w]; linarith
  have he1 : w+t = u := by dsimp [w, t]; ring
  have he2 : w-t = v := by dsimp [w, t]; ring
  have hw0 : 0 < w+1 := by linarith
  have hi := pairRatio_imbalance_lower r w t hr (by linarith) hwr ht htr
  rw [he1, he2] at hi
  have hb := balanced_low_polynomial_nonneg r w hr hw hwr
  have hb' : 0 ≤ (r+1)^4*(2*w^2/(w+1)^2) -
      2*r^4-2*(2*r+1)*w^2 := by
    have hid :
        (r+1)^4*(2*w^2/(w+1)^2) -
            2*r^4-2*(2*r+1)*w^2 =
          2*((r+1)^4*w^2-r^4*(w+1)^2 -
            (2*r+1)*w^2*(w+1)^2)/(w+1)^2 := by
      field_simp [ne_of_gt hw0]
    rw [hid]
    exact div_nonneg (by positivity) (sq_nonneg _)
  have huv : u^2+v^2 = 2*w^2+2*t^2 := by
    dsimp [w, t]
    ring
  have hF : 0 ≤ (r+1)^4*pairRatio u v-2*r^4 -
      (2*r+1)*(u^2+v^2) := by
    rw [huv]
    nlinarith only [hi, hb']
  have hgap :
      (ringHigh r u v^2+ringLow r u v^2+u^2+v^2 -
        (2*r^2+((r+1)*u/r)^2+((r+1)*v/r)^2))*r^2 =
      (r+1)^4*pairRatio u v-2*r^4 -
        (2*r+1)*(u^2+v^2) := by
    dsimp [ringHigh, ringLow, pairRatio]
    field_simp [ne_of_gt hr0, ne_of_gt (show 0 < u+1 by linarith),
      ne_of_gt (show 0 < v+1 by linarith)]
    ring
  rw [← hgap] at hF
  have h := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr0)).mp hF
  exact sub_nonneg.mp h

theorem low_ring_main_sum (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (_hur : u ≤ r) (hlo : r ≤ u+v) :
    2*r ≤ ringHigh r u v+ringLow r u v := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hu1 : 0 < u+1 := by linarith
  have hv1 : 0 < v+1 := by linarith
  have huv1 : 0 < u+v+2 := by linarith
  have hrat : 2*(u+v)/(u+v+2) ≤ u/(v+1)+v/(u+1) := by
    apply (div_le_iff₀ huv1).2
    have hid : (u/(v+1)+v/(u+1))*(u+v+2)-2*(u+v) =
        (u-v)^2*(u+v+1)/((u+1)*(v+1)) := by
      field_simp [ne_of_gt hu1, ne_of_gt hv1]
      ring
    have hn : 0 ≤ (u-v)^2*(u+v+1)/((u+1)*(v+1)) := by positivity
    rw [← hid] at hn
    linarith
  have hscale : 2*r ≤ ((r+1)^2/r)*(2*(u+v)/(u+v+2)) := by
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hr0 huv1)).2
    nlinarith [mul_nonneg (show 0 ≤ 2*r+1 by linarith) (sub_nonneg.mpr hlo)]
  calc
    2*r ≤ ((r+1)^2/r)*(2*(u+v)/(u+v+2)) := hscale
    _ ≤ ((r+1)^2/r)*(u/(v+1)+v/(u+1)) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = ringHigh r u v+ringLow r u v := by
      dsimp [ringHigh, ringLow]
      field_simp [ne_of_gt hr0, ne_of_gt hu1, ne_of_gt hv1]

theorem low_ring_square_prefixes (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r-1) (hlo : 4*r/3 ≤ u+v) :
    r^2 ≤ ringHigh r u v^2 ∧
    r^2+r^2 ≤ ringHigh r u v^2+ringLow r u v^2 ∧
    r^2+r^2+((r+1)*u/r)^2 ≤
      ringHigh r u v^2+ringLow r u v^2+u^2 ∧
    r^2+r^2+((r+1)*u/r)^2+((r+1)*v/r)^2 ≤
      ringHigh r u v^2+ringLow r u v^2+u^2+v^2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hsum := low_ring_main_sum r u v hr hv hvu (by linarith) (by linarith)
  have hXY : ringLow r u v ≤ ringHigh r u v := by
    dsimp [ringLow, ringHigh]
    apply (div_le_div_iff₀ (mul_pos hr0 (by linarith))
      (mul_pos hr0 (by linarith))).2
    have hbase : v*(v+1) ≤ u*(u+1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u+v+1 by linarith)]
    have hm := mul_le_mul_of_nonneg_left hbase
      (show 0 ≤ (r+1)^2*r by positivity)
    convert hm using 1 <;> ring
  have hX : r ≤ ringHigh r u v := by linarith
  have h1 : r^2 ≤ ringHigh r u v^2 :=
    pow_le_pow_left₀ hr0.le hX 2
  have h2 : r^2+r^2 ≤ ringHigh r u v^2+ringLow r u v^2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2*r by linarith) hsum 2
    nlinarith [sq_nonneg (ringHigh r u v-ringLow r u v)]
  have htotal := low_ring_total_sq r u v hr hv hvu (by linarith) hlo
  have hsmall : v^2 ≤ ((r+1)*v/r)^2 := by
    apply pow_le_pow_left₀ hv _ 2
    apply (le_div_iff₀ hr0).2
    nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · nlinarith only [htotal, hsmall]
  · nlinarith only [htotal]

theorem low_ring_power_sum (p:ℕ) (hp : 2 ≤ p) (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r-1) (hlo : 4*r/3 ≤ u+v) :
    r^p+r^p+((r+1)*u/r)^p+((r+1)*v/r)^p ≤
      ringHigh r u v^p+ringLow r u v^p+u^p+v^p := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  obtain ⟨h1, h2, h3, h4⟩ := low_ring_square_prefixes r u v hr hv hvu hur hlo
  apply four_power_sum_le_of_sq_prefix p hp
    (ringHigh r u v) (ringLow r u v) u v
    r r ((r+1)*u/r) ((r+1)*v/r)
    (by dsimp [ringHigh]; positivity) (by dsimp [ringLow]; positivity) hu0 hv
    hr0.le hr0.le (by positivity) (by positivity) le_rfl ?_ ?_ h1 h2 h3 h4
  · apply (div_le_iff₀ hr0).2
    nlinarith [mul_nonneg (show 0 ≤ r+1 by linarith)
      (show 0 ≤ r-1-u by linarith)]
  · exact (div_le_div_iff_of_pos_right hr0).2
      (mul_le_mul_of_nonneg_left hvu (by linarith))

private def boundaryRingHigh (r v : ℝ) : ℝ := (r+1)^2/(v+1)

private def boundaryRingMid (r v : ℝ) : ℝ := (r+1)*v/r

theorem boundary_ring_square_prefixes (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r-1) :
    (r+1)^2 ≤ boundaryRingHigh r v^2 ∧
    (r+1)^2+r^2 ≤ boundaryRingHigh r v^2+r^2 ∧
    (r+1)^2+r^2+r^2 ≤
      boundaryRingHigh r v^2+r^2+boundaryRingMid r v^2 ∧
    (r+1)^2+r^2+r^2+boundaryRingMid r v^2 ≤
      boundaryRingHigh r v^2+r^2+boundaryRingMid r v^2+v^2 := by
  have hr0 : 0 < r := by linarith
  have hv1 : 0 < v+1 := by linarith
  have hX : r+1 ≤ boundaryRingHigh r v := by
    dsimp [boundaryRingHigh]
    apply (le_div_iff₀ hv1).2
    nlinarith [mul_nonneg (show 0 ≤ r+1 by linarith) (show 0 ≤ r-v by linarith)]
  have hY : v ≤ boundaryRingMid r v := by
    dsimp [boundaryRingMid]
    apply (le_div_iff₀ hr0).2
    nlinarith
  have hYsq : v^2 ≤ boundaryRingMid r v^2 := pow_le_pow_left₀ hv hY 2
  have hpow : (v+1)^2 ≤ (r+1)^2 :=
    pow_le_pow_left₀ hv1.le (by linarith) 2
  have hratio : 1 ≤ (r+1)^2/(v+1)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv1)).2
    simpa only [one_mul] using hpow
  have hbracket : 0 ≤ (r+1)^2*(r+v+2)/(v+1)^2-(r+v) := by
    have h := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ r+v+2 by linarith)
    rw [show (r+1)^2*(r+v+2)/(v+1)^2 =
      ((r+1)^2/(v+1)^2)*(r+v+2) by ring]
    nlinarith only [h]
  have htotal : (r+1)^2+r^2 ≤ boundaryRingHigh r v^2+v^2 := by
    have h := mul_nonneg (show 0 ≤ r-v by linarith) hbracket
    have hid : boundaryRingHigh r v^2+v^2-(r+1)^2-r^2 =
        (r-v)*((r+1)^2*(r+v+2)/(v+1)^2-(r+v)) := by
      dsimp [boundaryRingHigh]
      field_simp [ne_of_gt hv1]
      ring
    rw [← hid] at h
    linarith only [h]
  have h1 : (r+1)^2 ≤ boundaryRingHigh r v^2 :=
    pow_le_pow_left₀ (by linarith) hX 2
  refine ⟨h1, add_le_add h1 le_rfl, ?_, ?_⟩
  · nlinarith only [htotal, hYsq]
  · nlinarith only [htotal]

theorem boundary_ring_power_sum (p:ℕ) (hp : 2 ≤ p) (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r-1) :
    (r+1)^p+r^p+r^p+boundaryRingMid r v^p ≤
      boundaryRingHigh r v^p+r^p+boundaryRingMid r v^p+v^p := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := boundary_ring_square_prefixes r v hr hv hvr
  apply four_power_sum_le_of_sq_prefix p hp
    (boundaryRingHigh r v) r (boundaryRingMid r v) v
    (r+1) r r (boundaryRingMid r v)
    (by dsimp [boundaryRingHigh]; positivity) hr0.le
    (by dsimp [boundaryRingMid]; positivity) hv
    (by linarith) hr0.le hr0.le (by dsimp [boundaryRingMid]; positivity)
    (by linarith) le_rfl ?_ h1 h2 h3 h4
  dsimp [boundaryRingMid]
  apply (div_le_iff₀ hr0).2
  nlinarith [mul_nonneg (show 0 ≤ r+1 by linarith) (show 0 ≤ r-1-v by linarith)]

theorem ringHigh_boundary (r v : ℝ) (hr : 1 ≤ r) (hv : 0 ≤ v) :
    ringHigh r r v = boundaryRingHigh r v := by
  dsimp [ringHigh, boundaryRingHigh]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < v+1 by linarith)]

theorem ringLow_boundary (r v : ℝ) (hr : 1 ≤ r) (_hv : 0 ≤ v) :
    ringLow r r v = boundaryRingMid r v := by
  dsimp [ringLow, boundaryRingMid]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < r+1 by linarith)]

end GPAlpha.GlasbyA

end

end

section

namespace GPAlpha.GlasbyA

open scoped BigOperators

theorem low_choose_up (r i : ℕ) :
    ((r:ℝ)+1-i)*((r+1).choose i : ℝ) =
      ((r:ℝ)+1)*(r.choose i : ℝ) := by
  have h := high_choose_down (r+1) i (by omega)
  simpa using h.symm

theorem low_pairC_mul (r i j : ℕ) (hr : 1 ≤ r) :
    (r:ℝ)*highPairC r i j = ((r:ℝ)-j)*highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ)*((r:ℝ)*((r-1).choose j : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr]; ring

theorem low_pairA_mul (r i j : ℕ) :
    ((r:ℝ)+1-i)*highPairA r i j = ((r:ℝ)+1)*highPairC r i j := by
  unfold highPairA highPairC
  calc
    _ = (((r:ℝ)+1-i)*((r+1).choose i : ℝ)) *
        ((r-1).choose j : ℝ) := by ring
    _ = _ := by rw [low_choose_up]; ring

theorem low_pairC_eq (r i j : ℕ) (hr : 1 ≤ r) :
    highPairC r i j = ((r:ℝ)-j)*highPairB r i j/r := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply (eq_div_iff hr0.ne').2
  calc
    _ = (r:ℝ)*highPairC r i j := by ring
    _ = _ := low_pairC_mul r i j hr

theorem low_pairA_eq (r i j : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    highPairA r i j = ((r:ℝ)+1)*((r:ℝ)-j)*highPairB r i j /
      ((r:ℝ)*((r:ℝ)+1-i)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hden : 0 < (r:ℝ)*((r:ℝ)+1-i) :=
    mul_pos hr0 (by linarith)
  apply (eq_div_iff hden.ne').2
  calc
    _ = (r:ℝ)*(((r:ℝ)+1-i)*highPairA r i j) := by ring
    _ = (r:ℝ)*(((r:ℝ)+1)*highPairC r i j) := by rw [low_pairA_mul]
    _ = ((r:ℝ)+1)*((r:ℝ)*highPairC r i j) := by ring
    _ = _ := by rw [low_pairC_mul r i j hr]; ring

private theorem low_pair_power_ordered (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hij : i ≤ j) (hlo : 3*(i+j) ≤ 2*r) :
    (r:ℝ)^p*(highPairB r i j^p+highPairB r j i^p) +
      (((r:ℝ)+1)^p-(r:ℝ)^p) *
        (highPairC r i j^p+highPairC r j i^p) ≤
      ((r:ℝ)+1)^p*(highPairA r i j^p+highPairA r j i^p) := by
  by_cases hk0 : i+j = 0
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
  let U : ℝ := R-i
  let V : ℝ := R-j
  let b : ℝ := highPairB r i j
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hR0 : 0 < R := by linarith
  have hiR : (i:ℝ) ≤ R := by dsimp [R]; exact_mod_cast hi
  have hjR : (j:ℝ) ≤ R := by dsimp [R]; exact_mod_cast hj
  have hijR : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hUV : 4*R/3 ≤ U+V := by
    have h : (3:ℝ)*((i:ℝ)+j) ≤ 2*R := by dsimp [R]; exact_mod_cast hlo
    dsimp [U, V]
    linarith
  have hV : 0 ≤ V := by dsimp [V]; linarith
  have hVU : V ≤ U := by dsimp [U, V]; linarith
  have hUi : 0 < (r:ℝ)+1-i := by dsimp [R] at hiR; linarith
  have hVj : 0 < (r:ℝ)+1-j := by dsimp [R] at hjR; linarith
  have hswap : highPairB r j i = b := by dsimp [b, highPairB]; ring
  have hnorm :
      R^p+R^p+((R+1)*U/R)^p+((R+1)*V/R)^p ≤
        ringHigh R U V^p+ringLow R U V^p+U^p+V^p := by
    by_cases hi0 : i = 0
    · have hj1 : 1 ≤ j := by omega
      have hj1R : (1:ℝ) ≤ j := by exact_mod_cast hj1
      have hU : U = R := by simp [U, hi0]
      have hVr : V ≤ R-1 := by dsimp [V]; linarith
      have h := boundary_ring_power_sum p hp R V hR hV hVr
      have hcancel : (R+1)*R/R = R+1 := by field_simp [ne_of_gt hR0]
      rw [hU, ringHigh_boundary R V hR hV, ringLow_boundary R V hR hV, hcancel]
      convert h using 1 <;> dsimp [boundaryRingMid] <;> ring
    · have hi1 : 1 ≤ i := by omega
      have hi1R : (1:ℝ) ≤ i := by exact_mod_cast hi1
      exact low_ring_power_sum p hp R U V hR hV hVU (by dsimp [U]; linarith) hUV
  have hA : (R+1)*highPairA r i j = ringLow R U V*b := by
    rw [low_pairA_eq r i j hr hi]
    dsimp [ringLow, R, U, V, b]
    have hUiN : (1:ℝ)+r-i ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0:ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hUi, hUiN]
    ring_nf
    field_simp [hUiN]
    ring
  have hAr : (R+1)*highPairA r j i = ringHigh R U V*b := by
    rw [low_pairA_eq r j i hr hj, hswap]
    dsimp [ringHigh, R, U, V, b]
    have hVjN : (1:ℝ)+r-j ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0:ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hVj, hVjN]
    ring_nf
    field_simp [hVjN]
    ring
  have hC : R*highPairC r i j = V*b := by
    simpa only [R, V, b] using low_pairC_mul r i j hr
  have hCr : R*highPairC r j i = U*b := by
    have h := low_pairC_mul r j i hr
    rw [hswap] at h
    exact h
  have hCa : (R+1)*highPairC r i j = ((R+1)*V/R)*b := by
    rw [low_pairC_eq r i j hr]
    dsimp [R, V, b]
    ring
  have hCar : (R+1)*highPairC r j i = ((R+1)*U/R)*b := by
    rw [low_pairC_eq r j i hr, hswap]
    dsimp [R, U, b]
    ring
  have hm := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (highPairB_nonneg r i j) p)
  have hscaled :
      (R*highPairB r i j)^p+(R*highPairB r j i)^p +
        ((R+1)*highPairC r i j)^p+((R+1)*highPairC r j i)^p ≤
      ((R+1)*highPairA r i j)^p+((R+1)*highPairA r j i)^p +
        (R*highPairC r i j)^p+(R*highPairC r j i)^p := by
    rw [hswap, hCa, hCar, hA, hAr, hC, hCr]
    simp only [mul_pow] at *
    nlinarith only [hm]
  simp only [mul_pow] at hscaled
  nlinarith only [hscaled]

theorem low_pair_power (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hlo : 3*(i+j) ≤ 2*r) :
    (r:ℝ)^p*(highPairB r i j^p+highPairB r j i^p) +
      (((r:ℝ)+1)^p-(r:ℝ)^p) *
        (highPairC r i j^p+highPairC r j i^p) ≤
      ((r:ℝ)+1)^p*(highPairA r i j^p+highPairA r j i^p) := by
  rcases le_total i j with hij | hji
  · exact low_pair_power_ordered r i j p hr hp hij hlo
  · have h := low_pair_power_ordered r j i p hr hp hji (by omega)
    convert h using 1 <;> ring

theorem low_coefficient_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hk : 3*k ≤ 2*r) :
    (r:ℝ)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p) +
      (((r:ℝ)+1)^p-(r:ℝ)^p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ((r:ℝ)+1)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p) := by
  have hs := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k) (fun q hq =>
    low_pair_power r q.1 q.2 p hr hp (by
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega))
  have hAswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.2 q.1^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairA r q.1 q.2^p))
  have hBswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.2 q.1^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairB r q.1 q.2^p))
  have hCswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.2 q.1^p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairC r q.1 q.2^p))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    hAswap, hBswap, hCswap] at hs
  nlinarith only [hs]

theorem low_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r)
    (hlow : 3*k ≤ 2*r) (hp : 2 ≤ p) :
    (r:ℝ)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p) +
      (((r:ℝ)+1)^p-(r:ℝ)^p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ((r:ℝ)+1)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p) :=
  low_coefficient_power_sum r k p hr hp hlow

end GPAlpha.GlasbyA

end

section

namespace GPAlpha.GlasbyA

theorem two_weight_power_le (p:ℕ) (hp : 1 ≤ p)
    (w1 w2 α x y : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) (hsum : w1+w2 = α) :
    (w1*x+w2*y)^p ≤
      α^(p-1)*(w1*x^p+w2*y^p) := by
  let z : ℝ := (w1*x+w2*y)/α
  have hz : 0 ≤ z :=
    div_nonneg (add_nonneg (mul_nonneg hw1 hx) (mul_nonneg hw2 hy)) hα.le
  have hmean : α*z = w1*x+w2*y := by
    dsimp [z]
    field_simp [hα.ne']
  have hbalance : w1*(x-z)+w2*(y-z) = 0 := by
    rw [← hsum] at hmean
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp x z hx hz) hw1
  have h2 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp y z hy hz) hw2
  have htangent :
      w1*((p:ℝ)*z^(p-1)*(x-z)) +
        w2*((p:ℝ)*z^(p-1)*(y-z)) = 0 := by
    calc
      _ = (p:ℝ)*z^(p-1) *
          (w1*(x-z)+w2*(y-z)) := by ring
      _ = 0 := by rw [hbalance]; ring
  have hmoment : α*z^p ≤ w1*x^p+w2*y^p := by
    rw [← hsum]
    nlinarith only [h1, h2, htangent]
  have hexp : α^(p-1)*α = α^p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  calc
    (w1*x+w2*y)^p = (α*z)^p := by rw [hmean]
    _ = α^p*z^p := by rw [mul_pow]
    _ = α^(p-1)*(α*z^p) := by rw [← mul_assoc, hexp]
    _ ≤ α^(p-1)*(w1*x^p+w2*y^p) :=
      mul_le_mul_of_nonneg_left hmoment (pow_nonneg hα.le (p-1))

end GPAlpha.GlasbyA

end

section

noncomputable section

namespace GPAlpha.GlasbyA

private def highAlpha (r:ℕ) : ℝ := 1-1/((r:ℝ)+1)^2
private def highBeta (r:ℕ) : ℝ := (r:ℝ)/((r:ℝ)+1)
private def highT (r i : ℕ) : ℝ :=
  (r:ℝ)*((r:ℝ)+1-i)/((r:ℝ)+1)^2
private def highS (r i : ℕ) : ℝ :=
  (r:ℝ)*((i:ℝ)+1)/((r:ℝ)+1)^2

theorem highAlpha_pos (r:ℕ) (hr : 1 ≤ r) : 0 < highAlpha r := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  have heq : highAlpha r = (r:ℝ)*((r:ℝ)+2)/((r:ℝ)+1)^2 := by
    unfold highAlpha
    field_simp [hn]
    ring
  rw [heq]
  positivity

theorem highAlpha_le_one (r:ℕ) : highAlpha r ≤ 1 := by
  unfold highAlpha
  have h : 0 ≤ 1/((r:ℝ)+1)^2 := by positivity
  linarith

theorem highBeta_nonneg (r:ℕ) : 0 ≤ highBeta r := by
  unfold highBeta
  positivity

theorem highBeta_le_one (r:ℕ) : highBeta r ≤ 1 := by
  unfold highBeta
  apply (div_le_one (by positivity)).2
  linarith

theorem highT_nonneg (r i : ℕ) (hi : i ≤ r) : 0 ≤ highT r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold highT
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (sq_nonneg _)

theorem highS_nonneg (r i : ℕ) : 0 ≤ highS r i := by
  unfold highS
  positivity

theorem high_row_mass (r i : ℕ) : highT r i+highS r i = highAlpha r := by
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  unfold highT highS highAlpha
  field_simp [hn]
  ring

theorem high_first_column (r:ℕ) : highT r 0 = highBeta r := by
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  unfold highT highBeta
  norm_num only [Nat.cast_zero, sub_zero]
  field_simp [hn]

theorem high_last_column (r:ℕ) : highS r r = highBeta r := by
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  unfold highS highBeta
  field_simp [hn]

theorem high_inner_column (r i : ℕ) : highT r (i+1)+highS r i = highBeta r := by
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  unfold highT highS highBeta
  push_cast
  field_simp [hn]
  ring

theorem high_band_raw_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    ((r:ℝ)+1-i)*highA r k i+((i:ℝ)+1)*highA r k (i+1) =
      ((r:ℝ)+1)*highB r k i := by
  have hin : i ≤ r+1 := hi.trans (Nat.le_succ r)
  have hup : ((r:ℝ)+1-i)*((r+1).choose i : ℝ) =
      ((r:ℝ)+1)*(r.choose i : ℝ) := by
    have h : (r.choose i : ℝ)*((r:ℝ)+1) =
        ((r+1).choose i : ℝ)*((r:ℝ)+1-i) := by
      exact_mod_cast Nat.choose_mul_succ_eq r i
    nlinarith only [h]
  have hright : ((i:ℝ)+1)*((r+1).choose (i+1) : ℝ) =
      ((r:ℝ)+1)*(r.choose i : ℝ) := by
    have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq r i)
    push_cast at h
    nlinarith only [h]
  by_cases hik : i ≤ k
  · by_cases hik1 : i+1 ≤ k
    · have hidx : k-(i+1)+1 = k-i := by omega
      have hnat := Nat.choose_succ_succ' (r-1) (k-(i+1))
      rw [Nat.sub_add_cancel hr, hidx] at hnat
      have hpas : (r.choose (k-i) : ℝ) =
          ((r-1).choose (k-i) : ℝ)+(r-1).choose (k-(i+1)) := by
        exact_mod_cast hnat.trans (Nat.add_comm _ _)
      simp only [highA, highB, binomialConvolutionAt, hik, hik1, ↓reduceIte]
      calc
        _ = (((r:ℝ)+1-i)*((r+1).choose i : ℝ)) *
              ((r-1).choose (k-i) : ℝ) +
            (((i:ℝ)+1)*((r+1).choose (i+1) : ℝ)) *
              ((r-1).choose (k-(i+1)) : ℝ) := by ring
        _ = _ := by rw [hup, hright, hpas]; ring
    · have hki : k = i := by omega
      subst k
      simpa [highA, highB, binomialConvolutionAt] using hup
  · have hik1 : ¬i+1 ≤ k := by omega
    simp [highA, highB, binomialConvolutionAt, hik, hik1]

theorem high_band_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    (r:ℝ)*highB r k i =
      highT r i*(((r:ℝ)+1)*highA r k i) +
        highS r i*(((r:ℝ)+1)*highA r k (i+1)) := by
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  have hraw := high_band_raw_identity r k i hr hi
  calc
    _ = (r:ℝ)/((r:ℝ)+1)*(((r:ℝ)+1)*highB r k i) := by
      field_simp [hn]
    _ = (r:ℝ)/((r:ℝ)+1) *
        (((r:ℝ)+1-i)*highA r k i+((i:ℝ)+1)*highA r k (i+1)) := by
      rw [hraw]
    _ = _ := by
      unfold highT highS
      field_simp [hn]

theorem high_band_sum (r:ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (r+1), (highT r i*f i+highS r i*f (i+1))) =
      highBeta r*(∑ i ∈ Finset.range (r+2), f i) := by
  have hinner :
      (∑ i ∈ Finset.range r, highT r (i+1)*f (i+1)) +
        (∑ i ∈ Finset.range r, highS r i*f (i+1)) =
      highBeta r*(∑ i ∈ Finset.range r, f (i+1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← add_mul, high_inner_column]
  calc
    _ =
        ((∑ i ∈ Finset.range r, highT r (i+1)*f (i+1)) +
          (∑ i ∈ Finset.range r, highS r i*f (i+1))) +
        highT r 0*f 0+highS r r*f (r+1) := by
      rw [Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun i => highT r i*f i) r,
        Finset.sum_range_succ (fun i => highS r i*f (i+1)) r]
      ring
    _ = highBeta r*(∑ i ∈ Finset.range r, f (i+1)) +
        highBeta r*f 0+highBeta r*f (r+1) := by
      rw [hinner, high_first_column, high_last_column]
    _ = _ := by
      rw [Finset.sum_range_succ f (r+1), Finset.sum_range_succ' f r]
      ring

theorem high_array_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r:ℝ)^p*(∑ i ∈ Finset.range (r+1), highB r k i^p) ≤
      highAlpha r^(p-1)*highBeta r*((r:ℝ)+1)^p *
        (∑ i ∈ Finset.range (r+2), highA r k i^p) := by
  have hrow (i:ℕ) (hi : i ∈ Finset.range (r+1)) :
      ((r:ℝ)*highB r k i)^p ≤ highAlpha r^(p-1) *
        (highT r i*(((r:ℝ)+1)*highA r k i)^p +
          highS r i*(((r:ℝ)+1)*highA r k (i+1))^p) := by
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
  have hleft : (∑ i ∈ Finset.range (r+1), ((r:ℝ)*highB r k i)^p) =
      (r:ℝ)^p*(∑ i ∈ Finset.range (r+1), highB r k i^p) := by
    simp only [mul_pow, ← Finset.mul_sum]
  have hright :
      (∑ i ∈ Finset.range (r+1), highAlpha r^(p-1) *
        (highT r i*(((r:ℝ)+1)*highA r k i)^p +
          highS r i*(((r:ℝ)+1)*highA r k (i+1))^p)) =
      highAlpha r^(p-1)*highBeta r*((r:ℝ)+1)^p *
        (∑ i ∈ Finset.range (r+2), highA r k i^p) := by
    rw [← Finset.mul_sum, high_band_sum r (fun i => (((r:ℝ)+1)*highA r k i)^p)]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [hleft, hright] at hsum
  exact hsum

theorem high_binomial_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r:ℝ)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p) ≤
      highAlpha r^(p-1)*highBeta r*((r:ℝ)+1)^p *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p) := by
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
  ((r:ℝ)+1)/((r:ℝ)+1-(k:ℝ)/2)

private def highEtaSlope (r k : ℕ) : ℝ :=
  ((r:ℝ)+1)/((r:ℝ)+1-(k:ℝ)/2)^2

theorem highEta_den_pos (r k : ℕ) (hk : k ≤ 2*r) :
    0 < (r:ℝ)+1-(k:ℝ)/2 := by
  have hk' : (k:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hk
  linarith

theorem highEta_nonneg (r k : ℕ) (hk : k ≤ 2*r) : 0 ≤ highEta r k :=
  (div_pos (by positivity) (highEta_den_pos r k hk)).le

theorem highEtaSlope_nonneg (r k : ℕ) : 0 ≤ highEtaSlope r k := by
  unfold highEtaSlope
  positivity

theorem highEta_lower (r k : ℕ) (hk : k ≤ 2*r) (hhigh : 2*r ≤ 3*k) :
    3*((r:ℝ)+1)/(2*((r:ℝ)+1)+1) ≤ highEta r k := by
  have hden := highEta_den_pos r k hk
  have hhigh' : 2*(r:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hhigh
  have hn : 0 ≤ (r:ℝ)+1 := by positivity
  have hbase : 3*((r:ℝ)+1-(k:ℝ)/2) ≤ 2*((r:ℝ)+1)+1 := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hbase hn
  unfold highEta
  apply (div_le_div_iff₀ (by positivity) hden).2
  nlinarith only [hm]

theorem highPairA_C_identity (r i j : ℕ) (hi : i ≤ r) :
    ((r:ℝ)+1-i)*highPairA r i j = ((r:ℝ)+1)*highPairC r i j := by
  have hin : i ≤ r+1 := hi.trans (Nat.le_succ r)
  have hreal : (r.choose i : ℝ)*((r:ℝ)+1) =
      ((r+1).choose i : ℝ)*((r:ℝ)+1-i) := by
    exact_mod_cast Nat.choose_mul_succ_eq r i
  have hm := congrArg (fun z : ℝ => z*((r-1).choose j : ℝ)) hreal
  unfold highPairA highPairC
  nlinarith only [hm]

private theorem high_reciprocal_tangent (n t i : ℝ) (hn : 0 ≤ n) (hden : n-t ≠ 0) :
    (n-i)*(n/(n-t)+n/(n-t)^2*(i-t)) ≤ n := by
  have hid : n-(n-i)*(n/(n-t)+n/(n-t)^2*(i-t)) =
      n*(i-t)^2/(n-t)^2 := by
    field_simp [hden]
    ring
  have hpos : 0 ≤ n*(i-t)^2/(n-t)^2 := by positivity
  rw [← hid] at hpos
  linarith

theorem highPairA_C_tangent (r k i j : ℕ) (hk : k ≤ 2*r) (hi : i ≤ r) :
    (highEta r k+highEtaSlope r k*((i:ℝ)-(k:ℝ)/2))*highPairC r i j ≤
      highPairA r i j := by
  have hden := highEta_den_pos r k hk
  have hni : 0 < (r:ℝ)+1-i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    linarith
  have hs := high_reciprocal_tangent ((r:ℝ)+1) ((k:ℝ)/2) i
    (by positivity) hden.ne'
  have hm := mul_le_mul_of_nonneg_right hs (highPairC_nonneg r i j)
  have heq := highPairA_C_identity r i j hi
  apply (mul_le_mul_iff_right₀ hni).mp
  unfold highEta highEtaSlope
  nlinarith only [hm, heq]

theorem highPairA_C_weighted_tangent (r k i j p : ℕ) (hk : k ≤ 2*r) (hp : 1 ≤ p) :
    (highEta r k+highEtaSlope r k*((i:ℝ)-(k:ℝ)/2))*highPairC r i j^p ≤
      highPairA r i j*highPairC r i j^(p-1) := by
  have hp0 : p ≠ 0 := by omega
  by_cases hi : i ≤ r
  · have h := mul_le_mul_of_nonneg_right (highPairA_C_tangent r k i j hk hi)
      (pow_nonneg (highPairC_nonneg r i j) (p-1))
    have hpow : highPairC r i j*highPairC r i j^(p-1) = highPairC r i j^p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    simpa only [mul_assoc, hpow] using h
  · have hc0 : highPairC r i j = 0 := by
      simp [highPairC, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    rw [hc0, zero_pow hp0, mul_zero]
    exact mul_nonneg (highPairA_nonneg r i j) (pow_nonneg (by norm_num) _)

theorem high_mixed_sum_ge_eta (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2*r) (hp : 1 ≤ p) :
    highEta r k*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2*highPairC r q.1 q.2^(p-1) := by
  have hpoint := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k)
    (fun q _ => highPairA_C_weighted_tangent r k q.1 q.2 p hk hp)
  have hre :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        (highEta r k+highEtaSlope r k*((q.1 : ℝ)-(k:ℝ)/2)) *
          highPairC r q.1 q.2^p) =
      highEta r k*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) +
        highEtaSlope r k *
          ((∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ)*highPairC r q.1 q.2^p) -
            (k:ℝ)/2*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p)) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          (highEta r k*highPairC r q.1 q.2^p +
            highEtaSlope r k*((q.1 : ℝ)*highPairC r q.1 q.2^p -
              (k:ℝ)/2*highPairC r q.1 q.2^p)) := by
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
    (A C : ι → ℝ) (p:ℕ) (hp : 1 ≤ p) (η:ℝ) (hη : 0 ≤ η)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hmixed : η*(∑ i ∈ s, C i^p) ≤ ∑ i ∈ s, A i*C i^(p-1)) :
    η^p*(∑ i ∈ s, C i^p) ≤ ∑ i ∈ s, A i^p := by
  have ht (i : ι) (hi : i ∈ s) :
      (p:ℝ)*η^(p-1)*(A i*C i^(p-1)-η*C i^p) ≤
        A i^p-η^p*C i^p := by
    have h := pow_tangent_one p hp (A i) (η*C i) (hA i hi) (mul_nonneg hη (hC i hi))
    have hc : C i^p = C i^(p-1)*C i := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    calc
      _ = (p:ℝ)*(η*C i)^(p-1)*(A i-η*C i) := by
        rw [mul_pow, hc]
        ring
      _ ≤ _ := by simpa only [mul_pow] using h
  have hsum := Finset.sum_le_sum ht
  have hglobal :
      (p:ℝ)*η^(p-1) *
          ((∑ i ∈ s, A i*C i^(p-1))-η*(∑ i ∈ s, C i^p)) ≤
        (∑ i ∈ s, A i^p)-η^p*(∑ i ∈ s, C i^p) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum
  have hnonneg := mul_nonneg
    (show 0 ≤ (p:ℝ)*η^(p-1) by positivity) (sub_nonneg.mpr hmixed)
  linarith

theorem high_eta_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2*r) (hp : 1 ≤ p) :
    highEta r k^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p := by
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

private def highScalarA (n:ℝ) : ℝ := 3*n/(2*n+1)
private def highScalarBeta (n:ℝ) : ℝ := (n-1)/n
private def highScalarAlpha (n:ℝ) : ℝ := 1-1/n^2
private def highScalarGamma (n:ℝ) : ℝ := n/(n+1)

private theorem scalar_fourth_extension (p:ℕ) (hp : 4 ≤ p)
    (A b g t : ℝ) (hA : 1 ≤ A) (hb : 0 ≤ b) (_hb1 : b ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hbt : b ≤ t) (htA : t ≤ A)
    (hbase : 1+g*t^4 ≤ A^4+g*b^4) :
    1+g*t^p ≤ A^p+g*b^p := by
  have hA0 : 0 ≤ A := by linarith
  have ht0 : 0 ≤ t := hb.trans hbt
  have hA4 : 0 ≤ A^4-1 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hA 4
    norm_num at h
    linarith
  have hng : 0 ≤ 1-g := sub_nonneg.mpr hg1
  by_cases ht1 : t ≤ 1
  · have h1 : 0 ≤ g*(A^4-1^4) := by simpa using mul_nonneg hg hA4
    have h2 : 0 ≤ g*(A^4-1^4)+(1-g)*(A^4-1^4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g*(A^4-1^4)+(1-g)*(A^4-1^4) +
        g*(b^4-t^4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b 1 1 t hg hng hg hA0 hA0 hb (by norm_num) (by norm_num) ht0
      le_rfl ht1 h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]
  · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    have hAt4 : 0 ≤ A^4-t^4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ ht0 htA 4)
    have h1 : 0 ≤ g*(A^4-t^4) := mul_nonneg hg hAt4
    have h2 : 0 ≤ g*(A^4-t^4)+(1-g)*(A^4-1^4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g*(A^4-t^4)+(1-g)*(A^4-1^4) +
        g*(b^4-1^4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b t 1 1 hg hng hg hA0 hA0 hb ht0 (by norm_num) (by norm_num)
      h1t le_rfl h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]

theorem high_scalar_power (n:ℝ) (hn : 2 ≤ n) (p:ℕ) (hp : 2 ≤ p) :
    1-highScalarBeta n^p ≤
      (1-highScalarBeta n*highScalarAlpha n^(p-1))*highScalarA n^p := by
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
    have h : 1/n^2 ≤ (1:ℝ) := (div_le_iff₀ hnq).mpr (by nlinarith)
    linarith
  have ha1 : highScalarAlpha n ≤ 1 := by
    dsimp [highScalarAlpha]
    have h : 0 ≤ 1/n^2 := div_nonneg (by norm_num) hnq.le
    linarith
  have htA : highScalarA n*highScalarAlpha n ≤ highScalarA n := by
    simpa using mul_le_mul_of_nonneg_left ha1 hA0
  have hbt : highScalarBeta n ≤ highScalarA n*highScalarAlpha n := by
    have hid : highScalarA n*highScalarAlpha n-highScalarBeta n =
        (n-1)*(n+2)/(n*(2*n+1)) := by
      dsimp [highScalarA, highScalarAlpha, highScalarBeta]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnm1 : 0 ≤ n-1 := by linarith
    have hpos : 0 ≤ (n-1)*(n+2)/(n*(2*n+1)) := by positivity
    linarith
  have hbg : highScalarBeta n = highScalarGamma n*highScalarAlpha n := by
    dsimp [highScalarBeta, highScalarGamma, highScalarAlpha]
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
    ring
  let z : ℝ := n-2
  have hz : 0 ≤ z := sub_nonneg.mpr hn
  have hbase2 : 0 ≤ highScalarA n^2+highScalarBeta n^2-1 -
      highScalarGamma n*(highScalarA n*highScalarAlpha n)^2 := by
    have hid : highScalarA n^2+highScalarBeta n^2-1 -
        highScalarGamma n*(highScalarA n*highScalarAlpha n)^2 =
        (z^3+11*z^2+25*z+15)/(n^2*(2*n+1)^2) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase3 : 0 ≤ highScalarA n^3+highScalarBeta n^3-1 -
      highScalarGamma n*(highScalarA n*highScalarAlpha n)^3 := by
    have hid : highScalarA n^3+highScalarBeta n^3-1 -
        highScalarGamma n*(highScalarA n*highScalarAlpha n)^3 =
        (3*z^5+72*z^4+412*z^3+960*z^2+984*z+367)/(n^3*(2*n+1)^3) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase4 : 1+highScalarGamma n*(highScalarA n*highScalarAlpha n)^4 ≤
      highScalarA n^4+highScalarGamma n*highScalarBeta n^4 := by
    have hid : highScalarA n^4+highScalarGamma n*highScalarBeta n^4-1 -
        highScalarGamma n*(highScalarA n*highScalarAlpha n)^4 =
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnonneg : 0 ≤
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by positivity
    linarith
  have hcore : 0 ≤ highScalarA n^p+highScalarBeta n^p-1 -
      highScalarGamma n*(highScalarA n*highScalarAlpha n)^p := by
    by_cases hp2 : p=2
    · simpa [hp2] using hbase2
    by_cases hp3 : p=3
    · simpa [hp3] using hbase3
    have hp4 : 4 ≤ p := by omega
    have h := scalar_fourth_extension p hp4 (highScalarA n) (highScalarBeta n)
      (highScalarGamma n) (highScalarA n*highScalarAlpha n) hA hb hb1 hg hg1 hbt htA hbase4
    have hrest : 0 ≤ (1-highScalarGamma n)*highScalarBeta n^p :=
      mul_nonneg (sub_nonneg.mpr hg1) (pow_nonneg hb p)
    nlinarith only [h,hrest]
  have hexp : highScalarBeta n*highScalarAlpha n^(p-1) =
      highScalarGamma n*highScalarAlpha n^p := by
    rw [hbg, mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have hid : (1-highScalarBeta n*highScalarAlpha n^(p-1))*highScalarA n^p -
      (1-highScalarBeta n^p) = highScalarA n^p+highScalarBeta n^p-1 -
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

theorem high_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2*r)
    (hhigh : 2*r ≤ 3*k) (hp : 2 ≤ p) :
    (r:ℝ)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p) +
      (((r:ℝ)+1)^p-(r:ℝ)^p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p) ≤
      ((r:ℝ)+1)^p*(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p) := by
  let A : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2^p
  let B : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2^p
  let C : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2^p
  let κ : ℝ := highBeta r*highAlpha r^(p-1)
  have hp1 : 1 ≤ p := by omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn : (2:ℝ) ≤ (r:ℝ)+1 := by linarith
  have hn0 : (0:ℝ) ≤ (r:ℝ)+1 := by positivity
  have hn_ne : (r:ℝ)+1 ≠ 0 := by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun q _ =>
    pow_nonneg (highPairC_nonneg r q.1 q.2) p
  have hA0 : 0 ≤ highScalarA ((r:ℝ)+1) := by
    unfold highScalarA
    positivity
  have hAeta : highScalarA ((r:ℝ)+1) ≤ highEta r k :=
    highEta_lower r k hk hhigh
  have hnorm : highScalarA ((r:ℝ)+1)^p*C ≤ A := by
    calc
      _ ≤ highEta r k^p*C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAeta p) hC
      _ ≤ _ := high_eta_power_sum r k p hr hk hp1
  have hκ : κ ≤ 1 := by
    calc
      _ ≤ highBeta r*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (highAlpha_pos r hr).le (highAlpha_le_one r)) (highBeta_nonneg r)
      _ ≤ 1 := by simpa using highBeta_le_one r
  have hb : highScalarBeta ((r:ℝ)+1) = highBeta r := by
    dsimp [highScalarBeta, highBeta]
    congr 1
    ring
  have hα : highScalarAlpha ((r:ℝ)+1) = highAlpha r := rfl
  have hscalar : 1-highBeta r^p ≤
      (1-κ)*highScalarA ((r:ℝ)+1)^p := by
    have h := high_scalar_power ((r:ℝ)+1) hn p hp
    rw [hb, hα] at h
    exact h
  have henergy : (1-highBeta r^p)*C ≤ (1-κ)*A := by
    calc
      _ ≤ ((1-κ)*highScalarA ((r:ℝ)+1)^p)*C :=
        mul_le_mul_of_nonneg_right hscalar hC
      _ = (1-κ)*(highScalarA ((r:ℝ)+1)^p*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hκ)
  have hβpow : ((r:ℝ)+1)^p*highBeta r^p = (r:ℝ)^p := by
    rw [← mul_pow]
    congr 1
    dsimp [highBeta]
    field_simp [hn_ne]
  have hscaled : (((r:ℝ)+1)^p-(r:ℝ)^p)*C ≤
      (1-κ)*((r:ℝ)+1)^p*A := by
    calc
      _ = (((r:ℝ)+1)^p-((r:ℝ)+1)^p*highBeta r^p)*C := by
        rw [hβpow]
      _ = ((r:ℝ)+1)^p*((1-highBeta r^p)*C) := by ring
      _ ≤ ((r:ℝ)+1)^p*((1-κ)*A) :=
        mul_le_mul_of_nonneg_left henergy (pow_nonneg hn0 p)
      _ = _ := by ring
  have hcon : (r:ℝ)^p*B ≤ κ*((r:ℝ)+1)^p*A := by
    calc
      _ ≤ highAlpha r^(p-1)*highBeta r*((r:ℝ)+1)^p*A :=
        high_binomial_contraction r k p hr hp1
      _ = _ := by dsimp [κ]; ring
  change (r:ℝ)^p*B+(((r:ℝ)+1)^p-(r:ℝ)^p)*C ≤
    ((r:ℝ)+1)^p*A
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
    (hl : 2 ≤ l) (x:ℝ) (hx : 0 ≤ x) :
    0 ≤ (strongIncrementPolynomial r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (strongIncrementPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx k)

theorem strongIncrementP_nonneg (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (a:ℝ) (ha : 0 ≤ a) : 0 ≤ strongIncrementP r l a := by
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

theorem unimodal_of_no_recovery (f : ℕ → ℝ) (m:ℕ)
    (h : ∀ i j : ℕ, i < j → j < m → f (i+1) < f i →
      f (j+1) ≤ f j) : UnimodalThrough f m := by
  classical
  by_cases hex : ∃ i : ℕ, i < m ∧ f (i+1) < f i
  · let j := Nat.find hex
    have hj : j < m ∧ f (j+1) < f j := Nat.find_spec hex
    refine ⟨j, hj.1.le, ?_, ?_⟩
    · intro r hr
      by_contra hle
      have hdrop : r < m ∧ f (r+1) < f r :=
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

private def denominatorIncrement (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  denominator l a (r+1)-denominator l a r

theorem term_row_mono (r l : ℕ) (a:ℝ) (ha : 0 ≤ a) (i:ℕ) :
    term r l a i ≤ term (r+1) l a i := by
  unfold term
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha i)
  exact_mod_cast Nat.choose_le_succ r i

theorem denominatorIncrement_pos (l:ℕ) (a:ℝ) (ha : 0 < a) (r:ℕ) :
    0 < denominatorIncrement l a r := by
  apply sub_pos.mpr
  calc
    denominator l a r = ∑ i ∈ Finset.range (r+1), term r l a i := rfl
    _ ≤ ∑ i ∈ Finset.range (r+1), term (r+1) l a i := by
      exact Finset.sum_le_sum (fun i _ => term_row_mono r l a ha.le i)
    _ < (∑ i ∈ Finset.range (r+1), term (r+1) l a i) +
        term (r+1) l a (r+1) :=
      lt_add_of_pos_right _ (term_pos_of_le (r+1) l a ha le_rfl)
    _ = denominator l a (r+1) := by
      symm
      exact Finset.sum_range_succ _ _

end GPAlpha.GlasbyA

end

end

section

noncomputable section

namespace GPAlpha.GlasbyA

open GPAlpha.Glasby

private def scaledPrefix (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  numerator m l a r/(((r:ℝ)+1)^l*term m l a (r+1))

private def scaledGrowth (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  ((r:ℝ)+1)^l*denominatorIncrement l a r/denominator l a r

private def crossingStatistic (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  scaledPrefix m l a r*scaledGrowth l a r

theorem term_adjacent_scaled (m l : ℕ) (a:ℝ) (i:ℕ) :
    ((i:ℝ)+1)^l*term m l a (i+1) =
      (a*((m-i : ℕ) : ℝ))^l*term m l a i := by
  have hc : (m.choose (i+1) : ℝ)*((i:ℝ)+1) =
      (m.choose i : ℝ)*((m-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  unfold term
  rw [← mul_pow, ← mul_pow]
  congr 1
  calc
    ((i:ℝ)+1)*((m.choose (i+1) : ℝ)*a^(i+1)) =
        ((m.choose (i+1) : ℝ)*((i:ℝ)+1))*(a^i*a) := by
      rw [pow_succ]
      ring
    _ = (a*((m-i : ℕ) : ℝ))*((m.choose i : ℝ)*a^i) := by
      rw [hc]
      ring

theorem term_prefix_shift_bound (m l s : ℕ) (a:ℝ) (ha : 0 ≤ a)
    (i:ℕ) (hi : i < s) :
    (a*((m-s : ℕ) : ℝ))^l*term m l a i ≤
      (s:ℝ)^l*term m l a (i+1) := by
  have hnat : m.choose i*(m-s) ≤ s*m.choose (i+1) := by
    calc
      m.choose i*(m-s) ≤ m.choose i*(m-i) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = m.choose (i+1)*(i+1) := (Nat.choose_succ_right_eq m i).symm
      _ ≤ s*m.choose (i+1) := by
        simpa only [Nat.mul_comm] using
          (Nat.mul_le_mul_left (m.choose (i+1)) (show i+1 ≤ s by omega))
  have hc : (m.choose i : ℝ)*((m-s : ℕ) : ℝ) ≤
      (s:ℝ)*(m.choose (i+1) : ℝ) := by
    exact_mod_cast hnat
  have hbase :
      (a*((m-s : ℕ) : ℝ))*((m.choose i : ℝ)*a^i) ≤
        (s:ℝ)*((m.choose (i+1) : ℝ)*a^(i+1)) := by
    calc
      _ = ((m.choose i : ℝ)*((m-s : ℕ) : ℝ))*a^(i+1) := by
        rw [pow_succ]
        ring
      _ ≤ ((s:ℝ)*(m.choose (i+1) : ℝ))*a^(i+1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg ha (i+1))
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (by positivity) hbase l
  simpa only [mul_pow, term] using hpow

theorem numerator_prefix_shift_bound (m l s : ℕ) (hs : 1 ≤ s)
    (a:ℝ) (ha : 0 ≤ a) :
    (a*((m-s : ℕ) : ℝ))^l*numerator m l a (s-1) ≤
      (s:ℝ)^l*numerator m l a s := by
  have hsum :
      (a*((m-s : ℕ) : ℝ))^l*numerator m l a (s-1) ≤
        (s:ℝ)^l * ∑ i ∈ Finset.range s, term m l a (i+1) := by
    rw [numerator, Nat.sub_add_cancel hs, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      term_prefix_shift_bound m l s a ha i (Finset.mem_range.mp hi))
  have hshift : (∑ i ∈ Finset.range s, term m l a (i+1))+1 =
      numerator m l a s := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) s).symm
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith [hshift]) (by positivity))

theorem scaledPrefix_pos (m l : ℕ) (a:ℝ) (ha : 0 < a) (r:ℕ) (hr : r < m) :
    0 < scaledPrefix m l a r := by
  have hu := term_pos_of_le m l a ha (show r+1 ≤ m by omega)
  have hN : 0 < numerator m l a r :=
    lt_of_lt_of_le (by norm_num) (numerator_ge_one m l a ha.le r)
  exact div_pos hN (mul_pos (by positivity) hu)

theorem scaledPrefix_succ_le (m l : ℕ) (a:ℝ) (ha : 0 < a)
    (r:ℕ) (hr : r+1 < m) :
    scaledPrefix m l a r ≤ scaledPrefix m l a (r+1) := by
  have hu := term_pos_of_le m l a ha (show r+1 ≤ m by omega)
  have hv := term_pos_of_le m l a ha (show r+1+1 ≤ m by omega)
  have hprefix := numerator_prefix_shift_bound m l (r+1) (by omega) a ha.le
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at hprefix
  have hterm := term_adjacent_scaled m l a (r+1)
  unfold scaledPrefix
  apply (div_le_div_iff₀ (mul_pos (by positivity) hu)
    (mul_pos (by positivity) hv)).2
  rw [hterm]
  have hmul := mul_le_mul_of_nonneg_right hprefix hu.le
  nlinarith only [hmul]

theorem scaledGrowth_pos (l:ℕ) (a:ℝ) (ha : 0 < a) (r:ℕ) :
    0 < scaledGrowth l a r := by
  exact div_pos (mul_pos (by positivity) (denominatorIncrement_pos l a ha r))
    (denominator_pos l a ha.le r)

theorem scaledGrowth_succ_le (l:ℕ) (a:ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) (r:ℕ) :
    scaledGrowth l a r ≤ scaledGrowth l a (r+1) := by
  unfold scaledGrowth
  apply (div_le_div_iff₀ (denominator_pos l a ha.le r)
    (denominator_pos l a ha.le (r+1))).2
  have hp := hP (r+1) (by omega)
  unfold strongIncrementP at hp
  unfold denominatorIncrement
  simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] using
    (sub_nonneg.mp hp)

theorem crossingStatistic_succ_le (m l : ℕ) (a:ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a)
    (r:ℕ) (hr : r+1 < m) :
    crossingStatistic m l a r ≤ crossingStatistic m l a (r+1) := by
  exact mul_le_mul (scaledPrefix_succ_le m l a ha r hr)
    (scaledGrowth_succ_le l a ha hP r) (scaledGrowth_pos l a ha r).le
    (scaledPrefix_pos m l a ha (r+1) hr).le

theorem crossingStatistic_eq (m l : ℕ) (a:ℝ) (ha : 0 < a)
    (r:ℕ) (hr : r < m) :
    crossingStatistic m l a r =
      numerator m l a r*denominatorIncrement l a r /
        (denominator l a r*term m l a (r+1)) := by
  have hu := (term_pos_of_le m l a ha (show r+1 ≤ m by omega)).ne'
  have hd := (denominator_pos l a ha.le r).ne'
  have hc : ((r:ℝ)+1)^l ≠ 0 := by positivity
  unfold crossingStatistic scaledPrefix scaledGrowth
  field_simp [hu, hd, hc]

theorem ratio_drop_iff_crossingStatistic (m l : ℕ) (a:ℝ) (ha : 0 < a)
    (r:ℕ) (hr : r < m) :
    ratio m l a (r+1) < ratio m l a r ↔ 1 < crossingStatistic m l a r := by
  have hu := term_pos_of_le m l a ha (show r+1 ≤ m by omega)
  have hd := denominator_pos l a ha.le r
  have he := denominator_pos l a ha.le (r+1)
  rw [crossingStatistic_eq m l a ha r hr]
  simp only [ratio]
  rw [numerator_succ, div_lt_div_iff₀ he hd,
    lt_div_iff₀ (mul_pos hd hu)]
  unfold denominatorIncrement
  constructor <;> intro h <;> nlinarith

private theorem sufficient_interval_mono (g : ℕ → ℝ) (hi:ℕ)
    (hstep : ∀ r : ℕ, r < hi → g r ≤ g (r+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ hi) : g i ≤ g j := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (hstep j (by omega))

theorem ratio_unimodal_of_strongIncrementP (m l : ℕ) (a:ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) :
    UnimodalThrough (ratio m l a) m := by
  apply unimodal_of_no_recovery (ratio m l a) m
  intro i j hij hjm hdrop
  have hi : i < m := hij.trans hjm
  have hKi : 1 < crossingStatistic m l a i :=
    (ratio_drop_iff_crossingStatistic m l a ha i hi).mp hdrop
  have hKij : crossingStatistic m l a i ≤ crossingStatistic m l a j :=
    sufficient_interval_mono (crossingStatistic m l a) (m-1)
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

private def term (m l : ℕ) (a:ℝ) (i:ℕ) : ℝ :=
  ((m.choose i : ℝ)*a^i)^l

private def numerator (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r+1), term m l a i

private def DN (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  numerator r l a r

private noncomputable def ratio (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  numerator m l a r/DN l a r

private def LogConcaveThrough (f : ℕ → ℝ) (m:ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < m → f (r-1)*f (r+1) ≤ f r^2

private def ConjectureB : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (ratio m l a) m

private def UnimodalThrough (f : ℕ → ℝ) (m:ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r+1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r+1) ≤ f r)

private def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a:ℝ) (ha : 0 ≤ a) (i:ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a:ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a:ℝ) (ha : 0 ≤ a) (r:ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r+1))
  simpa only [numerator, term_zero] using h

theorem DP (l:ℕ) (a:ℝ) (ha : 0 ≤ a) (r:ℕ) :
    0 < DN l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

theorem ratio_zero (m l : ℕ) (a:ℝ) : ratio m l a 0 = 1 := by
  simp [ratio, DN, numerator, term]

theorem ratio_terminal (m l : ℕ) (a:ℝ) (ha : 0 ≤ a) : ratio m l a m = 1 := by
  exact div_self (DP l a ha m).ne'

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter Asymptotics
open scoped Topology

private noncomputable def LC (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  (a^r/(r.factorial : ℝ))^l

theorem choose_div_power_limit (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => (m.choose i : ℝ)/(m:ℝ)^r) atTop
      (𝓝 (if i = r then 1/(i.factorial : ℝ) else 0)) := by
  have heq := (isEquivalent_choose i).div
    (IsEquivalent.refl (u := fun m : ℕ => (m:ℝ)^r) (l := atTop))
  apply heq.symm.tendsto_nhds
  by_cases hie : i = r
  · subst i
    simp only [ite_true]
    apply tendsto_congr' (show
      (fun m : ℕ => ((m:ℝ)^r/(r.factorial : ℝ))/(m:ℝ)^r)
        =ᶠ[atTop] fun _ => 1/(r.factorial : ℝ) from ?_) |>.mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hie h))]
    have hir' : i < r := lt_of_le_of_ne hir hie
    have hpow := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hir').comp
      tendsto_natCast_atTop_atTop
    have hmul := hpow.div_const (i.factorial : ℝ)
    change Tendsto (fun m : ℕ => ((m:ℝ)^i/(i.factorial : ℝ)) /
      (m:ℝ)^r) atTop (𝓝 0)
    have hfun : (fun m : ℕ => ((m:ℝ)^i/(i.factorial : ℝ)) /
        (m:ℝ)^r) =
        fun m : ℕ => ((m:ℝ)^i/(m:ℝ)^r)/(i.factorial : ℝ) := by
      funext m
      ring
    rw [hfun]
    simpa only [zero_div, Function.comp_apply] using hmul

theorem term_normalized_limit (l:ℕ) (hl : 1 ≤ l) (a:ℝ)
    (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => term m l a i/(m:ℝ)^(r*l)) atTop
      (𝓝 (if i = r then LC l a r else 0)) := by
  have h := ((choose_div_power_limit i r hir).mul_const (a^i)).pow l
  have hfun : (fun m : ℕ => term m l a i/(m:ℝ)^(r*l)) =
      fun m : ℕ => ((m.choose i : ℝ)/(m:ℝ)^r*a^i)^l := by
    funext m
    simp only [term, pow_mul, mul_pow, div_pow]
    ring
  rw [hfun]
  by_cases hie : i = r
  · subst i
    simpa [LC, div_eq_mul_inv, mul_comm] using h
  · have hl0 : l ≠ 0 := by omega
    simpa [hie, zero_pow hl0] using h

theorem numerator_normalized_limit (l:ℕ) (hl : 1 ≤ l) (a:ℝ) (r:ℕ) :
    Tendsto (fun m : ℕ => numerator m l a r/(m:ℝ)^(r*l)) atTop
      (𝓝 (LC l a r)) := by
  have h := tendsto_finsetSum (Finset.range (r+1))
    (fun i hi => term_normalized_limit l hl a i r (by
      have := Finset.mem_range.mp hi
      omega))
  simpa [numerator, Finset.sum_div] using h

theorem leadingCoefficient_pos (l:ℕ) (a:ℝ) (ha : 0 < a) (r:ℕ) :
    0 < LC l a r := by
  unfold LC
  positivity

theorem leadingCoefficient_succ_mul (l:ℕ) (a:ℝ) (r:ℕ) :
    LC l a (r+1)*((r:ℝ)+1)^l =
      LC l a r*a^l := by
  simp only [LC, ← mul_pow]
  congr 1
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hr : (r:ℝ)+1 ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem leadingCoefficient_balance (l:ℕ) (a:ℝ) (r:ℕ) (hr : 1 ≤ r) :
    ((r:ℝ)+1)^l *
      (LC l a (r-1)*LC l a (r+1)) =
      (r:ℝ)^l*LC l a r^2 := by
  have hprev := leadingCoefficient_succ_mul l a (r-1)
  have hnext := leadingCoefficient_succ_mul l a r
  have hr' : ((r-1 : ℕ) : ℝ)+1 = r := by
    exact_mod_cast (Nat.sub_add_cancel hr)
  rw [Nat.sub_add_cancel hr, hr'] at hprev
  calc
    _ = LC l a (r-1) *
        (LC l a (r+1)*((r:ℝ)+1)^l) := by ring
    _ = LC l a (r-1)*(LC l a r*a^l) :=
      congrArg (fun x => LC l a (r-1)*x) hnext
    _ = (LC l a (r-1)*a^l)*LC l a r := by ring
    _ = (LC l a r*(r:ℝ)^l)*LC l a r := by
      rw [← hprev]
    _ = _ := by ring

theorem fixed_index_determinant_limit (l:ℕ) (hl : 1 ≤ l) (a:ℝ) (r:ℕ) :
    Tendsto (fun m : ℕ =>
      (numerator m l a r/(m:ℝ)^(r*l))^2 *
        (DN l a (r-1)*DN l a (r+1)) -
      ((numerator m l a (r-1)/(m:ℝ)^((r-1)*l)) *
        (numerator m l a (r+1)/(m:ℝ)^((r+1)*l))) *
        DN l a r^2) atTop
      (𝓝 (LC l a r^2 *
        (DN l a (r-1)*DN l a (r+1)) -
        (LC l a (r-1)*LC l a (r+1)) *
          DN l a r^2)) := by
  exact (((numerator_normalized_limit l hl a r).pow 2).mul_const _).sub
    (((numerator_normalized_limit l hl a (r-1)).mul
      (numerator_normalized_limit l hl a (r+1))).mul_const _)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

theorem term_pos_of_le (m l : ℕ) (a:ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem choose_cross_le (m i r : ℕ) (hir : i ≤ r) (hr : r < m) :
    (m.choose i : ℝ)*m.choose (r+1) ≤
      (m.choose (i+1) : ℝ)*m.choose r := by
  have him : i ≤ m := hir.trans hr.le
  have hrm : r ≤ m := hr.le
  have hci : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos him
  have hcr : 0 < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hi1 : 0 < (i:ℝ)+1 := by positivity
  have hr1 : 0 < (r:ℝ)+1 := by positivity
  have hi : (m.choose (i+1) : ℝ)*((i:ℝ)+1) =
      (m.choose i : ℝ)*((m:ℝ)-i) := by
    have h := Nat.choose_succ_right_eq m i
    exact_mod_cast h
  have hh : (m.choose (r+1) : ℝ)*((r:ℝ)+1) =
      (m.choose r : ℝ)*((m:ℝ)-r) := by
    have h := Nat.choose_succ_right_eq m r
    exact_mod_cast h
  have hqi : (m.choose (i+1) : ℝ)/m.choose i =
      ((m:ℝ)-i)/((i:ℝ)+1) :=
    (div_eq_div_iff hci.ne' hi1.ne').2 (by nlinarith only [hi])
  have hqr : (m.choose (r+1) : ℝ)/m.choose r =
      ((m:ℝ)-r)/((r:ℝ)+1) :=
    (div_eq_div_iff hcr.ne' hr1.ne').2 (by nlinarith only [hh])
  have hquot : (m.choose (r+1) : ℝ)/m.choose r ≤
      (m.choose (i+1) : ℝ)/m.choose i := by
    rw [hqi, hqr, div_le_div_iff₀ hr1 hi1]
    have hir' : (i:ℝ) ≤ r := by exact_mod_cast hir
    have hnonneg := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
      (sub_nonneg.mpr hir')
    nlinarith
  have h := (div_le_div_iff₀ hcr hci).mp hquot
  nlinarith

theorem term_cross_le (m l : ℕ) (a:ℝ) (ha : 0 ≤ a)
    {i r : ℕ} (hir : i ≤ r) (hr : r < m) :
    term m l a i*term m l a (r+1) ≤
      term m l a (i+1)*term m l a r := by
  have hc := choose_cross_le m i r hir hr
  have hbase : ((m.choose i : ℝ)*a^i) *
      ((m.choose (r+1) : ℝ)*a^(r+1)) ≤
      ((m.choose (i+1) : ℝ)*a^(i+1)) *
      ((m.choose r : ℝ)*a^r) := by
    have h := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ a^i*a^r*a by positivity)
    simp only [pow_succ]
    nlinarith
  unfold term
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase l

theorem numerator_succ (m l : ℕ) (a:ℝ) (r:ℕ) :
    numerator m l a (r+1) = numerator m l a r+term m l a (r+1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem numerator_strict_logConcave (m l : ℕ) (a:ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    numerator m l a (r-1)*numerator m l a (r+1) <
      numerator m l a r^2 := by
  have hprev : numerator m l a (r-1) =
      ∑ i ∈ Finset.range r, term m l a i := by
    unfold numerator
    rw [Nat.sub_add_cancel hr1]
  have hshift : (∑ i ∈ Finset.range r, term m l a (i+1))+1 =
      numerator m l a r := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) r).symm
  have hsum : numerator m l a (r-1)*term m l a (r+1) ≤
      (∑ i ∈ Finset.range r, term m l a (i+1))*term m l a r := by
    rw [hprev, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact term_cross_le m l a ha.le (Finset.mem_range.mp hi).le hrm
  have hpos : 0 < term m l a r := term_pos_of_le m l a ha hrm.le
  have hstrong : numerator m l a (r-1)*term m l a (r+1) <
      numerator m l a r*term m l a r := by
    nlinarith
  have hrec : numerator m l a r = numerator m l a (r-1)+term m l a r := by
    have h := numerator_succ m l a (r-1)
    simpa only [Nat.sub_add_cancel hr1] using h
  rw [hrec] at hstrong
  rw [numerator_succ, hrec]
  nlinarith

theorem numerator_logConcaveThrough (m l : ℕ) (a:ℝ) (ha : 0 < a) :
    LogConcaveThrough (numerator m l a) m := by
  intro r hr1 hrm
  exact (numerator_strict_logConcave m l a ha hr1 hrm).le

theorem denominator_one (a:ℝ) (r:ℕ) :
    DN 1 a r = (1+a)^r := by
  simpa [DN, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

theorem ratio_one_strict_logConcave (m:ℕ) (a:ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    ratio m 1 a (r-1)*ratio m 1 a (r+1) < ratio m 1 a r^2 := by
  have hb : 0 < 1+a := by linarith
  have hpow : (1+a)^(r-1)*(1+a)^(r+1) =
      ((1+a)^r)^2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hnum := numerator_strict_logConcave m 1 a ha hr1 hrm
  unfold ratio
  simp only [denominator_one]
  calc
    numerator m 1 a (r-1)/(1+a)^(r-1) *
          (numerator m 1 a (r+1)/(1+a)^(r+1)) =
        (numerator m 1 a (r-1)*numerator m 1 a (r+1)) /
          ((1+a)^r)^2 := by rw [div_mul_div_comm, hpow]
    _ < numerator m 1 a r^2/((1+a)^r)^2 := by
      exact (div_lt_div_iff_of_pos_right (by positivity)).2 hnum
    _ = (numerator m 1 a r/(1+a)^r)^2 := by rw [div_pow]

theorem ratio_one_logConcaveThrough (m:ℕ) (a:ℝ) (ha : 0 < a) :
    LogConcaveThrough (ratio m 1 a) m := by
  intro r hr1 hrm
  exact (ratio_one_strict_logConcave m a ha hr1 hrm).le

end GPBeta.Glasby

end

section

open scoped BigOperators Polynomial

namespace GPBeta.Glasby

private theorem pair_power_strict (A B C : ℝ) (l:ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 1 ≤ l) (h : 2*B < A+C) :
    2*B^l < A^l+C^l := by
  have hp : (2*B)^l < (A+C)^l :=
    pow_lt_pow_left₀ h (by positivity) (by omega)
  have hu := add_pow_le hA hC l
  have ht : (2:ℝ)^l = 2^(l-1)*2 := by
    calc
      (2:ℝ)^l = 2^((l-1)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ]
  rw [mul_pow, ht] at hp
  have hh : (2:ℝ)^(l-1)*(2*B^l) <
      2^(l-1)*(A^l+C^l) := by
    nlinarith [hp.trans_le hu]
  exact (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^(l-1))).mp hh

private theorem pair_balance (r i j b A C : ℝ)
    (hr : 0 < r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ r)
    (hb : 0 < b)
    (hA : r*(r+1-i)*A = (r+1)^2*(r-j)*b)
    (hC : r*(r+1-j)*C = (r+1)^2*(r-i)*b) :
    2*(r*b) < A+C := by
  let E := r*(r+1-i)*(r+1-j)
  let N := (r+1)^2*((r-j)*(r+1-j) +
      (r-i)*(r+1-i))-2*r^2*(r+1-i)*(r+1-j)
  have hri : 0 < r+1-i := by linarith
  have hrj : 0 < r+1-j := by linarith
  have he : 0 < E := by dsimp [E]; positivity
  have hnid : 2*N = r*(r+2) +
      2*(r^2+3*r+1)*(r-i-j) +
      (2*r+1)*(r-i-j)^2 +
      (2*r^2+2*r+1)*(i-j)^2 := by dsimp [N]; ring
  have hh : 0 ≤ r-i-j := by linarith
  have hn : 0 < N := by
    have hz : 0 < 2*N := by rw [hnid]; positivity
    linarith
  have ha := congrArg (fun z : ℝ => z*(r+1-j)) hA
  have hc := congrArg (fun z : ℝ => z*(r+1-i)) hC
  have hid : E*(A+C-2*(r*b)) = b*N := by
    dsimp [E, N]
    nlinarith [ha, hc]
  have hz : 0 < E*(A+C-2*(r*b)) := by rw [hid]; positivity
  have hlast := (mul_pos_iff_of_pos_left he).mp hz
  linarith

private theorem choose_up (r i : ℕ) (hi : i ≤ r+1) :
    (r.choose i : ℝ)*((r:ℝ)+1) =
      ((r+1).choose i : ℝ)*((r:ℝ)+1-i) := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq r i)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] using h

private theorem choose_down (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) :
    ((r-1).choose j : ℝ)*(r:ℝ) =
      (r.choose j : ℝ)*((r:ℝ)-j) := by
  have hnat : (r-1).choose j*r = r.choose j*(r-j) := by
    simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r-1) j
  have h := congrArg (fun z : ℕ => (z:ℝ)) hnat
  simpa only [Nat.cast_mul, Nat.cast_sub hj] using h

private theorem binomial_pair_strict (r l i j : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hij : i+j ≤ r) :
    2*((r:ℝ)*(r.choose i : ℝ)*(r.choose j : ℝ))^l <
      (((r:ℝ)+1)*((r+1).choose i : ℝ)*((r-1).choose j : ℝ))^l +
      (((r:ℝ)+1)*((r+1).choose j : ℝ)*((r-1).choose i : ℝ))^l := by
  have hir : i ≤ r := by omega
  have hjr : j ≤ r := by omega
  have hi := choose_up r i (by omega)
  have hj := choose_up r j (by omega)
  have hdi := choose_down r i hr hir
  have hdj := choose_down r j hr hjr
  have hbase : 2*((r:ℝ)*((r.choose i : ℝ)*(r.choose j : ℝ))) <
      ((r:ℝ)+1)*((r+1).choose i : ℝ)*((r-1).choose j : ℝ) +
      ((r:ℝ)+1)*((r+1).choose j : ℝ)*((r-1).choose i : ℝ) := by
    apply pair_balance (r:ℝ) i j ((r.choose i : ℝ)*(r.choose j : ℝ))
    · exact_mod_cast (by omega : 0 < r)
    · positivity
    · positivity
    · exact_mod_cast hij
    · exact mul_pos (by exact_mod_cast Nat.choose_pos hir)
        (by exact_mod_cast Nat.choose_pos hjr)
    · calc
        _ = (((r+1).choose i : ℝ)*((r:ℝ)+1-i)) *
            (((r-1).choose j : ℝ)*r)*((r:ℝ)+1) := by ring
        _ = _ := by rw [← hi, hdj]; ring
    · calc
        _ = (((r+1).choose j : ℝ)*((r:ℝ)+1-j)) *
            (((r-1).choose i : ℝ)*r)*((r:ℝ)+1) := by ring
        _ = _ := by rw [← hj, hdi]; ring
  have hp := pair_power_strict
    (((r:ℝ)+1)*((r+1).choose i : ℝ)*((r-1).choose j : ℝ))
    ((r:ℝ)*(r.choose i : ℝ)*(r.choose j : ℝ))
    (((r:ℝ)+1)*((r+1).choose j : ℝ)*((r-1).choose i : ℝ)) l
    (by positivity) (by positivity) (by positivity) hl (by simpa [mul_assoc] using hbase)
  exact hp

private noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n+1), Polynomial.monomial i ((n.choose i : ℝ)^l)

private theorem turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).coeff k = (n.choose k : ℝ)^l := by
  classical
  by_cases hk : k < n+1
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
  Polynomial.C (((r:ℝ)+1)^l)*(turanPoly l (r+1)*turanPoly l (r-1)) -
  Polynomial.C ((r:ℝ)^l)*(turanPoly l r*turanPoly l r)

private theorem weakTuranPolynomial_coeff_low (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ r) :
    0 < (WT r l).coeff k := by
  classical
  let f : ℕ × ℕ → ℝ := fun p =>
    ((r:ℝ)*(r.choose p.1 : ℝ)*(r.choose p.2 : ℝ))^l
  let g : ℕ × ℕ → ℝ := fun p =>
    (((r:ℝ)+1)*((r+1).choose p.1 : ℝ)*((r-1).choose p.2 : ℝ))^l
  have hp (p : ℕ × ℕ) (hpk : p ∈ Finset.HasAntidiagonal.antidiagonal k) :
      2*f p < g p+g p.swap := by
    have hsum : p.1+p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpk
    exact binomial_pair_strict r l p.1 p.2 hr hl (by omega)
  have hn : (Finset.HasAntidiagonal.antidiagonal k).Nonempty := ⟨(0, k), by simp⟩
  have hs := Finset.sum_lt_sum_of_nonempty hn hp
  rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap] at hs
  have hf : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 2*f p) =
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
    (WT r l).natDegree ≤ 2*r := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l (r+1) hl
    have h2 := TP l (r-1) hl
    omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l r hl
    omega

private theorem weakTuranPolynomial_reflect (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    Polynomial.reflect (2*r) (WT r l) = WT r l := by
  have hA : Polynomial.reflect (2*r) (turanPoly l (r+1)*turanPoly l (r-1)) =
      turanPoly l (r+1)*turanPoly l (r-1) := by
    have he : (r+1)+(r-1) = 2*r := by omega
    rw [← he, Polynomial.reflect_mul _ _ (TP l (r+1) hl)
      (TP l (r-1) hl), turanPoly_reflect l (r+1) hl,
      turanPoly_reflect l (r-1) hl]
  have hB : Polynomial.reflect (2*r) (turanPoly l r*turanPoly l r) =
      turanPoly l r*turanPoly l r := by
    rw [two_mul, Polynomial.reflect_mul _ _ (TP l r hl)
      (TP l r hl), turanPoly_reflect l r hl]
  simp only [WT, Polynomial.reflect_sub, Polynomial.reflect_C_mul, hA, hB]

theorem weakTuranPolynomial_coeff_pos (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ 2*r) :
    0 < (WT r l).coeff k := by
  by_cases hlow : k ≤ r
  · exact weakTuranPolynomial_coeff_low r l k hr hl hlow
  · have hlow' : 2*r-k ≤ r := by omega
    have he := congrArg (fun p : ℝ[X] => p.coeff k) (weakTuranPolynomial_reflect r l hr hl)
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le hk] at he
    rw [← he]
    exact weakTuranPolynomial_coeff_low r l (2*r-k) hr hl hlow'

private theorem weakTuranPolynomial_coeff_nonneg (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) :
    0 ≤ (WT r l).coeff k := by
  by_cases hk : k ≤ 2*r
  · exact (weakTuranPolynomial_coeff_pos r l k hr hl hk).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((weakTuranPolynomial_degree r l hr hl).trans_lt (by omega : 2*r < k))]

private theorem weakTuranPolynomial_eval_pos (r l : ℕ) (x:ℝ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hx : 0 ≤ x) :
    0 < (WT r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : 0 < (WT r l).coeff 0*x^0 := by
    simpa using weakTuranPolynomial_coeff_pos r l 0 hr hl (by omega)
  apply h0.trans_le
  apply Finset.single_le_sum
    (f := fun k : ℕ => (WT r l).coeff k*x^k)
  · intro k _
    exact mul_nonneg (weakTuranPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx _)
  · simp

private theorem turanPoly_eval (l n : ℕ) (a:ℝ) :
    (turanPoly l n).eval (a^l) = DN l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    DN, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

theorem weak_turan (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) (a:ℝ) (ha : 0 < a) :
    (r:ℝ)^l*(DN l a r)^2 <
      ((r:ℝ)+1)^l*DN l a (r-1)*DN l a (r+1) := by
  have h := weakTuranPolynomial_eval_pos r l (a^l) hr hl (by positivity)
  simp only [WT, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, turanPoly_eval] at h
  nlinarith

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter

theorem quotient_logConcave_at
    (N D : ℕ → ℝ) (r:ℕ)
    (hDprev : 0 < D (r-1)) (hD : 0 < D r) (hDnext : 0 < D (r+1))
    (hN : N (r-1)*N (r+1) ≤ N r^2)
    (hconvex : D r^2 ≤ D (r-1)*D (r+1)) :
    (N (r-1)/D (r-1))*(N (r+1)/D (r+1)) ≤
      (N r/D r)^2 := by
  rw [div_mul_div_comm, div_pow]
  apply (div_le_div_iff₀ (mul_pos hDprev hDnext) (pow_pos hD 2)).2
  calc
    N (r-1)*N (r+1)*D r^2 ≤ N r^2*D r^2 :=
      mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ ≤ N r^2*(D (r-1)*D (r+1)) :=
      mul_le_mul_of_nonneg_left hconvex (sq_nonneg _)

theorem eventual_row_logConcave_of_bulk_and_fixed
    (f : ℕ → ℕ → ℝ) (R:ℕ)
    (hbulk : ∀ m r : ℕ, R ≤ r → 1 ≤ r → r < m →
      f m (r-1)*f m (r+1) ≤ f m r^2)
    (hfixed : ∀ r : ℕ, 1 ≤ r → r < R →
      ∀ᶠ m : ℕ in atTop, f m (r-1)*f m (r+1) ≤ f m r^2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (f m) m := by
  have hfinite : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Finset.range R,
      1 ≤ r → f m (r-1)*f m (r+1) ≤ f m r^2 := by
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
    (l:ℕ) (a:ℝ) (ha : 0 ≤ a)
    (hnum : ∀ m : ℕ, LogConcaveThrough (numerator m l a) m)
    (hden : ∀ᶠ r : ℕ in atTop,
      DN l a r^2 ≤ DN l a (r-1)*DN l a (r+1))
    (hfixed : ∀ r : ℕ, 1 ≤ r → ∀ᶠ m : ℕ in atTop,
      ratio m l a (r-1)*ratio m l a (r+1) ≤ ratio m l a r^2) :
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

private noncomputable def boundaryLimit (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  LC l a r^2 *
    (DN l a (r-1)*DN l a (r+1)) -
  (LC l a (r-1)*LC l a (r+1)) *
    DN l a r^2

private noncomputable def scaledDeterminant (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  (numerator m l a r/(m:ℝ)^(r*l))^2 *
    (DN l a (r-1)*DN l a (r+1)) -
  ((numerator m l a (r-1)/(m:ℝ)^((r-1)*l)) *
    (numerator m l a (r+1)/(m:ℝ)^((r+1)*l))) *
    DN l a r^2

theorem boundaryLimit_pos (l:ℕ) (hl : 1 ≤ l) (a:ℝ) (ha : 0 < a)
    (r:ℕ) (hr : 1 ≤ r) : 0 < boundaryLimit l a r := by
  have hmargin := weak_turan r l hr hl a ha
  have hbalance := leadingCoefficient_balance l a r hr
  have hcoef : 0 < LC l a r^2 :=
    pow_pos (leadingCoefficient_pos l a ha r) 2
  have hmul := mul_lt_mul_of_pos_left hmargin hcoef
  have hfactor : 0 < ((r:ℝ)+1)^l := by positivity
  unfold boundaryLimit
  apply sub_pos.mpr
  apply (mul_lt_mul_iff_right₀ hfactor).mp
  calc
    ((r:ℝ)+1)^l *
        ((LC l a (r-1)*LC l a (r+1)) *
          DN l a r^2) =
      (((r:ℝ)+1)^l *
        (LC l a (r-1)*LC l a (r+1))) *
          DN l a r^2 := by ring
    _ = ((r:ℝ)^l*LC l a r^2) *
        DN l a r^2 := by rw [hbalance]
    _ < ((r:ℝ)+1)^l *
        (LC l a r^2 *
          (DN l a (r-1)*DN l a (r+1))) := by
      nlinarith only [hmul]

theorem scaledDeterminant_eq (m l : ℕ) (a:ℝ) (r:ℕ) (hr : 1 ≤ r) :
    scaledDeterminant m l a r =
      (numerator m l a r^2 *
        (DN l a (r-1)*DN l a (r+1)) -
        (numerator m l a (r-1)*numerator m l a (r+1)) *
          DN l a r^2)/((m:ℝ)^(r*l))^2 := by
  have hidx : (r-1)+(r+1) = r+r := by omega
  have he : (r-1)*l+(r+1)*l = (r*l)*2 := by
    rw [← Nat.add_mul, hidx]
    ring
  have hp : (m:ℝ)^((r-1)*l)*(m:ℝ)^((r+1)*l) =
      ((m:ℝ)^(r*l))^2 := by
    rw [← pow_add, he, pow_mul]
  unfold scaledDeterminant
  rw [div_pow, div_mul_div_comm, hp]
  ring

theorem fixed_index_eventually_strict_logConcave (l:ℕ) (hl : 1 ≤ l)
    (a:ℝ) (ha : 0 < a) (r:ℕ) (hr : 1 ≤ r) :
    ∀ᶠ m : ℕ in atTop,
      ratio m l a (r-1)*ratio m l a (r+1) < ratio m l a r^2 := by
  have hlim : Tendsto (fun m => scaledDeterminant m l a r) atTop
      (𝓝 (boundaryLimit l a r)) := fixed_index_determinant_limit l hl a r
  have hevent := hlim.eventually_const_lt (boundaryLimit_pos l hl a ha r hr)
  filter_upwards [hevent, eventually_ge_atTop (1:ℕ)] with m hm hm1
  have hscale : 0 < ((m:ℝ)^(r*l))^2 := by positivity
  have hactual : 0 < numerator m l a r^2 *
      (DN l a (r-1)*DN l a (r+1)) -
      (numerator m l a (r-1)*numerator m l a (r+1)) *
        DN l a r^2 := by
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
        DN l a r^2 ≤
          DN l a (r-1)*DN l a (r+1)) : ConjectureB := by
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
  ((1-p : ℝ) : ℂ)+(p:ℂ)*Complex.exp ((t:ℂ)*Complex.I)

private def SQ {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  ∑ i, θ i^2

private def BP {ι : Type*} [Fintype ι] (p:ℝ) (θ : ι → ℝ) : ℂ :=
  (∏ i, BF p (θ i))*BF p (-∑ i, θ i)

theorem exp_I_quadratic_local (t:ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I‖ ≤ t^2 := by
  have hz : ‖(t:ℂ)*Complex.I‖ ≤ 1 := by simpa using ht
  simpa using Complex.norm_exp_sub_one_sub_id_le hz

theorem exp_I_quadratic_global (t:ℝ) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I‖ ≤ 3*t^2 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_quadratic_local t ht).trans (by nlinarith [sq_nonneg t])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have htriangle :
        ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I‖ ≤ 2 + |t| := by
      calc
        _ ≤ ‖Complex.exp ((t:ℂ)*Complex.I)-1‖ + ‖(t:ℂ)*Complex.I‖ :=
          norm_sub_le _ _
        _ ≤ (‖Complex.exp ((t:ℂ)*Complex.I)‖ + ‖(1:ℂ)‖) +
            ‖(t:ℂ)*Complex.I‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = 2 + |t| := by norm_num [Complex.norm_exp_ofReal_mul_I]
    exact htriangle.trans (by nlinarith [sq_nonneg (|t| - 1), sq_abs t])

theorem exp_I_cubic_local (t:ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I +
      (t:ℂ)^2/2‖ ≤ |t| ^ 3 := by
  have hz : ‖(t:ℂ)*Complex.I‖ ≤ 1 := by simpa using ht
  have h := Complex.exp_bound (x := (t:ℂ)*Complex.I) (n := 3) hz (by decide)
  have hsum : (∑ m ∈ Finset.range 3,
      ((t:ℂ)*Complex.I)^m/(m.factorial : ℂ)) =
      1+(t:ℂ)*Complex.I-(t:ℂ)^2/2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [hsum] at h
  have hnorm : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  rw [hnorm] at h
  norm_num [Nat.factorial] at h
  have hrewrite : Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I +
      (t:ℂ)^2/2 = Complex.exp ((t:ℂ)*Complex.I) -
      (1+(t:ℂ)*Complex.I-(t:ℂ)^2/2) := by ring
  rw [hrewrite]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

theorem bernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BF p t‖ ≤ 1 := by
  calc
    _ ≤ ‖((1-p : ℝ) : ℂ)‖ + ‖(p:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖ :=
      norm_add_le _ _
    _ = (1-p)+p := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by ring

theorem bernoulliFactor_norm_sq (p t : ℝ) :
    ‖BF p t‖ ^ 2 = 1-2*p*(1-p)*(1-Real.cos t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [BF, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have htrig := congrArg (fun z : ℝ => p^2*z) (Real.sin_sq_add_cos_sq t)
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
      Real.exp (-(2*p*(1-p)/Real.pi^2)*t^2) := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have hmul := mul_le_mul_of_nonneg_left hcos
    (by positivity : 0 ≤ 2*p*(1-p))
  have hsquare : ‖BF p t‖ ^ 2 ≤
      1-4*p*(1-p)/Real.pi^2*t^2 := by
    rw [bernoulliFactor_norm_sq]
    calc
      _ = (1-2*p*(1-p))+2*p*(1-p)*Real.cos t := by ring
      _ ≤ (1-2*p*(1-p)) +
          2*p*(1-p)*(1-2/Real.pi^2*t^2) :=
        add_le_add le_rfl hmul
      _ = _ := by ring
  have hexp := Real.add_one_le_exp (-(4*p*(1-p)/Real.pi^2)*t^2)
  have heq :
      (Real.exp (-(2*p*(1-p)/Real.pi^2)*t^2))^2 =
        Real.exp (-(4*p*(1-p)/Real.pi^2)*t^2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbound : ‖BF p t‖ ^ 2 ≤
      (Real.exp (-(2*p*(1-p)/Real.pi^2)*t^2))^2 := by
    rw [heq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hbound

theorem bernoulliPhi_norm_le_gaussian {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : ∀ i, |θ i| ≤ Real.pi) :
    ‖BP p θ‖ ≤
      Real.exp (-(2*p*(1-p)/Real.pi^2)*SQ θ) := by
  have hprod : (∏ i, ‖BF p (θ i)‖) ≤
      ∏ i, Real.exp (-(2*p*(1-p)/Real.pi^2)*θ i^2) := by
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
    _ ≤ (∏ i, Real.exp (-(2*p*(1-p)/Real.pi^2)*θ i^2))*1 :=
      mul_le_mul hprod hlast (norm_nonneg _) (Finset.prod_nonneg (by
        intro i hi
        exact (Real.exp_pos _).le))
    _ = Real.exp (-(2*p*(1-p)/Real.pi^2)*SQ θ) := by
      rw [mul_one, ← Real.exp_sum]
      congr 1
      simp only [SQ, Finset.mul_sum]

theorem continuous_bernoulliFactor (p:ℝ) : Continuous (BF p) := by
  unfold BF
  fun_prop

theorem continuous_bernoulliPhi {ι : Type*} [Fintype ι] (p:ℝ) :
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
  Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I)*BF p t

theorem centeredBernoulliFactor_eq (p t : ℝ) :
    CB p t =
      ((1-p : ℝ) : ℂ)*Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I) +
      (p:ℂ)*Complex.exp ((((1-p)*t : ℝ) : ℂ)*Complex.I) := by
  have hexp : Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I) *
      Complex.exp ((t:ℂ)*Complex.I) =
      Complex.exp ((((1-p)*t : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold CB BF
  calc
    _ = ((1-p : ℝ) : ℂ)*Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I) +
        (p:ℂ)*(Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I) *
          Complex.exp ((t:ℂ)*Complex.I)) := by ring
    _ = _ := by rw [hexp]

theorem centeredBernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t‖ ≤ 1 := by
  rw [CB, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact bernoulliFactor_norm_le_one p t hp hp1

theorem centeredBernoulliFactor_sub_one_le (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t-1‖ ≤ 3*p*(1-p)*t^2 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hrewrite : CB p t-1 =
      ((1-p : ℝ) : ℂ) *
        (Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I)-1 -
          ((-p*t : ℝ) : ℂ)*Complex.I) +
      (p:ℂ) *
        (Complex.exp ((((1-p)*t : ℝ) : ℂ)*Complex.I)-1 -
          (((1-p)*t : ℝ) : ℂ)*Complex.I) := by
    rw [centeredBernoulliFactor_eq]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1-p : ℝ) : ℂ) *
        (Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I)-1 -
          ((-p*t : ℝ) : ℂ)*Complex.I)‖ +
      ‖(p:ℂ) *
        (Complex.exp ((((1-p)*t : ℝ) : ℂ)*Complex.I)-1 -
          (((1-p)*t : ℝ) : ℂ)*Complex.I)‖ := norm_add_le _ _
    _ = (1-p) * ‖Complex.exp (((-p*t : ℝ) : ℂ)*Complex.I)-1 -
          ((-p*t : ℝ) : ℂ)*Complex.I‖ +
        p * ‖Complex.exp ((((1-p)*t : ℝ) : ℂ)*Complex.I)-1 -
          (((1-p)*t : ℝ) : ℂ)*Complex.I‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1-p)*(3*(-p*t)^2)+p*(3*((1-p)*t)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_I_quadratic_global (-p*t)) hq)
        (mul_le_mul_of_nonneg_left (exp_I_quadratic_global ((1-p)*t)) hp)
    _ = 3*p*(1-p)*t^2 := by ring

theorem norm_prod_sub_one_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i)-1‖ ≤ ∑ i ∈ s, ‖f i-1‖ := by
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hf
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hid : f a*(∏ i ∈ s, f i)-1 =
        f a*((∏ i ∈ s, f i)-1)+(f a-1) := by ring
    rw [hid]
    calc
      _ ≤ ‖f a*((∏ i ∈ s, f i)-1)‖ + ‖f a-1‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ i ∈ s, f i)-1‖ + ‖f a-1‖ := by rw [norm_mul]
      _ ≤ 1*(∑ i ∈ s, ‖f i-1‖) + ‖f a-1‖ :=
        add_le_add (mul_le_mul ha' hs (norm_nonneg _) (by norm_num)) le_rfl
      _ = _ := by ring

theorem prod_centeredBernoulliFactor {ι : Type*} [Fintype ι]
    (p:ℝ) (t : ι → ℝ) (ht : ∑ i, t i = 0) :
    (∏ i, CB p (t i)) = ∏ i, BF p (t i) := by
  classical
  have htc : (∑ i, (t i : ℂ)) = 0 := by exact_mod_cast ht
  have hsum : (∑ i, (((-p*t i : ℝ) : ℂ)*Complex.I)) = 0 := by
    calc
      _ = ((-p : ℂ)*(∑ i, (t i : ℂ)))*Complex.I := by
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
    (p:ℝ) (θ : ι → ℝ) :
    BP p θ = ∏ i : Option ι, CB p (BPs θ i) := by
  rw [prod_centeredBernoulliFactor p (BPs θ) (bernoulliPhases_sum θ),
    Fintype.prod_option]
  simp only [BP, BPs]
  exact mul_comm _ _

theorem bernoulliPhi_sub_one_le_quadratic {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ-1‖ ≤
      3*p*(1-p)*(SQ θ+(∑ i, θ i)^2) := by
  classical
  rw [bernoulliPhi_eq_prod_centered]
  calc
    _ ≤ ∑ i : Option ι, ‖CB p (BPs θ i)-1‖ :=
      norm_prod_sub_one_le_sum Finset.univ _ (fun i hi =>
        centeredBernoulliFactor_norm_le_one p _ hp hp1)
    _ ≤ ∑ i : Option ι, 3*p*(1-p)*(BPs θ i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact centeredBernoulliFactor_sub_one_le p _ hp hp1
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_option]
      simp only [BPs, neg_sq, SQ]
      ring

theorem bernoulliPhi_sub_one_le_sumSquares {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ-1‖ ≤
      (3*p*(1-p)*((Fintype.card ι : ℝ)+1))*SQ θ := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hsq : (∑ i, θ i)^2 ≤ (Fintype.card ι : ℝ)*SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  calc
    _ ≤ 3*p*(1-p)*(SQ θ+(∑ i, θ i)^2) :=
      bernoulliPhi_sub_one_le_quadratic p θ hp hp1
    _ ≤ 3*p*(1-p) *
        (SQ θ+(Fintype.card ι : ℝ)*SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)
    _ = _ := by ring

theorem bernoulliPhi_sub_le_sumSquares {ι : Type*} [Fintype ι]
    (p:ℝ) (θ η : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ-BP p η‖ ≤
      (3*p*(1-p)*((Fintype.card ι : ℝ)+1)) *
        (SQ θ+SQ η) := by
  have hrewrite : BP p θ-BP p η =
      (BP p θ-1)-(BP p η-1) := by ring
  rw [hrewrite]
  calc
    _ ≤ ‖BP p θ-1‖ + ‖BP p η-1‖ := norm_sub_le _ _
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

theorem gaussianEnvelope_eq_prod (c:ℝ) (x : ι → ℝ) :
    Real.exp (-c*SQ x) = ∏ i, Real.exp (-c*x i^2) := by
  rw [SQ, Finset.mul_sum, Real.exp_sum]

theorem integrable_gaussianEnvelope (c:ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => Real.exp (-c*SQ x)) := by
  simp_rw [gaussianEnvelope_eq_prod]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc)

theorem integrable_coordinate_quartic_gaussian (c:ℝ) (hc : 0 < c) (j : ι) :
    Integrable (fun x : ι → ℝ => x j^4*Real.exp (-c*SQ x)) := by
  classical
  have hmoment : Integrable (fun t : ℝ => t^4*Real.exp (-c*t^2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (4:ℕ)) (by norm_num))
  have hprod : Integrable (fun x : ι → ℝ =>
      ∏ i, (if i = j then x i^4 else 1)*Real.exp (-c*x i^2)) := by
    apply Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun i t => (if i = j then t^4 else 1)*Real.exp (-c*t^2))
    intro i
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hmoment
    · simpa only [hij, ite_false, one_mul] using integrable_exp_neg_mul_sq hc
  convert hprod using 1
  funext x
  rw [gaussianEnvelope_eq_prod, Finset.prod_mul_distrib]
  simp

theorem integrable_quartic_gaussianEnvelope (c:ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => SQ x^2*Real.exp (-c*SQ x)) := by
  have hsum : Integrable (fun x : ι → ℝ =>
      (Fintype.card ι : ℝ) * ∑ i, x i^4*Real.exp (-c*SQ x)) :=
    (integrable_finsetSum Finset.univ
      (fun i _ => integrable_coordinate_quartic_gaussian c hc i)).const_mul _
  apply hsum.mono'
  · have hcont : Continuous (fun x : ι → ℝ =>
        SQ x^2*Real.exp (-c*SQ x)) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hbound : SQ x^2 ≤
        (Fintype.card ι : ℝ) * ∑ i, x i^4 := by
      calc
        SQ x^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (x i^2)^2 := by
          simpa only [SQ, Finset.card_univ] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => x i^2))
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      SQ x^2*Real.exp (-c*SQ x) ≤
          ((Fintype.card ι : ℝ) * ∑ i, x i^4)*Real.exp (-c*SQ x) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, Finset.sum_mul]

theorem integrable_double_gaussianEnvelope (c:ℝ) (hc : 0 < c) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      (SQ z.1+SQ z.2)^2 *
        Real.exp (-c*(SQ z.1+SQ z.2))) := by
  have hg := integrable_gaussianEnvelope (ι := ι) c hc
  have hq := integrable_quartic_gaussianEnvelope (ι := ι) c hc
  have hmajor : Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      2*((SQ z.1^2*Real.exp (-c*SQ z.1)) *
          Real.exp (-c*SQ z.2) +
        Real.exp (-c*SQ z.1) *
          (SQ z.2^2*Real.exp (-c*SQ z.2)))) :=
    ((hq.mul_prod hg).add (hg.mul_prod hq)).const_mul 2
  apply hmajor.mono'
  · have hcont : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
        (SQ z.1+SQ z.2)^2 *
          Real.exp (-c*(SQ z.1+SQ z.2))) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbound : (SQ z.1+SQ z.2)^2 ≤
        2*(SQ z.1^2+SQ z.2^2) := by
      nlinarith [sq_nonneg (SQ z.1-SQ z.2)]
    calc
      (SQ z.1+SQ z.2)^2 *
          Real.exp (-c*(SQ z.1+SQ z.2)) ≤
        (2*(SQ z.1^2+SQ z.2^2)) *
          Real.exp (-c*(SQ z.1+SQ z.2)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by
        rw [show -c*(SQ z.1+SQ z.2) =
          -c*SQ z.1 + -c*SQ z.2 by ring, Real.exp_add]
        ring

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter
open scoped Topology

theorem complex_power_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n:ℂ)*(f n-1)) atTop (𝓝 c)) :
    Tendsto (fun n => f n^n) atTop (𝓝 (Complex.exp c)) := by
  simpa [add_comm] using
    (Complex.tendsto_one_add_pow_exp_of_tendsto hscaled)

theorem complex_power_pred_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n:ℂ)*(f n-1)) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n => f n^(n-1)) atTop (𝓝 (Complex.exp c)) := by
  have hquot := (complex_power_limit_of_scaled_sub hscaled).div hf (by norm_num)
  simp only [div_one] at hquot
  apply (tendsto_congr' (show (fun n => f n^(n-1)) =ᶠ[atTop]
    (fun n => f n^n/f n) from ?_)).mpr hquot
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hf.eventually_ne (show (1:ℂ) ≠ 0 by norm_num)] with n hn hfn
  have hp := pow_succ (f n) (n-1)
  rw [Nat.sub_add_cancel hn] at hp
  rw [hp]
  exact (mul_div_cancel_right₀ _ hfn).symm

theorem scaled_difference_square_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto (fun n : ℕ => (n:ℂ)*(f n-1)) atTop (𝓝 c))
    (hg : Tendsto (fun n : ℕ => (n:ℂ)*(g n-1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((n:ℂ)*(f n-g n))^2) atTop (𝓝 ((c-d)^2)) := by
  convert (hf.sub hg).pow 2 using 1
  funext n
  congr 1
  ring

theorem scaled_determinant_pointwise_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto f atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 1))
    (hfs : Tendsto (fun n : ℕ => (n:ℂ)*(f n-1)) atTop (𝓝 c))
    (hgs : Tendsto (fun n : ℕ => (n:ℂ)*(g n-1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (f n*g n)^(n-1) *
      ((n:ℂ)*(f n-g n))^2) atTop
      (𝓝 (Complex.exp (c+d)*(c-d)^2)) := by
  have hprod : Tendsto (fun n : ℕ => (n:ℂ)*(f n*g n-1)) atTop
      (𝓝 (c+d)) := by
    convert (hfs.mul hg).add hgs using 1
    · funext n
      ring
    · simp
  have hprod1 : Tendsto (fun n => f n*g n) atTop (𝓝 1) := by
    simpa using hf.mul hg
  exact (complex_power_pred_limit_of_scaled_sub hprod hprod1).mul
    (scaled_difference_square_limit hfs hgs)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def RV {ι : Type*} (n:ℕ) (u : ι → ℝ) : ι → ℝ :=
  fun i => u i/Real.sqrt (n:ℝ)

theorem SRV {ι : Type*} [Fintype ι] (n:ℕ) (u : ι → ℝ) :
    SQ (RV n u) = SQ u/(n:ℝ) := by
  simp only [SQ, RV, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_div]

private noncomputable def RD (ι : Type*) [Fintype ι] (n:ℕ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | (∀ i, |RV n z.1 i| ≤ Real.pi) ∧
       (∀ i, |RV n z.2 i| ≤ Real.pi)}

private noncomputable def RS {ι : Type*} [Fintype ι]
    (p:ℝ) (n:ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p (RV n z.1)*BP p (RV n z.2))^(n-1) *
    ((n:ℂ)*(BP p (RV n z.1) -
      BP p (RV n z.2)))^2

private noncomputable def SF {ι : Type*} [Fintype ι]
    (p:ℝ) (n:ℕ) : ((ι → ℝ) × (ι → ℝ)) → ℂ :=
  (RD ι n).indicator (RS p n)

theorem scaled_phi_difference_norm_le {ι : Type*} [Fintype ι]
    (p:ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n:ℕ) (hn : 1 ≤ n)
    (u w : ι → ℝ) :
    ‖(n:ℂ)*(BP p (RV n u) -
      BP p (RV n w))‖ ≤
      (3*p*(1-p)*((Fintype.card ι : ℝ)+1)) *
        (SQ u+SQ w) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := bernoulliPhi_sub_le_sumSquares p (RV n u) (RV n w) hp hp1
  rw [SRV, SRV] at h
  calc
    _ = (n:ℝ) * ‖BP p (RV n u) -
        BP p (RV n w)‖ := by simp only [norm_mul, Complex.norm_natCast]
    _ ≤ (n:ℝ)*((3*p*(1-p)*((Fintype.card ι : ℝ)+1)) *
        (SQ u/(n:ℝ)+SQ w/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left h hn0.le
    _ = _ := by field_simp

theorem scaled_phi_power_norm_le {ι : Type*} [Fintype ι]
    (p:ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n:ℕ) (hn : 2 ≤ n)
    (u w : ι → ℝ)
    (hu : ∀ i, |RV n u i| ≤ Real.pi)
    (hw : ∀ i, |RV n w i| ≤ Real.pi) :
    ‖(BP p (RV n u) *
      BP p (RV n w))^(n-1)‖ ≤
      Real.exp (-(p*(1-p)/Real.pi^2)*(SQ u+SQ w)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ u+SQ w := by
    unfold SQ
    positivity
  have hleft := bernoulliPhi_norm_le_gaussian p (RV n u) hp hp1 hu
  have hright := bernoulliPhi_norm_le_gaussian p (RV n w) hp hp1 hw
  have hprod : ‖BP p (RV n u) *
      BP p (RV n w)‖ ≤
      Real.exp (-(2*p*(1-p)/Real.pi^2) *
        ((SQ u+SQ w)/(n:ℝ))) := by
    calc
      _ = ‖BP p (RV n u)‖ *
          ‖BP p (RV n w)‖ := norm_mul _ _
      _ ≤ Real.exp (-(2*p*(1-p)/Real.pi^2) *
            SQ (RV n u)) *
          Real.exp (-(2*p*(1-p)/Real.pi^2) *
            SQ (RV n w)) :=
        mul_le_mul hleft hright (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, SRV, SRV]
        congr 1
        ring
  have hratio : 1 ≤ 2*((n-1 : ℕ) : ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ hn0).2
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    linarith
  have hB : 0 ≤ (p*(1-p)/Real.pi^2)*(SQ u+SQ w) :=
    mul_nonneg (div_nonneg (mul_nonneg hp hq) (sq_nonneg _)) hs
  have hexp : ((n-1 : ℕ) : ℝ) *
      (-(2*p*(1-p)/Real.pi^2) *
        ((SQ u+SQ w)/(n:ℝ))) ≤
      -(p*(1-p)/Real.pi^2)*(SQ u+SQ w) := by
    have hmul := mul_le_mul_of_nonneg_right hratio hB
    calc
      _ = -(2*((n-1 : ℕ) : ℝ)/(n:ℝ) *
          (p*(1-p)/Real.pi^2*(SQ u+SQ w))) := by ring
      _ ≤ -(1*(p*(1-p)/Real.pi^2*(SQ u+SQ w))) :=
        neg_le_neg hmul
      _ = _ := by ring
  calc
    _ = ‖BP p (RV n u) *
        BP p (RV n w)‖ ^ (n-1) := norm_pow _ _
    _ ≤ (Real.exp (-(2*p*(1-p)/Real.pi^2) *
        ((SQ u+SQ w)/(n:ℝ))))^(n-1) :=
      pow_le_pow_left₀ (norm_nonneg _) hprod _
    _ = Real.exp (((n-1 : ℕ) : ℝ) *
        (-(2*p*(1-p)/Real.pi^2) *
          ((SQ u+SQ w)/(n:ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexp

theorem scaledFourierIntegrand_norm_le {ι : Type*} [Fintype ι]
    (p:ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n:ℕ) (hn : 2 ≤ n)
    (z : (ι → ℝ) × (ι → ℝ)) :
    ‖SF p n z‖ ≤
      (3*p*(1-p)*((Fintype.card ι : ℝ)+1))^2 *
        (SQ z.1+SQ z.2)^2 *
          Real.exp (-(p*(1-p)/Real.pi^2) *
            (SQ z.1+SQ z.2)) := by
  classical
  by_cases hz : z ∈ RD ι n
  · rw [SF, Set.indicator_of_mem hz, RS,
      norm_mul, norm_pow ((n:ℂ)*(BP p (RV n z.1) -
        BP p (RV n z.2))) 2]
    have hpow := scaled_phi_power_norm_le p hp hp1 n hn z.1 z.2 hz.1 hz.2
    have hdiff := scaled_phi_difference_norm_le p hp hp1 n (by omega) z.1 z.2
    calc
      _ ≤ Real.exp (-(p*(1-p)/Real.pi^2)*(SQ z.1+SQ z.2)) *
          ((3*p*(1-p)*((Fintype.card ι : ℝ)+1)) *
            (SQ z.1+SQ z.2))^2 :=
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

theorem exp_I_cubic_global (t:ℝ) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I +
      (t:ℂ)^2/2‖ ≤ 4 * |t| ^ 3 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_cubic_local t ht).trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have hnorm : ‖(t:ℂ)^2/2‖ = t^2/2 := by
      simp [norm_pow, sq_abs]
    have htriangle :
        ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I +
          (t:ℂ)^2/2‖ ≤ 3*t^2+t^2/2 := by
      calc
        _ ≤ ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I‖ +
            ‖(t:ℂ)^2/2‖ := norm_add_le _ _
        _ ≤ 3*t^2 + ‖(t:ℂ)^2/2‖ :=
          add_le_add (exp_I_quadratic_global t) le_rfl
        _ = _ := by rw [hnorm]
    have hcube : t^2 ≤ |t| ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hlarge (sq_nonneg |t|)
      nlinarith [sq_abs t]
    exact htriangle.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

@[simp] theorem centeredBernoulliFactor_zero (p:ℝ) :
    CB p 0 = 1 := by
  simp [CB, BF]

theorem centeredBernoulliFactor_cubic (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t-1 +
      ((p*(1-p) : ℝ) : ℂ)*(t:ℂ)^2/2‖ ≤ 4 * |t| ^ 3 := by
  let x : ℝ := -p*t
  let y : ℝ := (1-p)*t
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hx : |x| ≤ |t| := by
    dsimp [x]
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    simpa using mul_le_mul_of_nonneg_right hp1 (abs_nonneg t)
  have hy : |y| ≤ |t| := by
    dsimp [y]
    rw [abs_mul, abs_of_nonneg hq]
    simpa using mul_le_mul_of_nonneg_right (by linarith : 1-p ≤ 1) (abs_nonneg t)
  have hRx : ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I +
      (x:ℂ)^2/2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hx 3) (by norm_num))
  have hRy : ‖Complex.exp ((y:ℂ)*Complex.I)-1-(y:ℂ)*Complex.I +
      (y:ℂ)^2/2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hy 3) (by norm_num))
  have hrewrite : CB p t-1 +
      ((p*(1-p) : ℝ) : ℂ)*(t:ℂ)^2/2 =
      ((1-p : ℝ) : ℂ) *
        (Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I+(x:ℂ)^2/2) +
      (p:ℂ) *
        (Complex.exp ((y:ℂ)*Complex.I)-1-(y:ℂ)*Complex.I+(y:ℂ)^2/2) := by
    rw [centeredBernoulliFactor_eq]
    dsimp [x, y]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1-p : ℝ) : ℂ) *
        (Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I+(x:ℂ)^2/2)‖ +
      ‖(p:ℂ) *
        (Complex.exp ((y:ℂ)*Complex.I)-1-(y:ℂ)*Complex.I+(y:ℂ)^2/2)‖ :=
      norm_add_le _ _
    _ = (1-p) * ‖Complex.exp ((x:ℂ)*Complex.I)-1-(x:ℂ)*Complex.I +
        (x:ℂ)^2/2‖ + p * ‖Complex.exp ((y:ℂ)*Complex.I)-1 -
        (y:ℂ)*Complex.I+(y:ℂ)^2/2‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1-p)*(4 * |t| ^ 3)+p*(4 * |t| ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hRx hq) (mul_le_mul_of_nonneg_left hRy hp)
    _ = 4 * |t| ^ 3 := by ring

theorem centeredBernoulliFactor_second_order (p:ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (fun t : ℝ => CB p t-1 +
      ((p*(1-p) : ℝ) : ℂ)*(t:ℂ)^2/2)
      =o[𝓝 0] (fun t : ℝ => (t:ℂ)^2) := by
  have hbig :
      (fun t : ℝ => CB p t-1 +
        ((p*(1-p) : ℝ) : ℂ)*(t:ℂ)^2/2)
        =O[𝓝 0] (fun t : ℝ => (t:ℂ)^3) := by
    apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [] with t
    simpa using centeredBernoulliFactor_cubic p t hp hp1
  have hsmall : (fun t : ℝ => (t:ℂ)^3) =o[𝓝 0] (fun t : ℝ => (t:ℂ)^2) :=
    (isLittleO_pow_pow (𝕜 := ℂ) (by decide : 2 < 3)).comp_tendsto
      (Complex.continuous_ofReal.tendsto 0)
  exact hbig.trans_isLittleO hsmall

theorem tendsto_nat_mul_prod_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1))
    (ha : ∀ i ∈ s, Tendsto (fun n : ℕ => (n:ℂ)*(f i n-1)) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => (n:ℂ)*((∏ i ∈ s, f i n)-1)) atTop (𝓝 (∑ i ∈ s, a i)) := by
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

private def BQ {ι : Type*} [Fintype ι] (p:ℝ) (θ : ι → ℝ) : ℝ :=
  p*(1-p)*(SQ θ+(∑ i, θ i)^2)

@[simp] theorem bernoulliQuadratic_zero {ι : Type*} [Fintype ι] (p:ℝ) :
    BQ p (0 : ι → ℝ) = 0 := by
  simp [BQ, SQ]

theorem bernoulliQuadratic_nonneg {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ BQ p θ := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ θ := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  unfold BQ
  positivity

theorem bernoulliQuadratic_lower {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p*(1-p)*SQ θ ≤ BQ p θ := by
  unfold BQ
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg hp (sub_nonneg.mpr hp1))

theorem bernoulliQuadratic_upper {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    BQ p θ ≤
      (p*(1-p)*((Fintype.card ι : ℝ)+1))*SQ θ := by
  have hsq : (∑ i, θ i)^2 ≤ (Fintype.card ι : ℝ)*SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  unfold BQ
  calc
    _ ≤ p*(1-p)*(SQ θ+(Fintype.card ι : ℝ)*SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq)
        (mul_nonneg hp (sub_nonneg.mpr hp1))
    _ = _ := by ring

theorem bernoulliQuadratic_pos_of_ne_zero {ι : Type*} [Fintype ι]
    (p:ℝ) (θ : ι → ℝ) (hp : 0 < p) (hp1 : p < 1) (hθ : θ ≠ 0) :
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

theorem continuous_bernoulliQuadratic {ι : Type*} [Fintype ι] (p:ℝ) :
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

@[simp] theorem bernoulliFactor_zero (p:ℝ) : BF p 0 = 1 := by
  unfold BF
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  ring

@[simp] theorem bernoulliPhi_zero {ι : Type*} [Fintype ι] (p:ℝ) :
    BP p (0 : ι → ℝ) = 1 := by
  simp [BP]

theorem continuous_centeredBernoulliFactor (p:ℝ) :
    Continuous (CB p) := by
  unfold CB BF
  fun_prop

theorem tendsto_div_sqrt_nat (u:ℝ) :
    Tendsto (fun n : ℕ => u/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds.mul h)

theorem nat_mul_div_sqrt_sq (u:ℝ) (n:ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(u/Real.sqrt (n:ℝ))^2 = u^2 := by
  have hnpos : (0:ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hnpos.ne']

theorem centeredBernoulliFactor_scaled_limit (p u : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℂ) *
      (CB p (u/Real.sqrt (n:ℝ))-1)) atTop
      (𝓝 (-(((p*(1-p) : ℝ) : ℂ)*(u:ℂ)^2/2))) := by
  by_cases hu : u = 0
  · subst u
    simp
  let t : ℕ → ℝ := fun n => u/Real.sqrt (n:ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_div_sqrt_nat u
  have herr : Tendsto (fun n : ℕ =>
      (CB p (t n)-1 +
        ((p*(1-p) : ℝ) : ℂ)*(t n : ℂ)^2/2)/(t n : ℂ)^2)
      atTop (𝓝 0) :=
    ((centeredBernoulliFactor_second_order p hp hp1).tendsto_div_nhds_zero).comp ht
  have hlim : Tendsto (fun n : ℕ => (u:ℂ)^2 *
      ((CB p (t n)-1 +
        ((p*(1-p) : ℝ) : ℂ)*(t n : ℂ)^2/2)/(t n : ℂ)^2) -
        ((p*(1-p) : ℝ) : ℂ)*(u:ℂ)^2/2) atTop
      (𝓝 (-(((p*(1-p) : ℝ) : ℂ)*(u:ℂ)^2/2))) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds.mul herr).sub tendsto_const_nhds)
  apply (tendsto_congr' ?_).mpr hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnpos : (0:ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have htne : t n ≠ 0 := div_ne_zero hu (Real.sqrt_pos.mpr hnpos).ne'
  have htneC : (t n : ℂ) ≠ 0 := by exact_mod_cast htne
  have hsq : (n:ℂ)*(t n : ℂ)^2 = (u:ℂ)^2 := by
    exact_mod_cast nat_mul_div_sqrt_sq u n hn
  change (n:ℂ)*(CB p (t n)-1) = _
  rw [← hsq]
  field_simp [htneC]
  ring

theorem bernoulliPhases_div {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (s:ℝ) (i : Option ι) :
    BPs (fun j => u j/s) i = BPs u i/s := by
  cases i with
  | none => simp only [BPs, div_eq_mul_inv, ← Finset.sum_mul, neg_mul]
  | some i => rfl

theorem bernoulliPhi_tendsto_scaled {ι : Type*} [Fintype ι]
    (p:ℝ) (u : ι → ℝ) :
    Tendsto (fun n : ℕ => BP p (fun i => u i/Real.sqrt (n:ℝ)))
      atTop (𝓝 1) := by
  have hscale : Tendsto (fun n : ℕ => fun i => u i/Real.sqrt (n:ℝ))
      atTop (𝓝 (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_div_sqrt_nat (u i))
  simpa only [Function.comp_def, bernoulliPhi_zero] using
    ((continuous_bernoulliPhi p).tendsto 0).comp hscale

theorem bernoulliPhi_scaled_sub_limit {ι : Type*} [Fintype ι]
    (p:ℝ) (u : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℂ) *
      (BP p (fun i => u i/Real.sqrt (n:ℝ))-1)) atTop
      (𝓝 (-((BQ p u : ℝ) : ℂ)/2)) := by
  classical
  let f : Option ι → ℕ → ℂ := fun i n =>
    CB p (BPs u i/Real.sqrt (n:ℝ))
  let a : Option ι → ℂ := fun i =>
    -(((p*(1-p) : ℝ) : ℂ)*(BPs u i : ℂ)^2/2)
  have hf : ∀ i ∈ (Finset.univ : Finset (Option ι)), Tendsto (f i) atTop (𝓝 1) := by
    intro i hi
    dsimp [f]
    simpa only [Function.comp_def, centeredBernoulliFactor_zero] using
      ((continuous_centeredBernoulliFactor p).tendsto 0).comp
        (tendsto_div_sqrt_nat (BPs u i))
  have ha : ∀ i ∈ (Finset.univ : Finset (Option ι)),
      Tendsto (fun n : ℕ => (n:ℂ)*(f i n-1)) atTop (𝓝 (a i)) := by
    intro i hi
    exact centeredBernoulliFactor_scaled_limit p (BPs u i) hp hp1
  have hlim := tendsto_nat_mul_prod_sub_one Finset.univ f a hf ha
  have hsumSquares : (∑ i : Option ι, (BPs u i)^2) =
      SQ u+(∑ i, u i)^2 := by
    rw [Fintype.sum_option]
    simp only [BPs, neg_sq, SQ]
    ring
  have hsum : (∑ i : Option ι, a i) = -((BQ p u : ℝ) : ℂ)/2 := by
    dsimp [a]
    calc
      _ = (-((p*(1-p) : ℝ) : ℂ)/2) *
          (∑ i : Option ι, (BPs u i : ℂ)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (-((p*(1-p) : ℝ) : ℂ)/2) *
          ((SQ u+(∑ i, u i)^2 : ℝ) : ℂ) := by
        congr 1
        exact_mod_cast hsumSquares
      _ = _ := by
        unfold BQ
        push_cast
        ring
  rw [hsum] at hlim
  have hprod (n:ℕ) :
      BP p (fun i => u i/Real.sqrt (n:ℝ)) =
        ∏ i : Option ι, f i n := by
    rw [bernoulliPhi_eq_prod_centered]
    apply Finset.prod_congr rfl
    intro i hi
    rw [bernoulliPhases_div]
  apply (tendsto_congr' ?_).mpr hlim
  exact Eventually.of_forall (fun n => congrArg (fun z : ℂ => (n:ℂ)*(z-1)) (hprod n))

end GPBeta.Glasby

end

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private def GI (p:ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  Real.exp (-(BQ p z.1+BQ p z.2)/2) *
    (BQ p z.1-BQ p z.2)^2

theorem gaussianLimitIntegrand_nonneg (p:ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    0 ≤ GI p z := by
  unfold GI
  positivity

theorem continuous_gaussianLimitIntegrand (p:ℝ) :
    Continuous (GI (ι := ι) p) := by
  unfold GI BQ SQ
  fun_prop

theorem integrable_gaussianLimitIntegrand (p:ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Integrable (GI (ι := ι) p) := by
  let v : ℝ := p*(1-p)
  let K : ℝ := v*((Fintype.card ι : ℝ)+1)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmajor := (integrable_double_gaussianEnvelope (ι := ι) (v/2)
    (by positivity)).const_mul (K^2)
  apply hmajor.mono'
  · exact (continuous_gaussianLimitIntegrand p).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianLimitIntegrand_nonneg p z)]
    have hu0 := bernoulliQuadratic_nonneg p z.1 hp.le hp1.le
    have hw0 := bernoulliQuadratic_nonneg p z.2 hp.le hp1.le
    have hsu : 0 ≤ SQ z.1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsw : 0 ≤ SQ z.2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hlu : v*SQ z.1 ≤ BQ p z.1 :=
      bernoulliQuadratic_lower p z.1 hp.le hp1.le
    have hlw : v*SQ z.2 ≤ BQ p z.2 :=
      bernoulliQuadratic_lower p z.2 hp.le hp1.le
    have hhu : BQ p z.1 ≤ K*SQ z.1 :=
      bernoulliQuadratic_upper p z.1 hp.le hp1.le
    have hhw : BQ p z.2 ≤ K*SQ z.2 :=
      bernoulliQuadratic_upper p z.2 hp.le hp1.le
    have hsum : BQ p z.1+BQ p z.2 ≤
        K*(SQ z.1+SQ z.2) := by nlinarith
    have hsq : (BQ p z.1-BQ p z.2)^2 ≤
        K^2*(SQ z.1+SQ z.2)^2 := by
      calc
        _ ≤ (BQ p z.1+BQ p z.2)^2 := by
          nlinarith [mul_nonneg hu0 hw0]
        _ ≤ (K*(SQ z.1+SQ z.2))^2 :=
          (sq_le_sq₀ (add_nonneg hu0 hw0) (by positivity)).2 hsum
        _ = _ := by ring
    have hexp :
        Real.exp (-(BQ p z.1+BQ p z.2)/2) ≤
        Real.exp (-(v/2)*(SQ z.1+SQ z.2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      GI p z ≤
          Real.exp (-(v/2)*(SQ z.1+SQ z.2)) *
            (K^2*(SQ z.1+SQ z.2)^2) :=
        mul_le_mul hexp hsq (sq_nonneg _) (Real.exp_pos _).le
      _ = K^2*((SQ z.1+SQ z.2)^2 *
          Real.exp (-(v/2)*(SQ z.1+SQ z.2))) := by ring

theorem gaussian_limit_integral_pos [Nonempty ι] (p:ℝ) (hp : 0 < p) (hp1 : p < 1) :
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

theorem rescaledDoubleCube_measurableSet (n:ℕ) :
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

theorem scaledFourierIntegrand_aestronglyMeasurable (p:ℝ) (n:ℕ) :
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
    have hlt := h.eventually_lt_const (show |(0:ℝ)| < Real.pi by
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

theorem rawScaledDeterminantIntegrand_tendsto (p:ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => RS p n z) atTop
      (𝓝 ((GI p z : ℂ)/4)) := by
  have h := scaled_determinant_pointwise_limit
    (bernoulliPhi_tendsto_scaled p z.1) (bernoulliPhi_tendsto_scaled p z.2)
    (bernoulliPhi_scaled_sub_limit p z.1 hp hp1)
    (bernoulliPhi_scaled_sub_limit p z.2 hp hp1)
  have hvalue :
      Complex.exp (-((BQ p z.1 : ℝ) : ℂ)/2 +
          -((BQ p z.2 : ℝ) : ℂ)/2) *
        (-((BQ p z.1 : ℝ) : ℂ)/2 -
          -((BQ p z.2 : ℝ) : ℂ)/2)^2 =
      (GI p z : ℂ)/4 := by
    rw [show -((BQ p z.1 : ℝ) : ℂ)/2 +
        -((BQ p z.2 : ℝ) : ℂ)/2 =
        ((-(BQ p z.1+BQ p z.2)/2 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_exp]
    unfold GI
    push_cast
    ring
  rw [hvalue] at h
  exact h

theorem scaledFourierIntegrand_tendsto (p:ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => SF p n z) atTop
      (𝓝 ((GI p z : ℂ)/4)) := by
  apply (tendsto_congr' ?_).mpr (rawScaledDeterminantIntegrand_tendsto p hp hp1 z)
  exact (eventually_mem_rescaledDoubleCube z).mono fun n hn => by
    simp only [SF, Set.indicator_of_mem hn]

theorem integral_scaledFourierIntegrand_tendsto (p:ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => ∫ z : (ι → ℝ) × (ι → ℝ), SF p n z)
      atTop (𝓝 (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ)/4)) := by
  let c : ℝ := p*(1-p)/Real.pi^2
  let K : ℝ := 3*p*(1-p)*((Fintype.card ι : ℝ)+1)
  let H : ((ι → ℝ) × (ι → ℝ)) → ℝ := fun z =>
    K^2*(SQ z.1+SQ z.2)^2 *
      Real.exp (-c*(SQ z.1+SQ z.2))
  have hc : 0 < c := div_pos (mul_pos hp (sub_pos.mpr hp1))
    (sq_pos_of_pos Real.pi_pos)
  have hint : Integrable H := by
    have h := (integrable_double_gaussianEnvelope (ι := ι) c hc).const_mul (K^2)
    simpa only [H, mul_assoc] using h
  apply tendsto_integral_filter_of_dominated_convergence H
  · exact Eventually.of_forall (scaledFourierIntegrand_aestronglyMeasurable p)
  · exact (eventually_ge_atTop (2:ℕ)).mono fun n hn =>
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

theorem integral_gaussian_limit_div_four {p : ℝ} :
    (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ)/4) =
      (((∫ z : (ι → ℝ) × (ι → ℝ), GI p z)/4 : ℝ) : ℂ) := by
  rw [integral_div, integral_complex_ofReal]
  push_cast
  rfl

theorem integral_scaledFourierIntegrand_re_tendsto (p:ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ =>
      (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re)
      atTop (𝓝 ((∫ z : (ι → ℝ) × (ι → ℝ), GI p z)/4)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (integral_scaledFourierIntegrand_tendsto (ι := ι) p hp hp1)
  rw [integral_gaussian_limit_div_four] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using h

theorem eventually_pos_re_integral_scaledFourierIntegrand [Nonempty ι]
    (p:ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re := by
  have hpositive : 0 <
      (∫ z : (ι → ℝ) × (ι → ℝ), GI p z)/4 :=
    div_pos (gaussian_limit_integral_pos p hp hp1) (by norm_num)
  exact (integral_scaledFourierIntegrand_re_tendsto p hp hp1).eventually_const_lt hpositive

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

open MeasureTheory

theorem doubleCoordinate_finrank (d:ℕ) :
    Module.finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2*d := by
  simp [Module.finrank_prod, two_mul]

theorem sqrt_pow_double_dimension (n d : ℕ) :
    (Real.sqrt (n:ℝ))^(2*d) = (n:ℝ)^d := by
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem integral_rescale_sqrt (d n : ℕ)
    (f : ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), f ((Real.sqrt (n:ℝ))⁻¹ • z)) =
      (n:ℝ)^d • ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  have : Measure.IsAddHaarMeasure
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
    infer_instance
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) f (Real.sqrt_nonneg (n:ℝ))
  simpa only [doubleCoordinate_finrank, sqrt_pow_double_dimension] using h

end GPBeta.Glasby

end

section

noncomputable section

namespace GPBeta.Glasby

open MeasureTheory Set
open scoped BigOperators

private def BW (n:ℕ) (p:ℝ) (k:ℕ) : ℝ :=
  (n.choose k : ℝ)*p^k*(1-p)^(n-k)

private def FC (d:ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)

theorem fourierCube_isCompact (d:ℕ) : IsCompact (FC d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem integral_integer_character (k:ℤ) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      Complex.exp ((k:ℂ)*(t:ℂ)*Complex.I)) =
      if k = 0 then (2*Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · rw [if_neg hk]
    have hki : (k:ℂ)*Complex.I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hre : (fun t : ℝ => Complex.exp ((k:ℂ)*(t:ℂ)*Complex.I)) =
        fun t : ℝ => Complex.exp (((k:ℂ)*Complex.I)*(t:ℂ)) := by
      funext t
      congr 1
      ring
    rw [hre, integral_exp_mul_complex hki]
    have hend : Complex.exp (((k:ℂ)*Complex.I)*(Real.pi : ℂ)) =
        Complex.exp (((k:ℂ)*Complex.I)*((-Real.pi : ℝ) : ℂ)) := by
      rw [show ((k:ℂ)*Complex.I)*(Real.pi : ℂ) =
        ((k:ℂ)*(Real.pi : ℂ))*Complex.I by ring]
      rw [show ((k:ℂ)*Complex.I)*((-Real.pi : ℝ) : ℂ) =
        (-((k:ℂ)*(Real.pi : ℂ)))*Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.sin_int_mul_pi,
        neg_zero, zero_mul, add_zero]
    rw [hend, sub_self, zero_div]

theorem bernoulliFactor_pow_expansion (p t : ℝ) (n:ℕ) :
    BF p t^n =
      ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ) *
        Complex.exp ((k:ℂ)*(t:ℂ)*Complex.I) := by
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
    BF p t^n *
        Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I) =
      ∑ j ∈ Finset.range (n+1), (BW n p j : ℂ) *
        Complex.exp ((((j:ℤ)-(k:ℤ) : ℤ) : ℂ)*(t:ℂ)*Complex.I) := by
  rw [bernoulliFactor_pow_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem integral_bernoulliFactor_pow_twist (p:ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      BF p t^n *
        Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I)) =
      (2*Real.pi : ℂ)*(BW n p k : ℂ) := by
  simp_rw [bernoulliFactor_pow_twist_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_integer_character]
    have hk' : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    simp [sub_eq_zero, hk', mul_comm]
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

theorem setIntegral_bernoulliFactor_pow_twist (p:ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi,
      BF p t^n *
        Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I)) =
      (2*Real.pi : ℂ)*(BW n p k : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact integral_bernoulliFactor_pow_twist p n k hk

theorem fourierCube_integral_prod (d:ℕ) (f : ℝ → ℂ) :
    (∫ θ : Fin d → ℝ in FC d, ∏ i, f (θ i)) =
      (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi, f t)^d := by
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

theorem bernoulliPhi_pow_expansion (d:ℕ) (p:ℝ) (θ : Fin d → ℝ) (n:ℕ) :
    BP p θ^n =
      ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i)^n *
          Complex.exp (-(k:ℂ)*(θ i : ℂ)*Complex.I)) := by
  unfold BP
  rw [mul_pow, ← Finset.prod_pow, bernoulliFactor_pow_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : Complex.exp ((k:ℂ)*((-∑ i, θ i : ℝ) : ℂ)*Complex.I) =
      ∏ i : Fin d, Complex.exp (-(k:ℂ)*(θ i : ℂ)*Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [hexp, Finset.prod_mul_distrib]
  ring

theorem integral_bernoulliPhi_pow (d n : ℕ) (p:ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ^n) =
      (2*Real.pi : ℂ)^d *
        ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ)^(d+1) := by
  have hexpand :
      (∫ θ : Fin d → ℝ in FC d, BP p θ^n) =
        ∫ θ : Fin d → ℝ in FC d,
          ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i)^n *
              Complex.exp (-(k:ℂ)*(θ i : ℂ)*Complex.I)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun θ => bernoulliPhi_pow_expansion d p θ n)
  rw [hexpand, integral_finsetSum]
  · calc
      (∑ k ∈ Finset.range (n+1),
          ∫ θ : Fin d → ℝ in FC d, (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i)^n *
              Complex.exp (-(k:ℂ)*(θ i : ℂ)*Complex.I))) =
          ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ) *
            ((2*Real.pi : ℂ)*(BW n p k : ℂ))^d := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [integral_const_mul, fourierCube_integral_prod d
            (fun t : ℝ => BF p t^n *
              Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I)),
          setIntegral_bernoulliFactor_pow_twist p n k
            (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      _ = (2*Real.pi : ℂ)^d *
          ∑ k ∈ Finset.range (n+1), (BW n p k : ℂ)^(d+1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_pow, pow_succ]
        ring
  · intro k hk
    have hcont : Continuous (fun θ : Fin d → ℝ => (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i)^n *
          Complex.exp (-(k:ℂ)*(θ i : ℂ)*Complex.I))) := by
      unfold BF
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem binomialWeight_normalized (n k : ℕ) (a:ℝ)
    (ha : 0 < a) (hk : k ≤ n) :
    BW n (a/(1+a)) k =
      ((n.choose k : ℝ)*a^k)/(1+a)^n := by
  have hb : 1+a ≠ 0 := by linarith
  have hs : 1-a/(1+a) = 1/(1+a) := by
    field_simp
    ring
  unfold BW
  rw [hs, div_pow, div_pow, one_pow]
  have hden : (1+a)^k*(1+a)^(n-k) = (1+a)^n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hden]
  field_simp [hb]

theorem sum_binomialWeight_pow (d n : ℕ) (a:ℝ) (ha : 0 < a) :
    (∑ k ∈ Finset.range (n+1), BW n (a/(1+a)) k^(d+1)) =
      DN (d+1) a n/(1+a)^((d+1)*n) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1),
        term n (d+1) a k/(1+a)^((d+1)*n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [binomialWeight_normalized n k a ha
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), div_pow, ← pow_mul,
        Nat.mul_comm n (d+1)]
      rfl
    _ = DN (d+1) a n/(1+a)^((d+1)*n) := by
      rw [← Finset.sum_div]
      rfl

theorem denominator_fourier_identity (d n : ℕ) (a:ℝ) (ha : 0 < a) :
    ((DN (d+1) a n/(1+a)^((d+1)*n) : ℝ) : ℂ) =
      (∫ θ : Fin d → ℝ in FC d,
        BP (a/(1+a)) θ^n)/(2*Real.pi : ℂ)^d := by
  have hs : (∑ k ∈ Finset.range (n+1),
      (BW n (a/(1+a)) k : ℂ)^(d+1)) =
      ((DN (d+1) a n/(1+a)^((d+1)*n) : ℝ) : ℂ) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)) (sum_binomialWeight_pow d n a ha)
    simpa using h
  have hi := integral_bernoulliPhi_pow d n (a/(1+a))
  rw [hs] at hi
  have hpi : (2*Real.pi : ℂ)^d ≠ 0 := by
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
    (p:ℝ) (n:ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p z.1*BP p z.2)^(n-1) *
    (BP p z.1-BP p z.2)^2

private def CF (d n : ℕ) (p:ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ :=
  (FC d ×ˢ FC d).indicator (UD p n)

theorem RVeq {ι : Type*} (n:ℕ) (u : ι → ℝ) :
    RV n u = (Real.sqrt (n:ℝ))⁻¹ • u := by
  ext i
  simp [RV, div_eq_mul_inv, smul_eq_mul, mul_comm]

theorem rescaledDoubleCube_eq_preimage (d n : ℕ) :
    RD (Fin d) n =
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (Real.sqrt (n:ℝ))⁻¹ • z) ⁻¹'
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
    ((Real.sqrt (n:ℝ))⁻¹ • z.1 ∈ FC d ∧
      (Real.sqrt (n:ℝ))⁻¹ • z.2 ∈ FC d)
  rw [hc, hc, RVeq n z.1, RVeq n z.2]

theorem scaledFourierIntegrand_eq_cube_rescale (d n : ℕ) (p:ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    SF p n z = (n:ℂ)^2 *
      CF d n p ((Real.sqrt (n:ℝ))⁻¹ • z) := by
  classical
  have hmem : z ∈ RD (Fin d) n ↔
      (Real.sqrt (n:ℝ))⁻¹ • z ∈ FC d ×ˢ FC d := by
    rw [rescaledDoubleCube_eq_preimage]
    rfl
  by_cases hz : z ∈ RD (Fin d) n
  · have hz' := hmem.mp hz
    rw [SF, Set.indicator_of_mem hz,
      CF, Set.indicator_of_mem hz']
    have hscale : (Real.sqrt (n:ℝ))⁻¹ • z =
        (RV n z.1, RV n z.2) := by
      rw [RVeq, RVeq]
      rfl
    rw [hscale]
    dsimp [RS, UD]
    rw [mul_pow]
    ring
  · have hz' : (Real.sqrt (n:ℝ))⁻¹ • z ∉ FC d ×ˢ FC d :=
      fun h => hz (hmem.mpr h)
    rw [SF, Set.indicator_of_notMem hz,
      CF, Set.indicator_of_notMem hz', mul_zero]

theorem integral_scaledFourierIntegrand_eq (d n : ℕ) (p:ℝ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
      (n:ℂ)^(d+2) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1*BP p z.2)^(n-1) *
            (BP p z.1-BP p z.2)^2 := by
  have hS : MeasurableSet (FC d ×ˢ FC d) :=
    (fourierCube_isCompact d).measurableSet.prod (fourierCube_isCompact d).measurableSet
  calc
    _ = (n:ℂ)^2 *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ),
          CF d n p ((Real.sqrt (n:ℝ))⁻¹ • z) := by
      simp_rw [scaledFourierIntegrand_eq_cube_rescale]
      rw [integral_const_mul]
    _ = (n:ℂ)^(d+2) *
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
    (hφ : ∀ k : ℕ, Integrable (fun x => φ x^k) μ) (n:ℕ) :
    (∫ x, φ x^n ∂μ)*(∫ x, φ x^(n+2) ∂μ) -
        (∫ x, φ x^(n+1) ∂μ)^2 =
      (1/2 : ℂ) * ∫ z : α × α,
        (φ z.1*φ z.2)^n*(φ z.1-φ z.2)^2 ∂μ.prod μ := by
  have hleft := (hφ (n+2)).mul_prod (hφ n)
  have hright := (hφ n).mul_prod (hφ (n+2))
  have hmiddle := ((hφ (n+1)).mul_prod (hφ (n+1))).const_mul (2:ℂ)
  have halgebra : (fun z : α × α =>
      (φ z.1*φ z.2)^n*(φ z.1-φ z.2)^2) =
      fun z => (φ z.1^(n+2)*φ z.2^n+φ z.1^n*φ z.2^(n+2)) -
        2*(φ z.1^(n+1)*φ z.2^(n+1)) := by
    funext z
    simp only [mul_pow, pow_succ]
    ring
  have hsub :
      (∫ z : α × α, (φ z.1^(n+2)*φ z.2^n +
        φ z.1^n*φ z.2^(n+2)) -
        2*(φ z.1^(n+1)*φ z.2^(n+1)) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1^(n+2)*φ z.2^n +
        φ z.1^n*φ z.2^(n+2) ∂μ.prod μ) -
      ∫ z : α × α, 2*(φ z.1^(n+1)*φ z.2^(n+1)) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_sub (hleft.add hright) hmiddle
  have hadd : (∫ z : α × α, φ z.1^(n+2)*φ z.2^n +
        φ z.1^n*φ z.2^(n+2) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1^(n+2)*φ z.2^n ∂μ.prod μ) +
      ∫ z : α × α, φ z.1^n*φ z.2^(n+2) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_add hleft hright
  rw [halgebra, hsub, hadd, integral_const_mul,
    integral_prod_mul (fun x => φ x^(n+2)) (fun y => φ y^n),
    integral_prod_mul (fun x => φ x^n) (fun y => φ y^(n+2)),
    integral_prod_mul (fun x => φ x^(n+1)) (fun y => φ y^(n+1))]
  ring

theorem bernoulliPhi_pow_integrableOn (d:ℕ) (p:ℝ) (n:ℕ) :
    IntegrableOn (fun θ : Fin d → ℝ => BP p θ^n) (FC d) := by
  have hcont : Continuous (fun θ : Fin d → ℝ => BP p θ^n) := by
    unfold BP BF
    fun_prop
  exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem bernoulliPhi_integral_determinant (d n : ℕ) (p:ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ^n) *
        (∫ θ : Fin d → ℝ in FC d, BP p θ^(n+2)) -
        (∫ θ : Fin d → ℝ in FC d, BP p θ^(n+1))^2 =
      (1/2 : ℂ) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1*BP p z.2)^n *
            (BP p z.1-BP p z.2)^2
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

private def ND (l:ℕ) (a:ℝ) (n:ℕ) : ℝ :=
  DN l a n/(1+a)^(l*n)

private def CD (d:ℕ) (p:ℝ) (n:ℕ) : ℂ :=
  ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
    (BP p z.1*BP p z.2)^(n-1) *
      (BP p z.1-BP p z.2)^2
    ∂(volume : Measure (Fin d → ℝ)).prod volume

theorem normalizedDenominator_pos (l:ℕ) (a:ℝ) (ha : 0 < a) (n:ℕ) :
    0 < ND l a n := by
  exact div_pos (DP l a ha.le n) (pow_pos (by linarith) _)

theorem normalizedDenominator_fourier_determinant (d n : ℕ) (a:ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ((ND (d+1) a (n-1) *
        ND (d+1) a (n+1) -
        ND (d+1) a n^2 : ℝ) : ℂ) =
      (1/(2*(2*Real.pi : ℂ)^(2*d))) *
        CD d (a/(1+a)) n := by
  let p : ℝ := a/(1+a)
  let I : ℕ → ℂ := fun k =>
    ∫ θ : Fin d → ℝ in FC d, BP p θ^k
  let J : ℂ := CD d p n
  have hA (k:ℕ) : (ND (d+1) a k : ℂ) =
      I k/(2*Real.pi : ℂ)^d := by
    simpa only [ND, I, p] using denominator_fourier_identity d k a ha
  have he1 : n-1+1 = n := Nat.sub_add_cancel hn
  have he2 : n-1+2 = n+1 := by omega
  have hdet : I (n-1)*I (n+1)-I n^2 = (1/2 : ℂ)*J := by
    have h := bernoulliPhi_integral_determinant d (n-1) p
    simpa only [I, J, CD, he1, he2] using h
  have hpow : ((2*Real.pi : ℂ)^d)^2 = (2*Real.pi : ℂ)^(2*d) := by
    rw [← pow_mul]
    congr 1
    omega
  change ((ND (d+1) a (n-1) *
        ND (d+1) a (n+1) -
        ND (d+1) a n^2 : ℝ) : ℂ) =
      (1/(2*(2*Real.pi : ℂ)^(2*d)))*J
  push_cast
  rw [hA (n-1), hA (n+1), hA n, div_mul_div_comm, div_pow,
    ← pow_two, ← sub_div, hdet, hpow]
  calc
    ((1/2 : ℂ)*J)/(2*Real.pi : ℂ)^(2*d) =
        (J/2)/(2*Real.pi : ℂ)^(2*d) := by congr 1; ring
    _ = J/(2*(2*Real.pi : ℂ)^(2*d)) := div_div _ _ _
    _ = (1/(2*(2*Real.pi : ℂ)^(2*d)))*J := by ring

theorem normalizedDenominator_fourier_determinant_re (d n : ℕ) (a:ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ND (d+1) a (n-1) *
        ND (d+1) a (n+1) -
        ND (d+1) a n^2 =
      (1/(2*(2*Real.pi)^(2*d))) *
        (CD d (a/(1+a)) n).re := by
  have hc : (((1/(2*(2*Real.pi)^(2*d)) : ℝ)) : ℂ) =
      1/(2*(2*Real.pi : ℂ)^(2*d)) := by
    push_cast
    rfl
  have h := normalizedDenominator_fourier_determinant d n a ha hn
  rw [← hc] at h
  have hre := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

theorem denominator_determinant_eq_normalized (l n : ℕ) (a:ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    DN l a (n-1)*DN l a (n+1)-DN l a n^2 =
      (1+a)^(2*l*n) *
        (ND l a (n-1)*ND l a (n+1) -
          ND l a n^2) := by
  have hb : 1+a ≠ 0 := by linarith
  have hD (k:ℕ) : DN l a k =
      ND l a k*(1+a)^(l*k) := by
    exact (div_mul_cancel₀ (DN l a k) (pow_ne_zero _ hb)).symm
  have he : (n-1)+(n+1) = 2*n := by omega
  have hexp : l*(n-1)+l*(n+1) = 2*l*n := by
    calc
      _ = l*((n-1)+(n+1)) := by ring
      _ = l*(2*n) := by rw [he]
      _ = _ := by ring
  have hprod : (1+a)^(l*(n-1))*(1+a)^(l*(n+1)) =
      (1+a)^(2*l*n) := by rw [← pow_add, hexp]
  have hsq : ((1+a)^(l*n))^2 = (1+a)^(2*l*n) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hD (n-1), hD (n+1), hD n]
  calc
    _ = (ND l a (n-1)*ND l a (n+1)) *
        ((1+a)^(l*(n-1))*(1+a)^(l*(n+1))) -
        ND l a n^2*((1+a)^(l*n))^2 := by ring
    _ = _ := by rw [hprod, hsq]; ring

theorem denominator_strict_logConvex_of_normalized (l n : ℕ) (a:ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < ND l a (n-1)*ND l a (n+1) -
      ND l a n^2) :
    DN l a n^2 < DN l a (n-1)*DN l a (n+1) := by
  have h := mul_pos (pow_pos (show 0 < 1+a by linarith) (2*l*n)) hpos
  rw [← denominator_determinant_eq_normalized l n a ha hn] at h
  exact sub_pos.mp h

theorem denominator_strict_logConvex_of_cube_integral_re_pos (d n : ℕ) (a:ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < (CD d (a/(1+a)) n).re) :
    DN (d+1) a n^2 <
      DN (d+1) a (n-1)*DN (d+1) a (n+1) := by
  apply denominator_strict_logConvex_of_normalized (d+1) n a ha hn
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
    (d n : ℕ) (p:ℝ) (hn : 1 ≤ n)
    (hpos : 0 < (∫ z : (Fin d → ℝ) × (Fin d → ℝ),
      SF p n z).re) :
    0 < (CD d p n).re := by
  have hscale :
      (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
        (((n:ℝ)^(d+2) : ℝ) : ℂ)*CD d p n := by
    simpa only [Measure.volume_eq_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
      CD] using integral_scaledFourierIntegrand_eq d n p
  have hre := congrArg Complex.re hscale
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (mul_pos_iff_of_pos_left (pow_pos hn0 (d+2))).mp
  rwa [← hre]

theorem denominator_eventually_strict_logConvex_succ
    (d:ℕ) (hd : 1 ≤ d) (a:ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN (d+1) a n^2 <
        DN (d+1) a (n-1)*DN (d+1) a (n+1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < a/(1+a) := div_pos ha (by linarith)
  have hp1 : a/(1+a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsign := eventually_pos_re_integral_scaledFourierIntegrand
    (ι := Fin d) (a/(1+a)) hp hp1
  filter_upwards [hsign, eventually_ge_atTop (1:ℕ)] with n hn hn1
  exact denominator_strict_logConvex_of_cube_integral_re_pos d n a ha hn1
    (cubeDeterminantIntegral_re_pos_of_scaled_integral_re_pos
      d n (a/(1+a)) hn1 hn)

theorem denominator_eventually_strict_logConvex
    (l:ℕ) (hl : 2 ≤ l) (a:ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n^2 <
        DN l a (n-1)*DN l a (n+1) := by
  have hl' : l-1+1 = l := by omega
  simpa only [hl'] using
    denominator_eventually_strict_logConvex_succ (l-1) (by omega) a ha

theorem denominator_eventually_logConvex
    (l:ℕ) (hl : 2 ≤ l) (a:ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n^2 ≤
        DN l a (n-1)*DN l a (n+1) :=
  (denominator_eventually_strict_logConvex l hl a ha).mono fun _ hn => hn.le

theorem denominator_strict_logConvex_from
    (l:ℕ) (hl : 2 ≤ l) (a:ℝ) (ha : 0 < a) :
    ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
      DN l a n^2 <
        DN l a (n-1)*DN l a (n+1) := by
  exact eventually_atTop.1 (denominator_eventually_strict_logConvex l hl a ha)

end GPBeta.Glasby

end

section

namespace GPBeta.Glasby

theorem byun_poznanovic_conjecture_b : ConjectureB := by
  exact conjectureB_of_eventual_denominator_logConvex
    (fun l hl a ha => denominator_eventually_logConvex l hl a ha)

theorem powered_binomial_ratio_eventual_logConcavity
    (l:ℕ) (hl : 1 ≤ l) (a:ℝ) (ha : 0 < a) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ r : ℕ, 1 ≤ r → r < m →
      ratio m l a (r-1)*ratio m l a (r+1) ≤ ratio m l a r^2 := by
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

private noncomputable def binomP (n:ℕ) (α:ℝ) (i:ℕ) : ℝ :=
  (n.choose i : ℝ)*α^i*(1-α)^(n-i)

private noncomputable def paramP (a:ℝ) : ℝ := a/(1+a)
private noncomputable def paramQ (a:ℝ) : ℝ := 1/(1+a)
private noncomputable def paramT (a:ℝ) : ℝ := a/(1+2*a)

private noncomputable def normNum (m l : ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  ∑ i ∈ range (r+1), binomP m (paramT a) i^l*(paramQ a)^((r-i)*l)

private noncomputable def normDen (l:ℕ) (a:ℝ) (r:ℕ) : ℝ :=
  ∑ i ∈ range (r+1), binomP r (paramP a) i^l

private noncomputable def asymNorm (m l : ℕ) (a:ℝ) : ℝ :=
  ((1 / √(2*π*m*(paramT a*(1-paramT a))))^l *
      (1/(1-(paramQ a)^l))) /
    (1/(√l *
      (√(2*π*(paramT a*m)*(paramP a*paramQ a)))^(l-1)))

private lemma paramP_pos {a : ℝ} (ha : 0 < a) : 0 < paramP a := by
  unfold paramP; positivity

private lemma paramP_lt_one {a : ℝ} (ha : 0 < a) : paramP a < 1 := by
  unfold paramP; rw [div_lt_one (by positivity)]; linarith

private lemma one_sub_paramP {a : ℝ} (ha : 0 < a) : 1-paramP a = paramQ a := by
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
    1-paramT a = (1+a)/(1+2*a) := by
  unfold paramT; field_simp; ring

private lemma binomP_nonneg {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i:ℕ) :
    0 ≤ binomP n α i := by
  unfold binomP
  have h1' : 0 ≤ 1-α := sub_nonneg.mpr h1
  positivity

private lemma binomP_sum_eq_one (n:ℕ) (α:ℝ) :
    ∑ i ∈ range (n+1), binomP n α i = 1 := by
  unfold binomP
  have h := (add_pow α (1-α) n).symm
  simp only [add_sub_cancel, one_pow] at h
  calc
    ∑ i ∈ range (n+1), (n.choose i : ℝ)*α^i*(1-α)^(n-i)
      = ∑ i ∈ range (n+1), α^i*(1-α)^(n-i)*(n.choose i : ℝ) :=
          sum_congr rfl fun i _ => by ring
    _ = 1 := h

private lemma binomP_le_one {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i:ℕ) :
    binomP n α i ≤ 1 := by
  by_cases hi : i ≤ n
  · calc binomP n α i
        ≤ ∑ j ∈ range (n+1), binomP n α j :=
          single_le_sum (fun j _ => binomP_nonneg h0 h1 j)
            (mem_range.mpr (by omega))
      _ = 1 := binomP_sum_eq_one n α
  · unfold binomP
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma binomP_succ {n i : ℕ} {α : ℝ} (hin : i < n) :
    binomP n α (i+1)*((i+1)*(1-α)) = binomP n α i*((n-i)*α) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hin.le] at h
  unfold binomP
  rw [show n-i = n-(i+1)+1 by omega, pow_succ, pow_succ]
  linear_combination (α^i*α*(1-α)^(n-(i+1))*(1-α))*h

private lemma binomP_mono_left {n i j : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hij : i ≤ j) (hjn : j ≤ n) (hj : (j:ℝ) ≤ (n+1 : ℝ)*α) :
    binomP n α i ≤ binomP n α j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    push_cast at hj
    refine (ih (by omega) (by linarith)).trans (le_of_mul_le_mul_right ?_
      (by nlinarith : (0:ℝ) < (k+1)*(1-α)))
    rw [binomP_succ (by omega)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (binomP_nonneg h0.le h1.le k)

private lemma binomP_anti_right {n j i : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hji : j ≤ i) (hin : i ≤ n) (hj : (n+1 : ℝ)*α ≤ (j+1 : ℝ)) :
    binomP n α i ≤ binomP n α j := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast hk
    refine le_trans (le_of_mul_le_mul_right ?_ (by nlinarith : (0:ℝ) < (k+1)*(1-α)))
      (ih (by omega))
    rw [binomP_succ (by omega)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (binomP_nonneg h0.le h1.le k)

private lemma binomP_le_mode {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (i:ℕ) :
    binomP n α i ≤ binomP n α ⌊(n+1 : ℝ)*α⌋₊ := by
  set k₀ : ℕ := ⌊(n+1 : ℝ)*α⌋₊
  have hk₀_le : (k₀:ℝ) ≤ (n+1 : ℝ)*α :=
    Nat.floor_le (mul_nonneg (by positivity) h0.le)
  have hk₀_lt : (n+1 : ℝ)*α < (k₀:ℝ)+1 := Nat.lt_floor_add_one _
  have hk₀_n : k₀ ≤ n := by
    by_contra hbad
    have h1' : (n+1 : ℝ) ≤ (k₀:ℝ) := by exact_mod_cast (by omega : n+1 ≤ k₀)
    have h2' : (n+1 : ℝ)*α < (n+1 : ℝ) :=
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
    x m l a r = ((1+2*a)/(1+a))^(m*l)*(normNum m l a r/normDen l a r) := by
  have hp1 : 0 < 1+a := by linarith
  have hp2 : 0 < 1+2*a := by linarith
  have hnum_term : ∀ i ∈ range (r+1),
      ((m.choose i : ℝ)*a^i)^l =
        ((1+2*a)/(1+a))^(m*l)*(1+a)^(r*l) *
          (binomP m (paramT a) i^l*(paramQ a)^((r-i)*l)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have him : i ≤ m := hir.trans hrm
    have h1 : (m.choose i : ℝ)*a^i =
        ((1+2*a)/(1+a))^m*(1+a)^r *
          (binomP m (paramT a) i*(paramQ a)^(r-i)) := by
      unfold binomP
      rw [one_sub_paramT ha]
      unfold paramT paramQ
      have hm_split : i+(m-i) = m := Nat.add_sub_cancel' him
      have hpow2 : (1+2*a)^i*(1+2*a)^(m-i) = (1+2*a)^m := by
        rw [← pow_add, hm_split]
      rw [div_pow, div_pow, div_pow, div_pow, one_pow]
      field_simp
      have h1a : (1+a)^m*(1+a)^(r-i) = (1+a)^r*(1+a)^(m-i) := by
        rw [← pow_add, ← pow_add, show m+(r-i) = r+(m-i) by omega]
      calc (m.choose i : ℝ)*(1+a)^m*(1+2*a)^i*(1+2*a)^(m-i) *
            (1+a)^(r-i)
          = (m.choose i : ℝ)*((1+2*a)^i*(1+2*a)^(m-i)) *
              ((1+a)^m*(1+a)^(r-i)) := by ring
        _ = (m.choose i : ℝ)*(1+2*a)^m*((1+a)^r*(1+a)^(m-i)) := by
            rw [hpow2, h1a]
        _ = (m.choose i : ℝ)*(1+2*a)^m*(1+a)^r*(1+a)^(m-i) := by ring
    calc
      ((m.choose i : ℝ)*a^i)^l
        = (((1+2*a)/(1+a))^m*(1+a)^r *
            (binomP m (paramT a) i*(paramQ a)^(r-i)))^l := by rw [h1]
      _ = ((1+2*a)/(1+a))^(m*l)*(1+a)^(r*l) *
            (binomP m (paramT a) i^l*(paramQ a)^((r-i)*l)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hden_term : ∀ i ∈ range (r+1),
      ((r.choose i : ℝ)*a^i)^l = (1+a)^(r*l)*binomP r (paramP a) i^l := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : (r.choose i : ℝ)*a^i = (1+a)^r*binomP r (paramP a) i := by
      unfold binomP
      rw [one_sub_paramP ha]
      unfold paramP paramQ
      rw [div_pow, div_pow, one_pow]
      have hpow : (1+a)^i*(1+a)^(r-i) = (1+a)^r := by
        rw [← pow_add, Nat.add_sub_cancel' hir]
      field_simp
      rw [mul_assoc, hpow]
    calc
      ((r.choose i : ℝ)*a^i)^l
        = ((1+a)^r*binomP r (paramP a) i)^l := by rw [h1]
      _ = (1+a)^(r*l)*binomP r (paramP a) i^l := by rw [mul_pow, ← pow_mul]
  have hnum_sum : ∑ i ∈ range (r+1), ((m.choose i : ℝ)*a^i)^l =
      ((1+2*a)/(1+a))^(m*l)*(1+a)^(r*l)*normNum m l a r := by
    rw [sum_congr rfl hnum_term, ← mul_sum]
    rfl
  have hden_sum : ∑ i ∈ range (r+1), ((r.choose i : ℝ)*a^i)^l =
      (1+a)^(r*l)*normDen l a r := by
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
  have hpow_ne : (1+a)^(r*l) ≠ 0 := by positivity
  field_simp

private lemma asymNorm_pos {m l : ℕ} {a : ℝ} (hm : 0 < m) (hl : 0 < l) (ha : 0 < a) :
    0 < asymNorm m l a := by
  unfold asymNorm
  have ht0 := paramT_pos ha
  have ht1 := one_sub_paramT ha
  have hq0 := paramQ_pos ha
  have hq1 : (paramQ a)^l < 1 := pow_lt_one₀ hq0.le (paramQ_lt_one ha) hl.ne'
  have hp0 := paramP_pos ha
  have h1mt : 0 < 1-paramT a := by rw [ht1]; positivity
  positivity

private lemma asymptotic_eq_normalized {m l : ℕ} {a : ℝ} (hm : 0 < m) (hl : 0 < l) (ha : 0 < a) :
    asymptotic m l a = ((1+2*a)/(1+a))^(m*l)*asymNorm m l a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold asymptotic asymNorm
  have hp1 : 0 < 1+a := by linarith
  have hp2 : 0 < 1+2*a := by linarith
  have hq1 : (paramQ a)^(k+1) < 1 := pow_lt_one₀ (paramQ_pos ha).le (paramQ_lt_one ha)
    (Nat.succ_ne_zero k)
  have hq_exp : 1-(paramQ a)^(k+1) = ((1+a)^(k+1)-1)/(1+a)^(k+1) := by
    unfold paramQ; rw [div_pow, one_pow]; field_simp
  have ht_pos : 0 < paramT a := paramT_pos ha
  have ht1 : 1-paramT a = (1+a)/(1+2*a) := one_sub_paramT ha
  have hp_pos : 0 < paramP a := paramP_pos ha
  have hq_pos : 0 < paramQ a := paramQ_pos ha
  have hrpow : ((1+2*a)/(1+a))^(((m:ℝ)+1/2)*((k+1 : ℕ) : ℝ)) =
      ((1+2*a)/(1+a))^(m*(k+1)) *
        ((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2) := by
    have hadd : ((m:ℝ)+1/2)*((k+1 : ℕ) : ℝ) =
        ((m*(k+1) : ℕ) : ℝ)+((k+1 : ℕ) : ℝ)/2 := by
      push_cast; ring
    rw [hadd, rpow_add (by positivity), rpow_natCast]
  rw [hrpow, show ((k+1)-1 : ℕ) = k by omega]
  have hrhs_pos : 0 < ((1 / √(2*π*m*(paramT a*(1-paramT a))))^(k+1) *
      (1/(1-(paramQ a)^(k+1)))) /
      (1/(√(k+1) *
        (√(2*π*(paramT a*m)*(paramP a*paramQ a)))^k)) := by
    have h1t : 0 < 1-paramT a := by rw [ht1]; positivity
    positivity
  have hden_sub : 0 < (1+a)^(k+1)-1 := by
    have hlt : (1:ℝ) < (1+a)^(k+1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero k)
    linarith
  have hlhs_pos : 0 < √(k+1) / √(2*π*m) *
      ((1+2*a)^(1/2 : ℝ)*(1+a)*a^(((((k+1 : ℕ) : ℝ))-2)/2) /
        ((1+a)^(k+1)-1)) *
      ((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2) := by
    positivity
  have hmul :
      √(k+1) / √(2*π*m) *
          ((1+2*a)^(1/2 : ℝ)*(1+a)*a^(((((k+1 : ℕ) : ℝ))-2)/2) /
            ((1+a)^(k+1)-1)) *
          ((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2) =
        ((1 / √(2*π*m*(paramT a*(1-paramT a))))^(k+1) *
            (1/(1-(paramQ a)^(k+1)))) /
          (1/(√(k+1) *
            (√(2*π*(paramT a*m)*(paramP a*paramQ a)))^k)) := by
    refine (sq_eq_sq₀ hlhs_pos.le hrhs_pos.le).mp ?_
    have hsq_rpow1 : ((1+2*a)^(1/2 : ℝ))^2 = 1+2*a := by
      rw [← rpow_two, ← rpow_mul hp2.le]
      norm_num
    have hsq_rpow2 : (a^(((((k+1 : ℕ) : ℝ))-2)/2))^2*a^2 = a^(k+1) := by
      rw [← rpow_two, ← rpow_mul ha.le, show (((k+1 : ℕ) : ℝ)-2)/2*2 =
          ((k+1 : ℕ) : ℝ)-2 by ring]
      rw [show a^2 = a^(2:ℝ) by norm_num, ← rpow_add ha]
      rw [show (((k+1 : ℕ) : ℝ)-2)+2 = ((k+1 : ℕ) : ℝ) by ring, rpow_natCast]
    have hsq_rpow3 : (((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2))^2 =
        ((1+2*a)/(1+a))^(k+1) := by
      rw [← rpow_two, ← rpow_mul (by positivity)]
      rw [show (((k+1 : ℕ) : ℝ)/2)*2 = ((k+1 : ℕ) : ℝ) by ring, rpow_natCast]
    have hsq1 : (√(k+1))^2 = ((k+1 : ℕ) : ℝ) := by
      rw [sq_sqrt (by positivity)]; push_cast; rfl
    have hsq2 : (√(2*π*m))^2 = 2*π*m :=
      sq_sqrt (by positivity)
    have hsq3 : (√(2*π*m*(paramT a*(1-paramT a))))^2 =
        2*π*m*(paramT a*(1-paramT a)) := by
      rw [sq_sqrt]; rw [ht1]; positivity
    have hsq4 : (√(2*π*(paramT a*m)*(paramP a*paramQ a)))^2 =
        2*π*(paramT a*m)*(paramP a*paramQ a) :=
      sq_sqrt (by positivity)
    have ha2_ne : a^2 ≠ 0 := pow_ne_zero 2 ha.ne'
    apply mul_right_cancel₀ ha2_ne
    simp only [mul_pow, div_pow, one_div, inv_pow]
    rw [← pow_mul, ← pow_mul]
    rw [show (k+1)*2 = 2*(k+1) by ring, pow_mul, hsq3]
    rw [show k*2 = 2*k by ring, pow_mul, hsq4]
    simp only [one_div] at hsq_rpow1
    rw [hsq_rpow1, hsq_rpow3, hsq1, hsq2, div_pow]
    have hlhs' :
        (((k+1 : ℕ) : ℝ)/(2*π*m) *
          (((1+2*a)*(1+a)^2*(a^((((k+1 : ℕ) : ℝ)-2)/2))^2) /
            ((1+a)^(k+1)-1)^2) *
          ((1+2*a)^(k+1)/(1+a)^(k+1)))*a^2 =
        ((k+1 : ℕ) : ℝ)/(2*π*m) *
          (((1+2*a)*(1+a)^2*((a^((((k+1 : ℕ) : ℝ)-2)/2))^2*a^2)) /
            ((1+a)^(k+1)-1)^2) *
          ((1+2*a)^(k+1)/(1+a)^(k+1)) := by ring
    rw [hlhs', hsq_rpow2, hq_exp]
    unfold paramT paramP paramQ
    rw [show 1-a/(1+2*a) = (1+a)/(1+2*a) by field_simp; ring]
    have hpow_step : (2*π*m*(a/(1+2*a)*((1+a)/(1+2*a))))^(k+1) =
        (2*π*m)*(a/(1+2*a)*((1+a)/(1+2*a))) *
          (2*π*m*(a/(1+2*a)*((1+a)/(1+2*a))))^k := by
      rw [pow_succ']
    have hbase : 2*π*(a/(1+2*a)*m)*(a/(1+a)*(1/(1+a))) =
        (2*π*m*(a/(1+2*a)*((1+a)/(1+2*a)))) *
          ((a*(1+2*a))/(1+a)^3) := by
      field_simp
    rw [hpow_step, hbase, mul_pow]
    have hpi_ne : (2*π*m) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ha.ne'
    have h1a_ne : (1+a) ≠ 0 := hp1.ne'
    have h12a_ne : (1+2*a) ≠ 0 := hp2.ne'
    have hsub_ne : (1+a)^(k+1)-1 ≠ 0 := hden_sub.ne'
    have hpowk_ne : (2*π*(m:ℝ)*(a/(1+2*a)*((1+a)/(1+2*a))))^k ≠ 0 := by
      positivity
    simp only [div_pow, mul_pow, ← pow_mul]
    field_simp
    rw [pow_succ a k, pow_succ (1+2*a) k, pow_succ (1+a) k]
    field_simp
    rw [show (1+a)^(3*k) = ((1+a)^k)^3 by rw [← pow_mul, mul_comm 3 k]]
    ring
  calc
    √((k+1 : ℕ) : ℝ) / √(2*π*m) *
        ((1+2*a)^(1/2 : ℝ)*(1+a)*a^(((((k+1 : ℕ) : ℝ))-2)/2) /
          ((1+a)^(k+1)-1)) *
        (((1+2*a)/(1+a))^(m*(k+1)) *
          ((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2))
      = ((1+2*a)/(1+a))^(m*(k+1)) *
          (√((k+1 : ℕ) : ℝ) / √(2*π*m) *
            ((1+2*a)^(1/2 : ℝ)*(1+a)*a^(((((k+1 : ℕ) : ℝ))-2)/2) /
              ((1+a)^(k+1)-1)) *
            ((1+2*a)/(1+a))^(((k+1 : ℕ) : ℝ)/2)) := by ring
    _ = ((1+2*a)/(1+a))^(m*(k+1))*_ := by
        simpa [Nat.succ_eq_add_one] using
          congrArg (((1+2*a)/(1+a))^(m*(k+1)) * ·) hmul

private lemma normDen_ge_inv_pow {l : ℕ} {a : ℝ} (_hl : 0 < l) (ha : 0 < a) (r:ℕ) :
    ((r+1 : ℝ)^l)⁻¹ ≤ normDen l a r := by
  have hp0 := (paramP_pos ha).le
  have hp1 := (paramP_lt_one ha).le
  have hsum : ∑ i ∈ range (r+1), binomP r (paramP a) i = 1 :=
    binomP_sum_eq_one r (paramP a)
  have hex : ∃ i ∈ range (r+1), ((r+1 : ℝ))⁻¹ ≤ binomP r (paramP a) i := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ i ∈ range (r+1), binomP r (paramP a) i <
        ∑ _i ∈ range (r+1), ((r+1 : ℝ))⁻¹ :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos r)⟩ hnone
    have hconst : ∑ _i ∈ range (r+1), ((r+1 : ℝ))⁻¹ = 1 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    linarith
  obtain ⟨i₀, hi₀, hge⟩ := hex
  have hpow : ((r+1 : ℝ)^l)⁻¹ ≤ binomP r (paramP a) i₀^l := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hge l
  exact hpow.trans (single_le_sum (f := fun i => binomP r (paramP a) i^l)
    (fun i _ => pow_nonneg (binomP_nonneg hp0 hp1 i) l) hi₀)

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1/2) :
    |log (1+u)-(u-u^2/2)| ≤ 2 * |u| ^ 3 := by
  calc _ = |(∑ i ∈ range 2, (-u)^(i+1)/(i+1))+log (1 - -u)| := by
        congr 1; simp [sum_range_succ]; ring
    _ ≤ |-u| ^ 3/(1 - |-u|) := abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith) 2
    _ ≤ _ := by rw [abs_neg, div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg u) 3]

private lemma prod3_sub_one_le {a b c η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : |a-1| ≤ η) (hb : |b-1| ≤ η) (hc : |c-1| ≤ η) :
    |a*b*c-1| ≤ 7*η := by
  have hid : a*b*c-1 =
      (a-1)*(b-1)*(c-1)+(a-1)*(b-1)+(a-1)*(c-1) +
        (b-1)*(c-1)+(a-1)+(b-1)+(c-1) := by ring
  rw [hid]
  have h7 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ,
      |x₁+x₂+x₃+x₄+x₅+x₆+x₇| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ x₇
    linarith [abs_add_le (x₁+x₂+x₃+x₄+x₅+x₆) x₇,
      abs_add_le (x₁+x₂+x₃+x₄+x₅) x₆,
      abs_add_le (x₁+x₂+x₃+x₄) x₅,
      abs_add_le (x₁+x₂+x₃) x₄,
      abs_add_le (x₁+x₂) x₃,
      abs_add_le x₁ x₂]
  refine (h7 _ _ _ _ _ _ _).trans ?_
  simp only [abs_mul]
  have h2 : ∀ x y : ℝ, |x| ≤ η → |y| ≤ η → |x| * |y| ≤ η := fun x y hx hy =>
    (mul_le_mul hx hy (abs_nonneg y) hη).trans (by nlinarith)
  have h3 : |(a-1)| * |(b-1)| * |(c-1)| ≤ η := by
    refine (mul_le_mul (h2 _ _ ha hb) hc (abs_nonneg _) hη).trans ?_
    nlinarith
  linarith [h2 _ _ ha hb, h2 _ _ ha hc, h2 _ _ hb hc]

private lemma stirling_F1_bound {n k : ℕ} {δ : ℝ} (hk_pos : 0 < k) (hnk_pos : 0 < n-k)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ √π/4)
    (hSn : |stirlingSeq n - √π| < δ)
    (hSk : |stirlingSeq k - √π| < δ)
    (hSnk : |stirlingSeq (n-k) - √π| < δ) :
    |√π*stirlingSeq n /
        (stirlingSeq k*stirlingSeq (n-k))-1| ≤
      6*δ / √π := by
  have hS_pos : ∀ m : ℕ, 0 < m → 0 < stirlingSeq m := fun m _ => by
    unfold stirlingSeq; positivity
  have hsp_pos : 0 < √π := sqrt_pos.mpr pi_pos
  have hSnk_lo : √π-δ ≤ stirlingSeq (n-k) := by
    linarith [(abs_lt.mp hSnk).1]
  have hSk_lo : √π-δ ≤ stirlingSeq k := by
    linarith [(abs_lt.mp hSk).1]
  have hSnk_hi : stirlingSeq (n-k) ≤ √π+δ := by
    linarith [(abs_lt.mp hSnk).2]
  have hprod_lo : (3/4 * √π)^2 ≤
      stirlingSeq k*stirlingSeq (n-k) := by
    have hk1 : 3/4 * √π ≤ stirlingSeq k := by linarith
    have hnk1 : 3/4 * √π ≤ stirlingSeq (n-k) := by linarith
    rw [sq]
    exact mul_le_mul hk1 hnk1 (by positivity) (hS_pos k hk_pos).le
  have hnum_diff :
      |√π*stirlingSeq n -
          stirlingSeq k*stirlingSeq (n-k)| ≤
        3 * √π*δ+δ^2 := by
    have hid : √π*stirlingSeq n -
          stirlingSeq k*stirlingSeq (n-k) =
        √π*(stirlingSeq n - √π) -
          (stirlingSeq k - √π)*stirlingSeq (n-k) -
          √π*(stirlingSeq (n-k) - √π) := by ring
    rw [hid]
    have h_tri : ∀ x y z : ℝ, |x-y-z| ≤ |x| + |y| + |z| := fun x y z => by
      linarith [abs_sub (x-y) z, abs_sub x y]
    refine (h_tri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsp_pos]
    have ha1 : √π * |stirlingSeq n - √π| ≤
        √π*δ := mul_le_mul_of_nonneg_left hSn.le hsp_pos.le
    have ha2 : |stirlingSeq k - √π| * |stirlingSeq (n-k)| ≤
        √π*δ+δ^2 := by
      rw [abs_of_pos (hS_pos (n-k) hnk_pos)]
      have hmul := mul_le_mul hSk.le hSnk_hi (hS_pos _ hnk_pos).le hδ_pos.le
      have hdist : δ*(√π+δ) = √π*δ+δ^2 := by ring
      linarith
    have ha3 : √π * |stirlingSeq (n-k) - √π| ≤
        √π*δ := mul_le_mul_of_nonneg_left hSnk.le hsp_pos.le
    linarith
  have hF1_eq : |√π*stirlingSeq n /
        (stirlingSeq k*stirlingSeq (n-k))-1| =
      |√π*stirlingSeq n -
          stirlingSeq k*stirlingSeq (n-k)| /
        (stirlingSeq k*stirlingSeq (n-k)) := by
    rw [div_sub_one (mul_ne_zero (hS_pos k hk_pos).ne' (hS_pos (n-k) hnk_pos).ne'),
      abs_div, abs_of_pos (mul_pos (hS_pos k hk_pos) (hS_pos (n-k) hnk_pos))]
  rw [hF1_eq]
  have hden_pos : 0 < (3/4 * √π)^2 := by positivity
  calc |√π*stirlingSeq n -
          stirlingSeq k*stirlingSeq (n-k)| /
        (stirlingSeq k*stirlingSeq (n-k))
      ≤ (3 * √π*δ+δ^2)/(3/4 * √π)^2 :=
        div_le_div₀ (by positivity) hnum_diff hden_pos hprod_lo
    _ ≤ (13/4 * √π*δ)/(3/4 * √π)^2 := by
        have hδsq : δ^2 ≤ (√π/4)*δ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hδ_le hδ_pos.le
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ ≤ 6*δ / √π := by
        have hsqpi : (√π)^2 = π := sq_sqrt pi_pos.le
        have hrat : (13/4 * √π*δ)/(3/4 * √π)^2 =
            52/9*δ / √π := by
          rw [mul_pow, hsqpi]
          field_simp
          rw [hsqpi]
          ring
        rw [hrat]
        exact div_le_div_of_nonneg_right (by linarith [hδ_pos]) hsp_pos.le

private lemma stirling_F2_bound {α M σ c δ : ℝ} {n k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc_pos : 0 < c) (hσ_pos : 0 < σ) (hM : 0 < M) (hδ_pos : 0 < δ)
    (hn_pos : (0:ℝ) < n) (hsq_ge1 : 1 ≤ √n) (hk_pos : 0 < k) (hk_lt_n : k < n)
    (hk : |(k:ℝ)-α*n| ≤ M*σ * √n)
    (hk_bounds : c*n/2 ≤ k ∧ c*n/2 ≤ ((n-k : ℕ) : ℝ))
    (h5a : 16*(M*σ)^2/(c^2*δ) ≤ √n)
    (h5b : 16*M*σ/(c^2*δ) ≤ √n) :
    |√(α*(1-α)*(n:ℝ)^2/((k:ℝ)*((n-k : ℕ) : ℝ)))-1| ≤ δ/2 := by
  let t : ℝ := (k:ℝ)-α*n
  let F2 : ℝ := √(α*(1-α)*(n:ℝ)^2/((k:ℝ)*((n-k : ℕ) : ℝ)))
  have hkn : k ≤ n := hk_lt_n.le
  have hnk_pos : 0 < n-k := Nat.sub_pos_of_lt hk_lt_n
  have hsqn_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have hk_eq : (k:ℝ) = α*n+t := by dsimp only [t]; ring
  have hnk_eq : ((n-k : ℕ) : ℝ) = (1-α)*n-t := by
    rw [Nat.cast_sub hkn]; dsimp only [t]; ring
  have hprod_eq : (k:ℝ)*((n-k : ℕ) : ℝ) =
      α*(1-α)*(n:ℝ)^2+(1-2*α)*n*t-t^2 := by
    rw [hk_eq, hnk_eq]; ring
  have ht_le : |t| ≤ M*σ * √n := hk
  have hdiff_den :
      |α*(1-α)*(n:ℝ)^2-(k:ℝ)*((n-k : ℕ) : ℝ)| ≤
        M*σ*(n:ℝ) * √n+(M*σ)^2*n := by
    rw [hprod_eq]
    have hsub : α*(1-α)*(n:ℝ)^2 -
          (α*(1-α)*(n:ℝ)^2+(1-2*α)*n*t-t^2) =
        -(1-2*α)*n*t+t^2 := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn_pos, abs_pow]
    have h12α : |1-2*α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hterm1 : |1-2*α| * (n:ℝ) * |t| ≤ 1*(n:ℝ)*(M*σ * √n) := by
      gcongr
    have hterm2 : |t| ^ 2 ≤ (M*σ * √n)^2 :=
      pow_le_pow_left₀ (abs_nonneg t) ht_le 2
    have hsq_eq : (M*σ * √n)^2 = (M*σ)^2*n := by
      rw [mul_pow, sq_sqrt hn_pos.le]
    linarith
  have hprod_ge : c^2*(n:ℝ)^2/4 ≤ (k:ℝ)*((n-k : ℕ) : ℝ) := by
    calc c^2*(n:ℝ)^2/4 = (c*n/2)*(c*n/2) := by ring
      _ ≤ (k:ℝ)*((n-k : ℕ) : ℝ) :=
          mul_le_mul hk_bounds.1 hk_bounds.2 (by positivity) (by positivity)
  have hsq_err : |F2^2-1| ≤ δ/2 := by
    dsimp only [F2]
    have hk_rpos : (0:ℝ) < k := by exact_mod_cast hk_pos
    have hnk_rpos : (0:ℝ) < ((n-k : ℕ) : ℝ) := by exact_mod_cast hnk_pos
    have hknk_pos : 0 < (k:ℝ)*((n-k : ℕ) : ℝ) := mul_pos hk_rpos hnk_rpos
    have hnum_nn : 0 ≤ α*(1-α)*(n:ℝ)^2 :=
      mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)) (sq_nonneg _)
    rw [sq_sqrt (div_nonneg hnum_nn hknk_pos.le), div_sub_one hknk_pos.ne',
      abs_div, abs_of_pos hknk_pos]
    have hden_p : 0 < c^2*(n:ℝ)^2/4 := by positivity
    have hA : 4*M*σ/(c^2 * √n) ≤ δ/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5b' : 16*M*σ ≤ √n*(c^2*δ) :=
        (div_le_iff₀ (by positivity)).mp h5b
      linarith
    have hB : 4*(M*σ)^2/(c^2*n) ≤ δ/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5a' : 16*(M*σ)^2 ≤ √n*(c^2*δ) :=
        (div_le_iff₀ (by positivity)).mp h5a
      have hsq_le_n : √n ≤ n := by
        calc √n = √n*1 := (mul_one _).symm
          _ ≤ √n * √n := mul_le_mul_of_nonneg_left hsq_ge1 hsqn_pos.le
          _ = n := mul_self_sqrt hn_pos.le
      have h5a'' : 16*(M*σ)^2 ≤ n*(c^2*δ) :=
        h5a'.trans (mul_le_mul_of_nonneg_right hsq_le_n (by positivity))
      linarith
    calc |α*(1-α)*(n:ℝ)^2-(k:ℝ)*((n-k : ℕ) : ℝ)| /
          ((k:ℝ)*((n-k : ℕ) : ℝ))
        ≤ (M*σ*(n:ℝ) * √n+(M*σ)^2*n)/(c^2*(n:ℝ)^2/4) :=
          div_le_div₀ (by positivity) hdiff_den hden_p hprod_ge
      _ = 4*M*σ/(c^2 * √n)+4*(M*σ)^2/(c^2*n) := by
          have hsq : √n^2 = n := sq_sqrt hn_pos.le
          have h1 : (M*σ*(n:ℝ) * √n)/(c^2*(n:ℝ)^2/4) =
              4*M*σ/(c^2 * √n) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc M*σ*(n:ℝ) * √n*(c^2 * √n)
                = M*σ*c^2*(n:ℝ)*(√n^2) := by ring
              _ = M*σ*c^2*(n:ℝ)*(n:ℝ) := by rw [hsq]
              _ = 4*M*σ*(c^2*(n:ℝ)^2/4) := by ring
          have h2 : ((M*σ)^2*(n:ℝ))/(c^2*(n:ℝ)^2/4) =
              4*(M*σ)^2/(c^2*n) := by
            have hcne : c ≠ 0 := hc_pos.ne'
            have hnne : (n:ℝ) ≠ 0 := hn_pos.ne'
            field_simp
          rw [add_div, h1, h2]
      _ ≤ δ/4+δ/4 := add_le_add hA hB
      _ = δ/2 := by ring
  have hF2_nn : 0 ≤ F2 := sqrt_nonneg _
  calc |F2-1| ≤ |F2-1| * (F2+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [hF2_nn])
    _ = |(F2-1)*(F2+1)| := by rw [abs_mul, abs_of_pos (show 0 < F2+1 by linarith [hF2_nn])]
    _ = |F2^2-1| := by rw [show (F2-1)*(F2+1) = F2^2-1 by ring]
    _ ≤ δ/2 := hsq_err

private lemma stirling_F3_bound {α M σ c δ : ℝ} {n k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc_pos : 0 < c) (hc_le1 : c ≤ α) (hc_le2 : c ≤ 1-α)
    (hσ_pos : 0 < σ) (hM : 0 < M) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1/2)
    (hn_pos : (0:ℝ) < n) (hk_lt_n : k < n) (hk : |(k:ℝ)-α*n| ≤ M*σ * √n)
    (h2 : 4*M*σ/c ≤ √n)
    (h4 : (6*(M*σ)^3/c^3)/δ ≤ √n) :
    |((α*n/k)^k*((1-α)*n/((n-k : ℕ) : ℝ))^(n-k)) /
        exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α))))-1| ≤ 2*δ := by
  let t : ℝ := (k:ℝ)-α*n
  let X : ℝ := (M*σ)^3/(c^3 * √n)
  have hkn : k ≤ n := hk_lt_n.le
  have hsqn_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have key : ∀ β : ℝ, c ≤ β → |t/(β*n)| ≤ 1/2 ∧ |(n:ℝ)*(t/(β*n))^3| ≤ X := by
    intro β hβ
    have hβn : 0 < β*n := by have := hc_pos.trans_le hβ; positivity
    have hb : |t/(β*n)| ≤ M*σ/(c * √n) := by
      rw [abs_div, abs_of_pos hβn, div_le_div_iff₀ hβn (by positivity)]
      calc |t| * (c * √n) ≤ (M*σ * √n)*(c * √n) := by gcongr
        _ = M*σ*(c*n) := by linear_combination (M*σ*c)*mul_self_sqrt hn_pos.le
        _ ≤ M*σ*(β*n) := by gcongr
    have hMc : M*σ/(c * √n) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ hc_pos).mp h2]
    refine ⟨by linarith, ?_⟩
    rw [abs_mul, abs_pow, abs_of_pos hn_pos]
    calc (n:ℝ) * |t/(β*n)| ^ 3 ≤ n*(M*σ/(c * √n))^3 := by gcongr
      _ = X := by
        dsimp only [X]
        rw [div_pow, mul_pow c, show (√n)^3 = n * √n by rw [pow_succ, sq_sqrt hn_pos.le]]
        field_simp
  obtain ⟨hu1_le, hu1_cube⟩ := key α hc_le1
  obtain ⟨hu2_le, hu2_cube⟩ := key (1-α) hc_le2
  let u1 : ℝ := t/(α*n)
  let u2 : ℝ := -(t/((1-α)*n))
  replace hu2_le : |u2| ≤ 1/2 := by rwa [abs_neg]
  have hk_eq : (k:ℝ) = α*n+t := by dsimp only [t]; ring
  have hnk_eq : ((n-k : ℕ) : ℝ) = (1-α)*n-t := by
    rw [Nat.cast_sub hkn]; dsimp only [t]; ring
  have h1a : 1-α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1u1 : 1+u1 = (k:ℝ)/(α*n) := by
    dsimp only [u1]; rw [hk_eq]; field_simp
  have h1u2 : 1+u2 = ((n-k : ℕ) : ℝ)/((1-α)*n) := by
    dsimp only [u2]; rw [hnk_eq]; field_simp; ring
  have hu1_pos : 0 < 1+u1 := by linarith [(abs_le.mp hu1_le).1]
  have hu2_pos : 0 < 1+u2 := by linarith [(abs_le.mp hu2_le).1]
  have hF3_exp : (α*n/k)^k*((1-α)*n/((n-k : ℕ) : ℝ))^(n-k) =
      exp (-((k:ℝ)*log (1+u1)+((n-k : ℕ) : ℝ)*log (1+u2))) := by
    rw [exp_neg, exp_add, exp_nat_mul, exp_nat_mul, exp_log hu1_pos,
      exp_log hu2_pos, h1u1, h1u2, mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rw [hF3_exp, ← exp_sub]
  have hquad_eq :
      (k:ℝ)*(u1-u1^2/2)+((n-k : ℕ) : ℝ)*(u2-u2^2/2) -
        t^2/(2*n*(α*(1-α))) =
      -((n:ℝ)*(t/(α*n))^3)*(α/2)+(n*(t/((1-α)*n))^3)*((1-α)/2) := by
    dsimp only [u1, u2]
    rw [hk_eq, hnk_eq]
    have ha_ne : α ≠ 0 := hα0.ne'
    have hn_ne : (n:ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring
  have e1 : |(k:ℝ)*(log (1+u1)-(u1-u1^2/2))| ≤ 2*X := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (by exact_mod_cast hkn) (abs_log_one_add_sub_le hu1_le) (abs_nonneg _)
      hn_pos.le).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hn_pos] at hu1_cube
    linarith
  have e2 : |((n-k : ℕ) : ℝ)*(log (1+u2)-(u2-u2^2/2))| ≤ 2*X := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (by exact_mod_cast Nat.sub_le n k) (abs_log_one_add_sub_le hu2_le)
      (abs_nonneg _) hn_pos.le).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hn_pos] at hu2_cube
    dsimp only [u2]
    rw [abs_neg]
    linarith
  have hsum6 : 6*X ≤ δ := by
    have := (div_le_iff₀ hδ_pos).mp h4
    rw [show 6*X = (6*(M*σ)^3/c^3) / √n by ring, div_le_iff₀ hsqn_pos]
    linarith
  have hexp_diff :
      |-((k:ℝ)*log (1+u1)+((n-k : ℕ) : ℝ)*log (1+u2)) -
          (-t^2/(2*n*(α*(1-α))))| ≤ δ := by
    rw [show -((k:ℝ)*log (1+u1)+((n-k : ℕ) : ℝ)*log (1+u2)) -
          (-t^2/(2*n*(α*(1-α)))) =
        -((k:ℝ)*(log (1+u1)-(u1-u1^2/2))) -
          ((n-k : ℕ) : ℝ)*(log (1+u2)-(u2-u2^2/2)) -
          ((k:ℝ)*(u1-u1^2/2)+((n-k : ℕ) : ℝ)*(u2-u2^2/2) -
            t^2/(2*n*(α*(1-α)))) by ring, hquad_eq]
    have e3 : |-((n:ℝ)*(t/(α*n))^3)*(α/2) +
        (n*(t/((1-α)*n))^3)*((1-α)/2)| ≤ X := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < α/2),
        abs_of_pos (by linarith : (0:ℝ) < (1-α)/2)]
      linarith [mul_le_mul_of_nonneg_right hu1_cube (by linarith : 0 ≤ α/2),
        mul_le_mul_of_nonneg_right hu2_cube (by linarith : 0 ≤ (1-α)/2),
        (abs_nonneg _).trans hu1_cube]
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith
  exact (abs_exp_sub_one_le (hexp_diff.trans (by linarith))).trans (by linarith)

private lemma binom_stirling_unif {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ,
      |(k:ℝ)-α*n| ≤ M * √(α*(1-α)) * √n →
      0 < k ∧ k < n ∧
        |√(2*π*n) * √(α*(1-α))*binomP n α k /
          exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α))))-1| ≤ ε := by
  let σ : ℝ := √(α*(1-α))
  have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hα0 (sub_pos.mpr hα1))
  let c : ℝ := min α (1-α)
  have hc_pos : 0 < c := lt_min hα0 (sub_pos.mpr hα1)
  have hc_le1 : c ≤ α := min_le_left _ _
  have hc_le2 : c ≤ 1-α := min_le_right _ _
  let δ : ℝ := min (min (ε/30) (1/4)) (√π/4)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp tendsto_stirlingSeq_sqrt_pi δ hδ_pos
  have hsq_tendsto : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let Cpow : ℝ := 6*(M*σ)^3/c^3
  let B₁ : ℝ := max (2*K₀/c+2) (4*M*σ/c+2)
  let B₂ : ℝ := max (4*(M*σ)^2/c^2+2) (Cpow/δ+2)
  let B₃ : ℝ := max (16*(M*σ)^2/(c^2*δ)+2) (16*M*σ/(c^2*δ)+2)
  let B₀ : ℝ := max B₁ (max B₂ B₃)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsq_tendsto.eventually_ge_atTop B₀)
  refine ⟨max N₀ 4, fun n hn k hk => ?_⟩
  have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0:ℝ) < n := by positivity
  have hsqn : B₀ ≤ √n := hN₀ n hnN
  have h1 : 2*K₀/c ≤ √n :=
    le_trans (by linarith [le_max_left (2*K₀/c+2) (4*M*σ/c+2)])
      ((le_max_left B₁ _).trans hsqn)
  have h2 : 4*M*σ/c ≤ √n :=
    le_trans (by linarith [le_max_right (2*K₀/c+2) (4*M*σ/c+2)])
      ((le_max_left B₁ _).trans hsqn)
  have h4 : Cpow/δ ≤ √n :=
    le_trans (by linarith [le_max_right (4*(M*σ)^2/c^2+2) (Cpow/δ+2)])
      ((le_trans (le_max_left B₂ B₃) (le_max_right B₁ _)).trans hsqn)
  have h5a : 16*(M*σ)^2/(c^2*δ) ≤ √n := by
    have hB3 := le_max_left (16*(M*σ)^2/(c^2*δ)+2) (16*M*σ/(c^2*δ)+2)
    have : 16*(M*σ)^2/(c^2*δ)+2 ≤ √n :=
      le_trans hB3 ((le_trans (le_max_right B₂ B₃) (le_max_right B₁ _)).trans hsqn)
    linarith
  have h5b : 16*M*σ/(c^2*δ) ≤ √n := by
    have hB3 := le_max_right (16*(M*σ)^2/(c^2*δ)+2) (16*M*σ/(c^2*δ)+2)
    have : 16*M*σ/(c^2*δ)+2 ≤ √n :=
      le_trans hB3 ((le_trans (le_max_right B₂ B₃) (le_max_right B₁ _)).trans hsqn)
    linarith
  have hms : M*σ * √n ≤ c*n/4 := by
    have h2' : 4*M*σ ≤ c * √n := by linarith [(div_le_iff₀ hc_pos).mp h2]
    calc M*σ * √n = (4*M*σ) * √n/4 := by ring
      _ ≤ (c * √n) * √n/4 := by gcongr
      _ = c*n/4 := by rw [mul_assoc, mul_self_sqrt hn_pos.le]
  have hk_bounds : c*n/2 ≤ k ∧ c*n/2 ≤ ((n-k : ℕ) : ℝ) := by
    have hab := abs_le.mp hk
    have hkl : α*n-M*σ * √n ≤ k := by linarith
    have hku : (k:ℝ) ≤ α*n+M*σ * √n := by linarith
    have hc_le : 3*c*n/4 ≤ k := by
      have : c*n ≤ α*n := mul_le_mul_of_nonneg_right hc_le1 hn_pos.le
      linarith
    have hnc_le : 3*c*n/4 ≤ (n:ℝ)-k := by
      have : c*n ≤ (1-α)*n := mul_le_mul_of_nonneg_right hc_le2 hn_pos.le
      linarith
    have hkn : k ≤ n := by
      by_contra hbad
      have : (n:ℝ) < k := by exact_mod_cast (by omega : n < k)
      linarith [show 0 < c*n/4 by positivity]
    rw [Nat.cast_sub hkn]
    exact ⟨by linarith [show 0 < c*n/4 by positivity],
      by linarith [show 0 < c*n/4 by positivity]⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp only [Nat.cast_zero] at hk_bounds
    linarith [show 0 < c*n/2 by positivity]
  have hnk_pos : 0 < n-k := by
    by_contra hnk0
    have : n-k = 0 := by omega
    rw [this, Nat.cast_zero] at hk_bounds
    linarith [show 0 < c*n/2 by positivity]
  have hk_lt_n : k < n := by omega
  refine ⟨hk_pos, hk_lt_n, ?_⟩
  have hsq_ge1 : 1 ≤ √n := by
    calc (1:ℝ) ≤ √4 := by norm_num
      _ ≤ √n := sqrt_le_sqrt (by exact_mod_cast hn4)
  have hK₀_le_cn : (K₀:ℝ) ≤ c*n/2 := by
    have h1' : 2*K₀ ≤ c * √n := by linarith [(div_le_iff₀ hc_pos).mp h1]
    calc (K₀:ℝ) ≤ (c * √n)/2 := by linarith
      _ = (c * √n*1)/2 := by ring
      _ ≤ (c * √n * √n)/2 := by gcongr
      _ = c*n/2 := by rw [mul_assoc, mul_self_sqrt hn_pos.le]
  have hK₀_n : K₀ ≤ n := by
    have hcn : c*n ≤ 1*n := mul_le_mul_of_nonneg_right (hc_le1.trans hα1.le) hn_pos.le
    have : (K₀:ℝ) ≤ n := by linarith [hK₀_le_cn, hcn]
    exact_mod_cast this
  have hk_ge_K₀ : K₀ ≤ k := by exact_mod_cast (hK₀_le_cn.trans hk_bounds.1)
  have hnk_ge_K₀ : K₀ ≤ n-k := by exact_mod_cast (hK₀_le_cn.trans hk_bounds.2)
  have hSn : |stirlingSeq n - √π| < δ := by
    simpa [dist_eq] using hK₀ n hK₀_n
  have hSk : |stirlingSeq k - √π| < δ := by
    simpa [dist_eq] using hK₀ k hk_ge_K₀
  have hSnk : |stirlingSeq (n-k) - √π| < δ := by
    simpa [dist_eq] using hK₀ (n-k) hnk_ge_K₀
  have hS_pos : ∀ m : ℕ, 0 < m → 0 < stirlingSeq m := fun m _ => by
    unfold stirlingSeq; positivity
  have hfac : ∀ m : ℕ, 0 < m →
      (Nat.factorial m : ℝ) =
        stirlingSeq m * √(2*m)*((m:ℝ)^m/(exp 1)^m) := by
    intro m _
    unfold stirlingSeq
    have hm_pos : (0:ℝ) < m := by positivity
    rw [div_pow]; field_simp
  have hch_eq : (n.choose k : ℝ) =
      (Nat.factorial n : ℝ)/((Nat.factorial k : ℝ)*(Nat.factorial (n-k) : ℝ)) := by
    have h' : (n.choose k : ℝ)*((Nat.factorial k : ℝ)*(Nat.factorial (n-k) : ℝ)) =
        (Nat.factorial n : ℝ) := by
      have hnat : n.choose k*Nat.factorial k*Nat.factorial (n-k) = Nat.factorial n :=
        Nat.choose_mul_factorial_mul_factorial hk_lt_n.le
      rw [← mul_assoc]
      exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) h'
  let F1 : ℝ := √π*stirlingSeq n /
    (stirlingSeq k*stirlingSeq (n-k))
  let F2 : ℝ := √(α*(1-α)*(n:ℝ)^2/((k:ℝ)*((n-k : ℕ) : ℝ)))
  let F3 : ℝ := (α*n/k)^k*((1-α)*n/((n-k : ℕ) : ℝ))^(n-k)
  have hdecomp : √(2*π*n)*σ*binomP n α k = F1*F2*F3 := by
    unfold binomP
    rw [hch_eq, hfac n (by omega), hfac k hk_pos, hfac (n-k) hnk_pos]
    have hexp_n : (exp 1)^k*(exp 1)^(n-k) = (exp 1)^n := by
      rw [← pow_add, Nat.add_sub_cancel' hk_lt_n.le]
    have hk_ne : (k:ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n-k : ℕ) : ℝ) ≠ 0 := by positivity
    have hn_ne : (n:ℝ) ≠ 0 := by positivity
    have hSk_ne : stirlingSeq k ≠ 0 := (hS_pos k hk_pos).ne'
    have hSnk_ne : stirlingSeq (n-k) ≠ 0 := (hS_pos (n-k) hnk_pos).ne'
    have hsqrt_eq :
        √(2*π*n)*σ * √(2*n) /
          (√(2*k) * √(2*((n-k : ℕ) : ℝ))) = √π*F2 := by
      dsimp only [F2, σ]
      have h1' : √(2*π*n) * √(2*n) = √π*(2*n) := by
        rw [show 2*π*n = π*(2*n) by ring, sqrt_mul pi_pos.le,
          mul_assoc, mul_self_sqrt (by positivity)]
      have h2' : √(2*k) * √(2*((n-k : ℕ) : ℝ)) =
          2 * √((k:ℝ)*((n-k : ℕ) : ℝ)) := by
        rw [sqrt_mul (by norm_num) k, sqrt_mul (by norm_num) ((n-k : ℕ) : ℝ)]
        rw [show √2 * √k*(√2 * √((n-k : ℕ) : ℝ)) =
          (√2 * √2)*(√k * √((n-k : ℕ) : ℝ)) by ring]
        rw [mul_self_sqrt (by norm_num), ← sqrt_mul (by positivity)]
      rw [mul_assoc (√(2*π*n)) σ (√(2*n)), mul_comm σ (√(2*n)),
        ← mul_assoc (√(2*π*n)) (√(2*n)) σ, h1', h2']
      have h3' : √(α*(1-α))*(2*n)/(2 * √(k*((n-k : ℕ) : ℝ))) =
          √(α*(1-α)*(n:ℝ)^2/((k:ℝ)*((n-k : ℕ) : ℝ))) := by
        have hαm : 0 ≤ α*(1-α) := mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
        rw [sqrt_div (mul_nonneg hαm (sq_nonneg _)), sqrt_mul hαm, sqrt_sq hn_pos.le]
        ring
      calc √π*(2*n) * √(α*(1-α)) /
            (2 * √((k:ℝ)*((n-k : ℕ) : ℝ)))
          = √π *
              (√(α*(1-α))*(2*n)/(2 * √((k:ℝ)*((n-k : ℕ) : ℝ)))) := by
            ring
        _ = √π*_ := by rw [h3']
    have hpow_eq :
        ((n:ℝ)^n/(exp 1)^n) /
          (((k:ℝ)^k/(exp 1)^k)*(((n-k : ℕ) : ℝ)^(n-k)/(exp 1)^(n-k))) *
          α^k*(1-α)^(n-k) = F3 := by
      dsimp only [F3]
      have hsplit : (n:ℝ)^n = (n:ℝ)^k*(n:ℝ)^(n-k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_lt_n.le]
      rw [hsplit, div_pow, div_pow, mul_pow, mul_pow]
      have hexp_ne : (exp 1)^n ≠ 0 := by positivity
      have hexp_k_ne : (exp 1)^k ≠ 0 := by positivity
      have hexp_nk_ne : (exp 1)^(n-k) ≠ 0 := by positivity
      field_simp
      rw [hexp_n]
    calc √(2*π*n)*σ *
          (stirlingSeq n * √(2*n)*((n:ℝ)^n/(exp 1)^n) /
            (stirlingSeq k * √(2*k)*((k:ℝ)^k/(exp 1)^k) *
              (stirlingSeq (n-k) * √(2*((n-k : ℕ) : ℝ)) *
                (((n-k : ℕ) : ℝ)^(n-k)/(exp 1)^(n-k)))) *
            α^k*(1-α)^(n-k))
        = (stirlingSeq n/(stirlingSeq k*stirlingSeq (n-k))) *
            (√(2*π*n)*σ * √(2*n) /
              (√(2*k) * √(2*((n-k : ℕ) : ℝ)))) *
            (((n:ℝ)^n/(exp 1)^n) /
              (((k:ℝ)^k/(exp 1)^k) *
                (((n-k : ℕ) : ℝ)^(n-k)/(exp 1)^(n-k))) *
              α^k*(1-α)^(n-k)) := by ring
      _ = F1*F2*F3 := by
          rw [hsqrt_eq, hpow_eq]
          dsimp only [F1]
          ring
  have hF1_bound : |F1-1| ≤ 6*δ / √π :=
    stirling_F1_bound hk_pos hnk_pos hδ_pos (min_le_right _ _) hSn hSk hSnk
  have hF2_bound : |F2-1| ≤ δ/2 :=
    stirling_F2_bound hα0 hα1 hc_pos hσ_pos hM hδ_pos hn_pos hsq_ge1 hk_pos hk_lt_n hk
      hk_bounds h5a h5b
  have hδ_half : δ ≤ 1/2 := (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hF3_bound : |F3/exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α))))-1| ≤ 2*δ :=
    stirling_F3_bound hα0 hα1 hc_pos hc_le1 hc_le2 hσ_pos hM hδ_pos hδ_half hn_pos hk_lt_n hk h2 h4
  have hcomb :
      √(2*π*n)*σ*binomP n α k /
        exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α)))) =
      F1*F2*(F3/exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α))))) := by
    rw [hdecomp]
    ring
  rw [hcomb]
  have hsp_ge : (3/2 : ℝ) ≤ √π := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 3/2)]
    exact sqrt_le_sqrt (by linarith [pi_gt_three])
  have hη_F1 : |F1-1| ≤ 4*δ := hF1_bound.trans (by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 4*δ*(3/2 : ℝ) ≤ 4*δ * √π :=
      mul_le_mul_of_nonneg_left hsp_ge (by positivity)
    linarith)
  have hη_F2 : |F2-1| ≤ 4*δ := hF2_bound.trans (by linarith [hδ_pos])
  have hη_F3 : |F3/exp (-((k:ℝ)-α*n)^2/(2*n*(α*(1-α))))-1| ≤ 4*δ :=
    hF3_bound.trans (by linarith [hδ_pos])
  have h4δ1 : 4*δ ≤ 1 := by
    have : δ ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine (prod3_sub_one_le (by positivity) h4δ1 hη_F1 hη_F2 hη_F3).trans ?_
  have : δ ≤ ε/30 := (min_le_left _ _).trans (min_le_left _ _)
  linarith

private lemma gaussian_riemann_sum_close {b M h x₀ : ℝ} (hb : 0 < b) (hM : 0 < M) (hh : 0 < h)
    (hMh : 2*h ≤ M) (hx₀ : M/h+1 ≤ x₀) :
    |h * ∑ i ∈ Icc ⌈x₀-M/h⌉₊ ⌊x₀+M/h⌋₊,
        exp (-b*(((i:ℝ)-x₀)*h)^2) -
      ∫ x in (-M)..M, exp (-b*x^2)| ≤ 6*h := by
  let g : ℝ → ℝ := fun x => exp (-b*x^2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v =>
    hg_cont.intervalIntegrable u v
  have hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩
  have hg_mono : MonotoneOn g (Set.Iic 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    have hsq : y^2 ≤ x^2 := by nlinarith
    exact exp_le_exp.mpr (by nlinarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have hsq : x^2 ≤ y^2 := by nlinarith
    exact exp_le_exp.mpr (by nlinarith)
  let a_lo : ℕ := ⌈x₀-M/h⌉₊
  let a_hi : ℕ := ⌊x₀+M/h⌋₊
  let m₀ : ℕ := ⌊x₀⌋₊
  let y : ℕ → ℝ := fun i => ((i:ℝ)-x₀)*h
  have hx₀_pos : 0 < x₀ := by have : 0 < M/h := div_pos hM hh; linarith
  have hx_sub_pos : 0 < x₀-M/h := by linarith
  have hx_add_nn : 0 ≤ x₀+M/h := by have : 0 < M/h := div_pos hM hh; linarith
  have ha_lo_ge : x₀-M/h ≤ a_lo := Nat.le_ceil _
  have ha_lo_lt : (a_lo:ℝ) < x₀-M/h+1 := Nat.ceil_lt_add_one hx_sub_pos.le
  have hm₀_le : (m₀:ℝ) ≤ x₀ := Nat.floor_le hx₀_pos.le
  have hm₀_lt : x₀ < (m₀:ℝ)+1 := Nat.lt_floor_add_one x₀
  have ha_hi_le : (a_hi:ℝ) ≤ x₀+M/h := Nat.floor_le hx_add_nn
  have ha_hi_lt : x₀+M/h < (a_hi:ℝ)+1 := Nat.lt_floor_add_one _
  have h2mh : 2 ≤ M/h := (le_div_iff₀ hh).mpr hMh
  have ha_lo_lt_m₀ : a_lo ≤ m₀ := by
    have : (a_lo:ℝ) < (m₀:ℝ)+1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hm₀_succ_le_hi : m₀+1 ≤ a_hi := by
    have : ((m₀+1 : ℕ) : ℝ) ≤ x₀+M/h := by push_cast; linarith
    exact Nat.le_floor this
  have hy_lo_ge : -M ≤ y a_lo := by
    dsimp only [y]
    have hlo : -(M/h) ≤ (a_lo:ℝ)-x₀ := by linarith
    calc -M = -(M/h)*h := by field_simp
      _ ≤ ((a_lo:ℝ)-x₀)*h := mul_le_mul_of_nonneg_right hlo hh.le
  have hy_lo_lt : y a_lo < -M+h := by
    dsimp only [y]
    have hlo : (a_lo:ℝ)-x₀ < -(M/h)+1 := by linarith
    calc ((a_lo:ℝ)-x₀)*h < (-(M/h)+1)*h := mul_lt_mul_of_pos_right hlo hh
      _ = -M+h := by field_simp
  have hy_hi_le : y a_hi ≤ M := by
    dsimp only [y]
    have hhi : (a_hi:ℝ)-x₀ ≤ M/h := by linarith
    calc ((a_hi:ℝ)-x₀)*h ≤ (M/h)*h := mul_le_mul_of_nonneg_right hhi hh.le
      _ = M := by field_simp
  have hy_hi_gt : M-h < y a_hi := by
    dsimp only [y]
    have hhi : M/h-1 < (a_hi:ℝ)-x₀ := by linarith
    calc M-h = (M/h-1)*h := by field_simp
      _ < ((a_hi:ℝ)-x₀)*h := mul_lt_mul_of_pos_right hhi hh
  have hy_step : ∀ i : ℕ, y (i+1) = y i+h := fun i => by
    dsimp only [y]; push_cast; ring
  have hy_m₀_le : y m₀ ≤ 0 := by
    dsimp only [y]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  have hy_m₀_gt : -h < y m₀ := by
    dsimp only [y]; nlinarith
  have hy_m₀1_pos : 0 < y (m₀+1) := by
    dsimp only [y]; push_cast; exact mul_pos (by linarith) hh
  have hy_m₀1_le : y (m₀+1) ≤ h := by
    dsimp only [y]; push_cast; nlinarith
  have hcell_lo : ∀ i ∈ Ico a_lo m₀,
      h*g (y i) ≤ ∫ x in y i..y (i+1), g x ∧
        ∫ x in y i..y (i+1), g x ≤ h*g (y (i+1)) := by
    intro i hi
    have him : i+1 ≤ m₀ := (mem_Ico.mp hi).2
    have hy1 : y (i+1) ≤ 0 := by
      dsimp only [y]
      have : ((i+1 : ℕ) : ℝ) ≤ m₀ := by exact_mod_cast him
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    have hy01 : y i ≤ y (i+1) := by rw [hy_step]; linarith
    have hconst_lo : h*g (y i) = ∫ _ in y i..y (i+1), g (y i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    have hconst_hi : h*g (y (i+1)) = ∫ _ in y i..y (i+1), g (y (i+1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    constructor
    · rw [hconst_lo]
      refine intervalIntegral.integral_mono_on hy01 intervalIntegrable_const (hg_int _ _) fun x hx => ?_
      exact hg_mono (hy01.trans hy1) (hx.2.trans hy1) hx.1
    · rw [hconst_hi]
      refine intervalIntegral.integral_mono_on hy01 (hg_int _ _) intervalIntegrable_const fun x hx => ?_
      exact hg_mono (hx.2.trans hy1) hy1 hx.2
  have hcell_hi : ∀ i ∈ Ico (m₀+1) a_hi,
      h*g (y (i+1)) ≤ ∫ x in y i..y (i+1), g x ∧
        ∫ x in y i..y (i+1), g x ≤ h*g (y i) := by
    intro i hi
    have hmi : m₀+1 ≤ i := (mem_Ico.mp hi).1
    have hy0 : 0 ≤ y i := by
      dsimp only [y]
      have : ((m₀+1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hmi
      push_cast at this
      exact mul_nonneg (by linarith) hh.le
    have hy01 : y i ≤ y (i+1) := by rw [hy_step]; linarith
    have hconst_lo : h*g (y (i+1)) = ∫ _ in y i..y (i+1), g (y (i+1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hy_step, add_sub_cancel_left]
    have hconst_hi : h*g (y i) = ∫ _ in y i..y (i+1), g (y i) := by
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
  have hI_lo_le : ∫ x in y a_lo..y m₀, g x ≤ h * ∑ i ∈ Ico a_lo m₀, g (y (i+1)) := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico ha_lo_lt_m₀]
    · exact sum_le_sum fun i hi => (hcell_lo i hi).2
    · intro k _; exact hg_int _ _
  have hI_hi_ge : h * ∑ i ∈ Ico (m₀+1) a_hi, g (y (i+1)) ≤
      ∫ x in y (m₀+1)..y a_hi, g x := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hm₀_succ_le_hi]
    · exact sum_le_sum fun i hi => (hcell_hi i hi).1
    · intro k _; exact hg_int _ _
  have hI_hi_le : ∫ x in y (m₀+1)..y a_hi, g x ≤
      h * ∑ i ∈ Ico (m₀+1) a_hi, g (y i) := by
    rw [mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hm₀_succ_le_hi]
    · exact sum_le_sum fun i hi => (hcell_hi i hi).2
    · intro k _; exact hg_int _ _
  have hgap : ∀ u v : ℝ, u ≤ v → v-u ≤ h →
      0 ≤ ∫ x in u..v, g x ∧ ∫ x in u..v, g x ≤ h := by
    intro u v huv hvh
    constructor
    · exact intervalIntegral.integral_nonneg huv fun x _ => (hg_range x).1
    · calc ∫ x in u..v, g x ≤ ∫ _ in u..v, (1:ℝ) :=
            intervalIntegral.integral_mono_on huv (hg_int u v) intervalIntegrable_const
              fun x _ => (hg_range x).2
        _ = v-u := by simp
        _ ≤ h := hvh
  have hgap1 := hgap (-M) (y a_lo) hy_lo_ge (by linarith)
  have hgap2 := hgap (y m₀) (y (m₀+1)) (by rw [hy_step]; linarith) (by rw [hy_step]; linarith)
  have hgap3 := hgap (y a_hi) M hy_hi_le (by linarith)
  have hsplit_int : ∫ x in (-M)..M, g x =
      (∫ x in (-M)..y a_lo, g x)+(∫ x in y a_lo..y m₀, g x) +
        (∫ x in y m₀..y (m₀+1), g x)+(∫ x in y (m₀+1)..y a_hi, g x) +
        (∫ x in y a_hi..M, g x) := by
    have s1 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y a_lo))
      (hg_int (y a_lo) (y m₀))).symm
    have s2 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y m₀))
      (hg_int (y m₀) (y (m₀+1)))).symm
    have s3 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y (m₀+1)))
      (hg_int (y (m₀+1)) (y a_hi))).symm
    have s4 := (intervalIntegral.integral_add_adjacent_intervals (hg_int (-M) (y a_hi))
      (hg_int (y a_hi) M)).symm
    linarith
  have hsum_split :
      ∑ i ∈ Icc a_lo a_hi, g (y i) =
        (∑ i ∈ Ico a_lo m₀, g (y i))+g (y m₀) +
          (g (y (m₀+1)) + ∑ i ∈ Ico (m₀+1) a_hi, g (y (i+1))) := by
    have hIcc1 : Icc a_lo a_hi = Icc a_lo m₀ ∪ Icc (m₀+1) a_hi := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc a_lo m₀) (Icc (m₀+1) a_hi) :=
      disjoint_left.mpr fun i h1 h2 => by
        simp only [mem_Icc] at h1 h2; omega
    have hpart1 : ∑ i ∈ Icc a_lo m₀, g (y i) =
        (∑ i ∈ Ico a_lo m₀, g (y i))+g (y m₀) := by
      rw [← Ico_insert_right ha_lo_lt_m₀, sum_insert (by simp)]
      ring
    have hpart2 : ∑ i ∈ Icc (m₀+1) a_hi, g (y i) =
        g (y (m₀+1)) + ∑ i ∈ Ico (m₀+1) a_hi, g (y (i+1)) := by
      have hbi : ∑ i ∈ Icc (m₀+1) a_hi, g (y i) =
          g (y (m₀+1)) + ∑ i ∈ Ioc (m₀+1) a_hi, g (y i) := by
        rw [← Ioc_insert_left hm₀_succ_le_hi, sum_insert (by simp)]
      have hshift : ∑ i ∈ Ico (m₀+1) a_hi, g (y (i+1)) =
          ∑ i ∈ Ioc (m₀+1) a_hi, g (y i) := by
        refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi; simp only [mem_Ioc]; omega
        · intro i _ j _ h; omega
        · intro b hb; simp only [mem_Ioc] at hb
          exact ⟨b-1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hbi, hshift]
    rw [hIcc1, sum_union hdisj, hpart1, hpart2]
  have hsum_split2 :
      ∑ i ∈ Icc a_lo a_hi, g (y i) =
        (g (y a_lo) + ∑ i ∈ Ico a_lo m₀, g (y (i+1))) +
          ((∑ i ∈ Ico (m₀+1) a_hi, g (y i))+g (y a_hi)) := by
    have hIcc1 : Icc a_lo a_hi = Icc a_lo m₀ ∪ Icc (m₀+1) a_hi := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc a_lo m₀) (Icc (m₀+1) a_hi) :=
      disjoint_left.mpr fun i h1 h2 => by
        simp only [mem_Icc] at h1 h2; omega
    have hpart1 : ∑ i ∈ Icc a_lo m₀, g (y i) =
        g (y a_lo) + ∑ i ∈ Ico a_lo m₀, g (y (i+1)) := by
      have hbi : ∑ i ∈ Icc a_lo m₀, g (y i) =
          g (y a_lo) + ∑ i ∈ Ioc a_lo m₀, g (y i) := by
        rw [← Ioc_insert_left ha_lo_lt_m₀, sum_insert (by simp)]
      have hshift : ∑ i ∈ Ico a_lo m₀, g (y (i+1)) =
          ∑ i ∈ Ioc a_lo m₀, g (y i) := by
        refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi; simp only [mem_Ioc]; omega
        · intro i _ j _ h; omega
        · intro b hb; simp only [mem_Ioc] at hb
          exact ⟨b-1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hbi, hshift]
    have hpart2 : ∑ i ∈ Icc (m₀+1) a_hi, g (y i) =
        (∑ i ∈ Ico (m₀+1) a_hi, g (y i))+g (y a_hi) := by
      rw [← Ico_insert_right hm₀_succ_le_hi, sum_insert (by simp)]
      ring
    rw [hIcc1, sum_union hdisj, hpart1, hpart2]
  change |h * ∑ i ∈ Icc a_lo a_hi, g (y i) - ∫ x in (-M)..M, g x| ≤ 6*h
  rw [abs_le]
  constructor
  · have halo_nn : 0 ≤ h*g (y a_lo) := mul_nonneg hh.le (hg_range (y a_lo)).1
    have hahi_nn : 0 ≤ h*g (y a_hi) := mul_nonneg hh.le (hg_range (y a_hi)).1
    have hsplit2 : h * ∑ i ∈ Icc a_lo a_hi, g (y i) =
        h*g (y a_lo)+h * ∑ i ∈ Ico a_lo m₀, g (y (i+1)) +
          h * ∑ i ∈ Ico (m₀+1) a_hi, g (y i)+h*g (y a_hi) := by
      rw [hsum_split2]; ring
    linarith [hgap1.2, hgap2.2, hgap3.2, hI_lo_le, hI_hi_le, hsplit_int, hsplit2, hh]
  · have hm₀_ub : h*g (y m₀) ≤ h :=
      mul_le_of_le_one_right hh.le (hg_range (y m₀)).2
    have hm₀1_ub : h*g (y (m₀+1)) ≤ h :=
      mul_le_of_le_one_right hh.le (hg_range (y (m₀+1))).2
    have hsplit1 : h * ∑ i ∈ Icc a_lo a_hi, g (y i) =
        h * ∑ i ∈ Ico a_lo m₀, g (y i)+h*g (y m₀) +
          h*g (y (m₀+1))+h * ∑ i ∈ Ico (m₀+1) a_hi, g (y (i+1)) := by
      rw [hsum_split]; ring
    linarith [hgap1.1, hgap2.1, hgap3.1, hI_lo_ge, hI_hi_ge, hsplit_int, hsplit1, hh]

private lemma normDen_eq_one_of_one {a : ℝ} (r:ℕ) : normDen 1 a r = 1 := by
  unfold normDen
  simp only [pow_one]
  exact binomP_sum_eq_one r (paramP a)

private lemma pow_ratio_close_of_close {l : ℕ} {s e δs ε₀ : ℝ}
    (hl : 0 < l) (hs_nn : 0 ≤ s) (he_pos : 0 < e) (hδs_pos : 0 < δs)
    (hδs_l4 : (l:ℝ)*δs ≤ 1/4) (hδs_eps : (l:ℝ)*δs ≤ ε₀/32) (hε₀_pos : 0 < ε₀)
    (hr_diff : |s/e-1| ≤ δs) :
    |s^l/e^l-1| ≤ ε₀/16 := by
  have hδs_half : δs ≤ 1/2 := by
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have h1 : δs ≤ (l:ℝ)*δs := le_mul_of_one_le_left hδs_pos.le hl1
    linarith
  have hq_nn : 0 ≤ s/e := div_nonneg hs_nn he_pos.le
  have hsub_ub : (1+δs)^l-1 ≤ ε₀/16 := by
    have hlδ_nn : 0 ≤ (l:ℝ)*δs := mul_nonneg (Nat.cast_nonneg l) hδs_pos.le
    have hexp1 : 1+δs ≤ exp δs := by linarith [add_one_le_exp δs]
    have hexp2 : (1+δs)^l ≤ exp ((l:ℝ)*δs) := by
      calc (1+δs)^l ≤ (exp δs)^l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l:ℝ)*δs) := by rw [← exp_nat_mul]
    have hexp3 : exp ((l:ℝ)*δs)-1 ≤ 2*((l:ℝ)*δs) := by
      have h1 := abs_exp_sub_one_le (by rw [abs_of_nonneg hlδ_nn]; linarith [hδs_l4])
      rw [abs_of_nonneg hlδ_nn] at h1
      exact (abs_le.mp h1).2
    linarith
  have hsub_lb : 1-(1-δs)^l ≤ ε₀/16 := by
    have h1d : 0 ≤ 1-δs := by linarith [hδs_half]
    have hber : ∀ m : ℕ, 1-(m:ℝ)*δs ≤ (1-δs)^m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        push_cast
        have hmul := mul_le_mul_of_nonneg_left ih h1d
        have hid : (1-δs)*(1-(k:ℝ)*δs) =
            1-((k:ℝ)+1)*δs+(k:ℝ)*δs^2 := by ring
        have hsq : 0 ≤ (k:ℝ)*δs^2 := by positivity
        linarith
    linarith [hber l]
  have hq_lo : 1-δs ≤ s/e := by linarith [(abs_le.mp hr_diff).1]
  have hq_hi : s/e ≤ 1+δs := by linarith [(abs_le.mp hr_diff).2]
  have h1d : 0 ≤ 1-δs := by linarith [hδs_half]
  have hpow_lo : (1-δs)^l ≤ (s/e)^l := pow_le_pow_left₀ h1d hq_lo l
  have hpow_hi : (s/e)^l ≤ (1+δs)^l := pow_le_pow_left₀ hq_nn hq_hi l
  rw [div_pow] at hpow_lo hpow_hi
  rw [abs_le]
  constructor <;> linarith

private lemma normDen_bulk_close {l r a_lo a_hi : ℕ} {α σ M h δs ε₀ : ℝ}
    (hl2 : 2 ≤ l) (hp0 : 0 < α) (hp1 : α < 1) (hσ_pos : 0 < σ) (hM_pos : 0 < M)
    (hh_pos : 0 < h) (hMh : 2*h ≤ M) (hx₀_ge : M/h+1 ≤ α*r)
    (hh_def : h = 1/(σ * √r))
    (hσ_def : σ = √(α*(1-α))) (hr_pos : (0:ℝ) < r)
    (hδs_pos : 0 < δs) (hδs_l4 : (l:ℝ)*δs ≤ 1/4) (hδs_eps : (l:ℝ)*δs ≤ ε₀/32)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (ha_lo_def : a_lo = ⌈α*r-M/h⌉₊) (ha_hi_def : a_hi = ⌊α*r+M/h⌋₊)
    (h_err_h : 48 * √l/(√(2*π)*σ*ε₀) ≤ √r)
    (hM_bulk : |(√l / √(2*π)) *
        (∫ x in (-M)..M, exp (-((l:ℝ)/2)*x^2))-1| < ε₀/4)
    (hterm_ratio : ∀ i ∈ Icc a_lo a_hi,
        |(√(2*π*r)*σ*binomP r α i) /
          exp (-((i:ℝ)-α*r)^2/(2*r*(α*(1-α))))-1| ≤ δs) :
    |(∑ i ∈ Icc a_lo a_hi, binomP r α i^l) *
        (√l*(√(2*π*r)*σ)^(l-1))-1| ≤ ε₀/2 := by
  have hl : 0 < l := Nat.lt_of_lt_of_le (by norm_num) hl2
  let b : ℝ := (l:ℝ)/2
  have hb_pos : 0 < b := by positivity
  have hsqr_pos : 0 < √r := sqrt_pos.mpr hr_pos
  let W : ℝ := √(2*π*r)*σ
  have hW_pos : 0 < W := by positivity
  have hW_eq_h : W = √(2*π)/h := by
    dsimp only [W]
    rw [hh_def, show 2*π*(r:ℝ) = (2*π)*(r:ℝ) by ring,
      sqrt_mul (by positivity)]
    field_simp
  let S : ℕ → ℝ := fun i => W*binomP r α i
  let E : ℕ → ℝ := fun i => exp (-((i:ℝ)-α*r)^2/(2*r*(α*(1-α))))
  have hterm_pow : ∀ i ∈ Icc a_lo a_hi, |(S i)^l/(E i)^l-1| ≤ ε₀/16 :=
    fun i hi => pow_ratio_close_of_close hl
      (mul_nonneg hW_pos.le (binomP_nonneg hp0.le hp1.le i)) (exp_pos _)
      hδs_pos hδs_l4 hδs_eps hε₀_pos (hterm_ratio i hi)
  have hE_eq : ∀ i : ℕ, (E i)^l = exp (-b*(((i:ℝ)-α*r)*h)^2) := by
    intro i
    dsimp only [E, b]
    rw [hh_def, ← exp_nat_mul]
    congr 1
    have hσ2 : α*(1-α) = σ^2 := by
      rw [hσ_def]
      exact (sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le).symm
    rw [hσ2]
    have hne : σ ≠ 0 := hσ_pos.ne'
    have hrne : (r:ℝ) ≠ 0 := hr_pos.ne'
    have hsqne : √r ≠ 0 := hsqr_pos.ne'
    field_simp
    rw [sq_sqrt hr_pos.le]
    ring
  let C : ℝ := √l / √(2*π)
  have hC_pos : 0 < C := by positivity
  let R_sum : ℝ := h * ∑ i ∈ Icc a_lo a_hi, exp (-b*(((i:ℝ)-α*r)*h)^2)
  let I_val : ℝ := ∫ x in (-M)..M, exp (-b*x^2)
  have hRiem := gaussian_riemann_sum_close hb_pos hM_pos hh_pos hMh hx₀_ge
  have hRiem' : |C*R_sum-C*I_val| ≤ ε₀/8 := by
    have hmul : C*R_sum-C*I_val = C*(R_sum-I_val) := by ring
    rw [hmul, abs_mul, abs_of_pos hC_pos]
    have h6Ch : C*(6*h) ≤ ε₀/8 := by
      have hstep : C*(6*h) =
          6 * √l/(√(2*π)*σ * √r) := by
        dsimp only [C]; rw [hh_def]; ring
      rw [hstep]
      have h1' : 48 * √l ≤ √r*(√(2*π)*σ*ε₀) :=
        (div_le_iff₀ (by positivity)).mp h_err_h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 6 * √l*8 = 48 * √l := by ring
        _ ≤ √r*(√(2*π)*σ*ε₀) := h1'
        _ = ε₀*(√(2*π)*σ * √r) := by ring
    calc C * |R_sum-I_val| ≤ C*(6*h) := by
          gcongr
          simpa only [R_sum, I_val, ha_lo_def, ha_hi_def] using hRiem
      _ ≤ ε₀/8 := h6Ch
  have hCR_close : |C*R_sum-1| ≤ 3*ε₀/8 := by
    calc |C*R_sum-1|
        = |(C*R_sum-C*I_val)+(C*I_val-1)| := by ring_nf
      _ ≤ |C*R_sum-C*I_val| + |C*I_val-1| := abs_add_le _ _
      _ ≤ ε₀/8+ε₀/4 := add_le_add hRiem' (by simpa only [C, I_val, b] using hM_bulk.le)
      _ = 3*ε₀/8 := by ring
  have hCR_le2 : C*R_sum ≤ 2 := by
    linarith [(abs_le.mp hCR_close).2, hε₀_le1]
  have hB_eq : (∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1)) =
      C*(h * ∑ i ∈ Icc a_lo a_hi, (S i)^l) := by
    have hW_ne : W ≠ 0 := hW_pos.ne'
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hpi_ne : √(2*π) ≠ 0 := by positivity
    calc (∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1))
        = (∑ i ∈ Icc a_lo a_hi, (binomP r α i^l*W^l))*(√l/W) := by
            have hWl : W^l = W^(l-1)*W := by
              conv_lhs => rw [show l = (l-1)+1 by omega, pow_succ]
            rw [sum_mul, sum_mul]
            refine sum_congr rfl fun i _ => ?_
            have hWcancel : W*(√l/W) = √l := mul_div_cancel₀ _ hW_ne
            rw [hWl]
            calc binomP r α i^l*(√l*W^(l-1))
                = binomP r α i^l*(W^(l-1)*(W*(√l/W))) := by
                    rw [hWcancel]; ring
              _ = binomP r α i^l*(W^(l-1)*W)*(√l/W) := by ring
      _ = C*(h * ∑ i ∈ Icc a_lo a_hi, (S i)^l) := by
            have hS_pow : ∀ i : ℕ, binomP r α i^l*W^l = (S i)^l := fun i => by
              dsimp only [S]; ring
            simp_rw [hS_pow]
            dsimp only [C]
            rw [hW_eq_h]
            field_simp
  have hB_R : |(∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1)) -
      C*R_sum| ≤ ε₀/8 := by
    rw [hB_eq, ← mul_sub, abs_mul, abs_of_pos hC_pos]
    have hsum_diff : |h * ∑ i ∈ Icc a_lo a_hi, (S i)^l-R_sum| ≤ (ε₀/16)*R_sum := by
      have h1 : h * ∑ i ∈ Icc a_lo a_hi, (S i)^l-R_sum =
          h * ∑ i ∈ Icc a_lo a_hi, ((S i)^l-(E i)^l) := by
        dsimp only [R_sum]
        simp_rw [← hE_eq, sum_sub_distrib]
        ring
      rw [h1, abs_mul, abs_of_pos hh_pos]
      have h2 : |∑ i ∈ Icc a_lo a_hi, ((S i)^l-(E i)^l)| ≤
          ∑ i ∈ Icc a_lo a_hi, |(S i)^l-(E i)^l| :=
        abs_sum_le_sum_abs _ _
      have h3 : ∑ i ∈ Icc a_lo a_hi, |(S i)^l-(E i)^l| ≤
          (ε₀/16) * ∑ i ∈ Icc a_lo a_hi, (E i)^l := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hEi : 0 < (E i)^l := pow_pos (exp_pos _) l
        have hident : (S i)^l-(E i)^l = ((S i)^l/(E i)^l-1)*(E i)^l := by
          field_simp [hEi.ne']
        rw [hident, abs_mul, abs_of_pos hEi]
        exact mul_le_mul_of_nonneg_right (hterm_pow i hi) hEi.le
      calc h * |∑ i ∈ Icc a_lo a_hi, ((S i)^l-(E i)^l)|
          ≤ h * ∑ i ∈ Icc a_lo a_hi, |(S i)^l-(E i)^l| :=
            mul_le_mul_of_nonneg_left h2 hh_pos.le
        _ ≤ h*((ε₀/16) * ∑ i ∈ Icc a_lo a_hi, (E i)^l) :=
            mul_le_mul_of_nonneg_left h3 hh_pos.le
        _ = (ε₀/16)*R_sum := by
            dsimp only [R_sum]
            simp_rw [← hE_eq]
            ring
    calc C * |h * ∑ i ∈ Icc a_lo a_hi, (S i)^l-R_sum|
        ≤ C*((ε₀/16)*R_sum) := mul_le_mul_of_nonneg_left hsum_diff hC_pos.le
      _ = (ε₀/16)*(C*R_sum) := by ring
      _ ≤ (ε₀/16)*2 := mul_le_mul_of_nonneg_left hCR_le2 (by positivity)
      _ = ε₀/8 := by ring
  calc |(∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1))-1|
      = |((∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1)) -
          C*R_sum)+(C*R_sum-1)| := by ring_nf
    _ ≤ |(∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1)) -
          C*R_sum| + |C*R_sum-1| := abs_add_le _ _
    _ ≤ ε₀/8+3*ε₀/8 := add_le_add hB_R hCR_close
    _ = ε₀/2 := by ring

private lemma normDen_tails_small {l r a_lo a_hi : ℕ} {α σ M h δs ε₀ : ℝ}
    (hl2 : 2 ≤ l) (hp0 : 0 < α) (hp1 : α < 1) (hσ_pos : 0 < σ) (hh_pos : 0 < h)
    (hMh : 2*h ≤ M) (hM_ge3 : 3 ≤ M)
    (hx₀_ge : M/h+1 ≤ α*r) (hMh_eq : M/h = M*σ * √r)
    (hσ_def : σ = √(α*(1-α))) (h1_le_σr : 1 ≤ σ * √r)
    (hr_pos : (0:ℝ) < r) (hδs_pos : 0 < δs) (hδs_l4 : (l:ℝ)*δs ≤ 1/4)
    (ha_lo_def : a_lo = ⌈α*r-M/h⌉₊) (ha_hi_def : a_hi = ⌊α*r+M/h⌋₊)
    (ha_lo_le_hi : a_lo ≤ a_hi) (ha_hi_lt_r : a_hi < r)
    (hM_tail : 2 * √l*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) < ε₀/8)
    (hterm_ratio : ∀ i ∈ Icc a_lo a_hi,
        |(√(2*π*r)*σ*binomP r α i) /
          exp (-((i:ℝ)-α*r)^2/(2*r*(α*(1-α))))-1| ≤ δs) :
    (∑ i ∈ range a_lo, binomP r α i^l) *
        (√l*(√(2*π*r)*σ)^(l-1)) ≤ ε₀/8 ∧
      (∑ i ∈ Ioc a_hi r, binomP r α i^l) *
        (√l*(√(2*π*r)*σ)^(l-1)) ≤ ε₀/8 := by
  have hl_pos : (0:ℝ) < l := by positivity
  have hsqrt_l_pos : 0 < √l := sqrt_pos.mpr hl_pos
  let W : ℝ := √(2*π*r)*σ
  have hW_pos : 0 < W := by positivity
  let S : ℕ → ℝ := fun i => W*binomP r α i
  let E : ℕ → ℝ := fun i => exp (-((i:ℝ)-α*r)^2/(2*r*(α*(1-α))))
  have hM1_nn : 0 ≤ M-1 := by linarith
  have hM2_div : 2 ≤ M/h := (le_div_iff₀ hh_pos).mpr hMh
  have hpow_ub_l : (1+δs)^l ≤ 2 := by
    have hlδ_nn : 0 ≤ (l:ℝ)*δs := mul_nonneg (Nat.cast_nonneg l) hδs_pos.le
    have hexp1 : 1+δs ≤ exp δs := by linarith [add_one_le_exp δs]
    have hexp2 : (1+δs)^l ≤ exp ((l:ℝ)*δs) := by
      calc (1+δs)^l ≤ (exp δs)^l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l:ℝ)*δs) := by rw [← exp_nat_mul]
    have hexp3 : |exp ((l:ℝ)*δs)-1| ≤ 2*((l:ℝ)*δs) := by
      have habs := abs_exp_sub_one_le (by rw [abs_of_nonneg hlδ_nn]; linarith [hδs_l4])
      rwa [abs_of_nonneg hlδ_nn] at habs
    linarith [(abs_le.mp hexp3).2, hδs_l4]
  have ha_lo_dist : (M-1)*σ * √r ≤ |((a_lo:ℝ)-α*r)| := by
    have ha_lo_le : (a_lo:ℝ) < α*r-M/h+1 := by
      rw [ha_lo_def]
      exact Nat.ceil_lt_add_one (by linarith [hx₀_ge])
    have h1' : α*r-(a_lo:ℝ) ≥ M*σ * √r-1 := by rw [← hMh_eq]; linarith
    have h2' : α*r-(a_lo:ℝ) ≤ |((a_lo:ℝ)-α*r)| := by
      calc α*r-(a_lo:ℝ) = -((a_lo:ℝ)-α*r) := by ring
        _ ≤ |((a_lo:ℝ)-α*r)| := neg_le_abs _
    have hsub : (M-1)*σ * √r = M*σ * √r-σ * √r := by ring
    linarith [h1_le_σr]
  have ha_hi_dist : (M-1)*σ * √r ≤ |((a_hi:ℝ)-α*r)| := by
    have ha_hi_gt : α*r+M/h-1 < (a_hi:ℝ) := by
      rw [ha_hi_def]
      linarith [Nat.lt_floor_add_one (α*r+M/h)]
    have h1' : (a_hi:ℝ)-α*r ≥ M*σ * √r-1 := by rw [← hMh_eq]; linarith
    have h2' : (a_hi:ℝ)-α*r ≤ |((a_hi:ℝ)-α*r)| := le_abs_self _
    have hsub : (M-1)*σ * √r = M*σ * √r-σ * √r := by ring
    linarith [h1_le_σr]
  have ha_lo_r : a_lo ≤ r := le_trans ha_lo_le_hi ha_hi_lt_r.le
  have ha_lo_mode : (a_lo:ℝ) ≤ (r+1 : ℝ)*α := by
    have hlo : (a_lo:ℝ) < α*r-M/h+1 := by
      rw [ha_lo_def]
      exact Nat.ceil_lt_add_one (by linarith [hx₀_ge])
    have hrα : (r+1 : ℝ)*α = α*r+α := by ring
    linarith [hlo, hM2_div, hp0, hrα]
  have ha_hi_mode : (r+1 : ℝ)*α ≤ (a_hi:ℝ)+1 := by
    have hhi : α*r+M/h < (a_hi:ℝ)+1 := by
      rw [ha_hi_def]
      exact Nat.lt_floor_add_one _
    have hrα : (r+1 : ℝ)*α = α*r+α := by ring
    linarith [hhi, hM2_div, hp1, hrα]
  have hE_tail_bound : ∀ k : ℕ, (M-1)*σ * √r ≤ |(k:ℝ)-α*r| →
      E k ≤ exp (-(M-1)^2/2) := by
    intro k hk
    dsimp only [E]
    apply exp_le_exp.mpr
    have hden_pos : 0 < 2*(r:ℝ)*(α*(1-α)) := by
      have : 0 < 1-α := sub_pos.mpr hp1
      positivity
    have hσ2 : α*(1-α) = σ^2 := by
      rw [hσ_def]
      exact (sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le).symm
    have hden_pos' : 0 < 2*(r:ℝ)*σ^2 := by positivity
    rw [hσ2, div_le_div_iff₀ hden_pos' (by norm_num)]
    have hsq : ((M-1)*σ * √r)^2 ≤ |(k:ℝ)-α*r| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk 2
    rw [sq_abs] at hsq
    have hval : ((M-1)*σ * √r)^2 = (M-1)^2*σ^2*r := by
      rw [mul_pow, mul_pow, sq_sqrt hr_pos.le]
    have hmul2 : (M-1)^2*(2*(r:ℝ)*σ^2) = 2*((M-1)^2*σ^2*r) := by ring
    linarith [hval, hsq, hmul2]
  have hS_pow_bound : ∀ k ∈ Icc a_lo a_hi,
      (M-1)*σ * √r ≤ |(k:ℝ)-α*r| →
      √l*(S k)^(l-1) ≤ ε₀/8 := by
    intro k hk hdist
    have hSk_le : S k ≤ (1+δs)*E k := by
      have hEi : 0 < E k := exp_pos _
      have hst := (abs_le.mp (hterm_ratio k hk)).2
      have h1 : S k/E k ≤ 1+δs := by linarith
      exact (div_le_iff₀ hEi).mp h1
    have h1d_pow : (1+δs)^(l-1) ≤ 2 :=
      (pow_le_pow_right₀ (by linarith [hδs_pos]) (Nat.sub_le l 1)).trans hpow_ub_l
    have hEk_pow : (E k)^(l-1) ≤ exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) := by
      calc (E k)^(l-1)
          ≤ (exp (-(M-1)^2/2))^(l-1) :=
            pow_le_pow_left₀ (exp_pos _).le (hE_tail_bound k hdist) (l-1)
        _ = exp (((l-1 : ℕ) : ℝ)*(-(M-1)^2/2)) := by rw [← exp_nat_mul]
        _ = exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) := by ring_nf
    have hSk_pow : (S k)^(l-1) ≤
        2*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) := by
      calc (S k)^(l-1)
          ≤ ((1+δs)*E k)^(l-1) :=
            pow_le_pow_left₀ (mul_nonneg hW_pos.le (binomP_nonneg hp0.le hp1.le k)) hSk_le _
        _ = (1+δs)^(l-1)*(E k)^(l-1) := mul_pow _ _ _
        _ ≤ 2*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) :=
            mul_le_mul h1d_pow hEk_pow (pow_nonneg (exp_pos _).le _) (by norm_num)
    calc √l*(S k)^(l-1)
        ≤ √l*(2*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2)) :=
          mul_le_mul_of_nonneg_left hSk_pow hsqrt_l_pos.le
      _ = 2 * √l*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) := by ring
      _ ≤ ε₀/8 := hM_tail.le
  constructor
  · have hsum_le : ∑ i ∈ range a_lo, binomP r α i^l ≤ (binomP r α a_lo)^(l-1) := by
      have h1 : ∑ i ∈ range a_lo, binomP r α i^l ≤
          ∑ i ∈ range a_lo, (binomP r α a_lo)^(l-1)*binomP r α i := by
        refine sum_le_sum fun i hi => ?_
        have hia : i ≤ a_lo := (mem_range.mp hi).le
        have hbi : binomP r α i ≤ binomP r α a_lo :=
          binomP_mono_left hp0 hp1 hia ha_lo_r ha_lo_mode
        have hl1 : l = (l-1)+1 := by omega
        conv_lhs => rw [hl1, pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (binomP_nonneg hp0.le hp1.le i) hbi (l-1))
          (binomP_nonneg hp0.le hp1.le i)
      have h2 : ∑ i ∈ range a_lo, binomP r α i ≤ 1 := by
        calc ∑ i ∈ range a_lo, binomP r α i
            ≤ ∑ i ∈ range (r+1), binomP r α i :=
              sum_le_sum_of_subset_of_nonneg
                (range_mono (by omega))
                (fun _ _ _ => binomP_nonneg hp0.le hp1.le _)
          _ = 1 := binomP_sum_eq_one r α
      calc ∑ i ∈ range a_lo, binomP r α i^l
          ≤ ∑ i ∈ range a_lo, (binomP r α a_lo)^(l-1)*binomP r α i := h1
        _ = (binomP r α a_lo)^(l-1) * ∑ i ∈ range a_lo, binomP r α i := by
            rw [mul_sum]
        _ ≤ (binomP r α a_lo)^(l-1)*1 :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (binomP_nonneg hp0.le hp1.le a_lo) _)
        _ = (binomP r α a_lo)^(l-1) := mul_one _
    calc (∑ i ∈ range a_lo, binomP r α i^l)*(√l*W^(l-1))
        ≤ (binomP r α a_lo)^(l-1)*(√l*W^(l-1)) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = √l*(S a_lo)^(l-1) := by dsimp only [S]; rw [mul_pow]; ring
      _ ≤ ε₀/8 :=
          hS_pow_bound a_lo (mem_Icc.mpr ⟨le_rfl, ha_lo_le_hi⟩) ha_lo_dist
  · have hsum_le : ∑ i ∈ Ioc a_hi r, binomP r α i^l ≤ (binomP r α a_hi)^(l-1) := by
      have h1 : ∑ i ∈ Ioc a_hi r, binomP r α i^l ≤
          ∑ i ∈ Ioc a_hi r, (binomP r α a_hi)^(l-1)*binomP r α i := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hai, hir⟩ := mem_Ioc.mp hi
        have hbi : binomP r α i ≤ binomP r α a_hi :=
          binomP_anti_right hp0 hp1 hai.le hir ha_hi_mode
        have hl1 : l = (l-1)+1 := by omega
        conv_lhs => rw [hl1, pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (binomP_nonneg hp0.le hp1.le i) hbi (l-1))
          (binomP_nonneg hp0.le hp1.le i)
      have h2 : ∑ i ∈ Ioc a_hi r, binomP r α i ≤ 1 := by
        calc ∑ i ∈ Ioc a_hi r, binomP r α i
            ≤ ∑ i ∈ range (r+1), binomP r α i :=
              sum_le_sum_of_subset_of_nonneg
                (fun i hi => mem_range.mpr (by
                  have := (mem_Ioc.mp hi).2; omega))
                (fun _ _ _ => binomP_nonneg hp0.le hp1.le _)
          _ = 1 := binomP_sum_eq_one r α
      calc ∑ i ∈ Ioc a_hi r, binomP r α i^l
          ≤ ∑ i ∈ Ioc a_hi r, (binomP r α a_hi)^(l-1)*binomP r α i := h1
        _ = (binomP r α a_hi)^(l-1) * ∑ i ∈ Ioc a_hi r, binomP r α i := by
            rw [mul_sum]
        _ ≤ (binomP r α a_hi)^(l-1)*1 :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (binomP_nonneg hp0.le hp1.le a_hi) _)
        _ = (binomP r α a_hi)^(l-1) := mul_one _
    calc (∑ i ∈ Ioc a_hi r, binomP r α i^l)*(√l*W^(l-1))
        ≤ (binomP r α a_hi)^(l-1)*(√l*W^(l-1)) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = √l*(S a_hi)^(l-1) := by dsimp only [S]; rw [mul_pow]; ring
      _ ≤ ε₀/8 :=
          hS_pow_bound a_hi (mem_Icc.mpr ⟨ha_lo_le_hi, le_rfl⟩) ha_hi_dist

private lemma tendsto_normDen {l : ℕ} {a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    Tendsto (fun r : ℕ => normDen l a r *
        (√l*(√(2*π*r*(paramP a*paramQ a)))^(l-1)))
      atTop (𝓝 1) := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · simp only [Nat.cast_one, sqrt_one, Nat.sub_self, pow_zero, mul_one,
      normDen_eq_one_of_one]
    exact tendsto_const_nhds
  · have hp0 := paramP_pos ha
    have hp1 := paramP_lt_one ha
    have hq_eq : 1-paramP a = paramQ a := one_sub_paramP ha
    let α := paramP a
    let σ := √(α*(1-α))
    have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
    let b : ℝ := (l:ℝ)/2
    have hb_pos : 0 < b := by positivity
    have hint : Integrable (fun x : ℝ => exp (-b*x^2)) volume :=
      integrable_exp_neg_mul_sq hb_pos
    have hI_lim : Tendsto (fun M : ℝ => ∫ x in (-M)..M, exp (-b*x^2)) atTop
        (𝓝 (∫ x : ℝ, exp (-b*x^2))) :=
      intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have hI_val : ∫ x : ℝ, exp (-b*x^2) = √(π/b) :=
      integral_gaussian b
    have h_const_lim :
        Tendsto (fun M : ℝ =>
            (√l / √(2*π)) * ∫ x in (-M)..M, exp (-b*x^2))
          atTop (𝓝 1) := by
      have hprod1 : (√l / √(2*π)) * √(π/b) = 1 := by
        have hb_eq : π/b = 2*π/l := by dsimp only [b]; field_simp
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
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_const_lim (ε₀/4) (by positivity)
    have htail_lim :
        Tendsto (fun M : ℝ => 2 * √l*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2))
          atTop (𝓝 0) := by
      have hm1 : Tendsto (fun M : ℝ => M-1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_id
      have hm_pos : (0:ℝ) < ((l-1 : ℕ) : ℝ)/2 := by
        have : (1:ℝ) ≤ ((l-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l-1)
        linarith
      have hsq : Tendsto (fun M : ℝ => (((l-1 : ℕ) : ℝ)/2)*(M-1)^2) atTop atTop :=
        Tendsto.const_mul_atTop hm_pos ((tendsto_pow_atTop (by norm_num)).comp hm1)
      have hexp_lim :
          Tendsto (fun M : ℝ => exp (-((((l-1 : ℕ) : ℝ)/2)*(M-1)^2)))
            atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hsq
      have hmul := tendsto_const_nhds (x := 2 * √l).mul hexp_lim
      simp only [mul_zero] at hmul
      refine hmul.congr fun M => ?_
      ring_nf
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_lim (ε₀/8) (by positivity)
    let M : ℝ := max (max M₀ M₁) 3
    have hM_ge3 : 3 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by linarith
    have hM_bulk : |(√l / √(2*π)) *
        (∫ x in (-M)..M, exp (-b*x^2))-1| < ε₀/4 := by
      rw [← dist_eq]
      exact hM₀ M (le_trans (le_max_left _ _) (le_max_left _ _))
    have hM_tail : 2 * √l*exp (-((l-1 : ℕ) : ℝ)*(M-1)^2/2) < ε₀/8 := by
      have h := hM₁ M (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      exact h
    let δs : ℝ := min (ε₀/(32*l)) (1/(4*l))
    have hδs_pos : 0 < δs := by positivity
    obtain ⟨N₁, hN₁⟩ := binom_stirling_unif hp0 hp1 (M := M+1) (ε := δs) (by positivity) hδs_pos
    have hsq_tendsto : Tendsto (fun r : ℕ => √(r:ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    let B_r : ℝ := max (max (2/(M*σ)) ((M+2)/min α (1-α)))
      (max (48 * √l/(√(2*π)*σ*ε₀)) (1/σ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsq_tendsto.eventually_ge_atTop B_r)
    refine ⟨max N₁ (max N₂ 16), fun r hr => ?_⟩
    have hrN1 : N₁ ≤ r := (le_max_left _ _).trans hr
    have hrN2 : N₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hr16 : 16 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have hr_pos : (0:ℝ) < r := by positivity
    have hsqr_pos : 0 < √r := sqrt_pos.mpr hr_pos
    have hBr : B_r ≤ √r := hN₂ r hrN2
    have h_step_h : 2/(M*σ) ≤ √r :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hBr)
    have h_x0_ge : (M+2)/min α (1-α) ≤ √r :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hBr)
    have h_err_h : 48 * √l/(√(2*π)*σ*ε₀) ≤ √r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hBr)
    have h_sig_r : 1/σ ≤ √r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hBr)
    have h1_le_σr : 1 ≤ σ * √r := by
      have h1' : 1 ≤ √r*σ := (div_le_iff₀ hσ_pos).mp h_sig_r
      linarith
    let h : ℝ := 1/(σ * √r)
    have hh_pos : 0 < h := by positivity
    have hMh_eq : M/h = M*σ * √r := by dsimp only [h]; field_simp
    have hMh : 2*h ≤ M := by
      have h2' : 2 ≤ √r*(M*σ) := (div_le_iff₀ (mul_pos hM_pos hσ_pos)).mp h_step_h
      have h2'' : 2/M ≤ σ * √r := (div_le_iff₀ hM_pos).mpr (by linarith)
      dsimp only [h]
      rw [mul_one_div]
      exact (div_le_iff₀ (mul_pos hσ_pos hsqr_pos)).mpr (by
        calc 2 = (2/M)*M := by field_simp
          _ ≤ (σ * √r)*M := mul_le_mul_of_nonneg_right h2'' hM_pos.le
          _ = M*(σ * √r) := by ring)
    have hσ_le1 : σ ≤ 1 := by
      dsimp only [σ]
      calc √(α*(1-α)) ≤ √1 :=
            sqrt_le_sqrt (mul_le_one₀ hp1.le (by linarith) (by linarith))
        _ = 1 := sqrt_one
    have h4_le_sqr : 4 ≤ √r := by
      calc (4:ℝ) = √16 := by norm_num
        _ ≤ √r := sqrt_le_sqrt (by exact_mod_cast hr16)
    have hm1 : M+2 ≤ √r*min α (1-α) :=
      (div_le_iff₀ (lt_min hp0 (sub_pos.mpr hp1))).mp h_x0_ge
    have hx₀_ge : M/h+1 ≤ α*r := by
      have hm2 : (M+2) * √r ≤ α*r := by
        calc (M+2) * √r ≤ (√r*min α (1-α)) * √r :=
              mul_le_mul_of_nonneg_right hm1 hsqr_pos.le
          _ = min α (1-α)*(√r * √r) := by ring
          _ = min α (1-α)*r := by rw [mul_self_sqrt hr_pos.le]
          _ ≤ α*r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le
      have hms : M*σ * √r ≤ M * √r := by
        calc M*σ * √r = M * √r*σ := by ring
          _ ≤ M * √r*1 := mul_le_mul_of_nonneg_left hσ_le1 (by positivity)
          _ = M * √r := mul_one _
      have h1_le : M*σ * √r+1 ≤ (M+2) * √r := by
        linarith [hms, h4_le_sqr]
      rw [hMh_eq]
      linarith [h1_le, hm2]
    have h_hi_lt_r : α*r+M/h ≤ r-1 := by
      have hm2 : (M+2) * √r ≤ (1-α)*r := by
        calc (M+2) * √r ≤ (√r*min α (1-α)) * √r :=
              mul_le_mul_of_nonneg_right hm1 hsqr_pos.le
          _ = min α (1-α)*(√r * √r) := by ring
          _ = min α (1-α)*r := by rw [mul_self_sqrt hr_pos.le]
          _ ≤ (1-α)*r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
      have hms : M*σ * √r ≤ M * √r := by
        calc M*σ * √r = M * √r*σ := by ring
          _ ≤ M * √r*1 := mul_le_mul_of_nonneg_left hσ_le1 (by positivity)
          _ = M * √r := mul_one _
      have h1_le : M*σ * √r+1 ≤ (M+2) * √r := by
        linarith [hms, h4_le_sqr]
      rw [hMh_eq]
      linarith [h1_le, hm2]
    let a_lo : ℕ := ⌈α*r-M/h⌉₊
    let a_hi : ℕ := ⌊α*r+M/h⌋₊
    have ha_hi_lt_r : a_hi < r := by
      have h1 : (a_hi:ℝ) ≤ α*r+M/h := Nat.floor_le (by positivity)
      have h2 : (a_hi:ℝ) < r := by linarith
      exact_mod_cast h2
    have hM2_div : 2 ≤ M/h := (le_div_iff₀ hh_pos).mpr hMh
    have ha_lo_le_hi : a_lo ≤ a_hi := by
      have hlo : (a_lo:ℝ) < α*r-M/h+1 := Nat.ceil_lt_add_one (by linarith)
      have hhi : α*r+M/h < (a_hi:ℝ)+1 := Nat.lt_floor_add_one _
      have : (a_lo:ℝ) < (a_hi:ℝ) := by linarith
      exact_mod_cast this.le
    have hIcc_dist : ∀ i ∈ Icc a_lo a_hi, |(i:ℝ)-α*r| ≤ (M+1)*σ * √r := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      have h1r : (a_lo:ℝ) ≤ i := by exact_mod_cast h1
      have h2r : (i:ℝ) ≤ a_hi := by exact_mod_cast h2
      have h1' : α*r-M/h ≤ i := (Nat.le_ceil _).trans h1r
      have h2' : (i:ℝ) ≤ α*r+M/h := h2r.trans (Nat.floor_le (by positivity))
      have hσr_le : M*σ * √r ≤ (M+1)*σ * √r := by
        have hnn : 0 ≤ σ * √r := mul_nonneg hσ_pos.le hsqr_pos.le
        linarith
      rw [hMh_eq] at h1' h2'
      rw [abs_le]
      constructor <;> linarith
    have hScale_eq :
        √l*(√(2*π*r*(paramP a*paramQ a)))^(l-1) =
          √l*(√(2*π*r)*σ)^(l-1) := by
      have hs : √(2*π*r*(paramP a*paramQ a)) =
          √(2*π*r)*σ := by
        dsimp only [σ, α]
        rw [hq_eq, sqrt_mul (by positivity)]
      rw [hs]
    rw [hScale_eq]
    let W : ℝ := √(2*π*r)*σ
    have hsplit_den : normDen l a r =
        (∑ i ∈ Icc a_lo a_hi, binomP r α i^l) +
          (∑ i ∈ range a_lo, binomP r α i^l) +
          (∑ i ∈ Ioc a_hi r, binomP r α i^l) := by
      have h1 : range (r+1) =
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
        |(W*binomP r α i)/exp (-((i:ℝ)-α*r)^2/(2*r*(α*(1-α))))-1| ≤
          δs := by
      intro i hi
      have hst := hN₁ r hrN1 i (hIcc_dist i hi)
      have hWeq : W = √(2*π*r) * √(α*(1-α)) := rfl
      simpa only [hWeq, σ] using hst.2.2
    have hδs_l4 : (l:ℝ)*δs ≤ 1/4 := by
      have h1 : δs ≤ 1/(4*l) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hδs_eps : (l:ℝ)*δs ≤ ε₀/32 := by
      have h1 : δs ≤ ε₀/(32*l) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hbulk_close := normDen_bulk_close hl2 hp0 hp1 hσ_pos hM_pos hh_pos hMh hx₀_ge rfl rfl
      hr_pos hδs_pos hδs_l4 hδs_eps hε₀_pos hε₀_le1 rfl rfl h_err_h hM_bulk hterm_ratio
    obtain ⟨hL_tail, hU_tail⟩ := normDen_tails_small hl2 hp0 hp1 hσ_pos hh_pos hMh hM_ge3 hx₀_ge hMh_eq
      rfl h1_le_σr hr_pos hδs_pos hδs_l4 rfl rfl ha_lo_le_hi ha_hi_lt_r hM_tail hterm_ratio
    have hL_nn : 0 ≤ (∑ i ∈ range a_lo, binomP r α i^l)*(√l*W^(l-1)) :=
      mul_nonneg (sum_nonneg fun _ _ => pow_nonneg (binomP_nonneg hp0.le hp1.le _) l)
        (by positivity)
    have hU_nn : 0 ≤ (∑ i ∈ Ioc a_hi r, binomP r α i^l)*(√l*W^(l-1)) :=
      mul_nonneg (sum_nonneg fun _ _ => pow_nonneg (binomP_nonneg hp0.le hp1.le _) l)
        (by positivity)
    rw [dist_eq, hsplit_den, add_mul, add_mul]
    have htot :
        |(∑ i ∈ Icc a_lo a_hi, binomP r α i^l)*(√l*W^(l-1)) +
          (∑ i ∈ range a_lo, binomP r α i^l)*(√l*W^(l-1)) +
          (∑ i ∈ Ioc a_hi r, binomP r α i^l)*(√l*W^(l-1))-1| ≤
          3*ε₀/4 := by
      rw [abs_le]
      have hb_le := abs_le.mp hbulk_close
      constructor <;> linarith
    exact lt_of_le_of_lt htot (by linarith [hε₀_pos, hε₀_leε])

private lemma binomP_lower_tail {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m i : ℕ, (i:ℝ) ≤ (α-δ)*m → binomP m α i ≤ ρ^m := by
  let φ : ℝ → ℝ := fun t => (1-α+α*exp (-t))*exp ((α-δ)*t)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hderiv1 : HasDerivAt (fun t : ℝ => 1-α+α*exp (-t)) (-α) 0 := by
    have h1 := ((hasDerivAt_neg (0:ℝ)).exp.const_mul α).const_add (1-α)
    simpa using h1
  have hderiv2 : HasDerivAt (fun t : ℝ => exp ((α-δ)*t)) (α-δ) 0 := by
    have h1 := ((hasDerivAt_id (0:ℝ)).const_mul (α-δ)).exp
    simpa using h1
  have hderiv : HasDerivAt φ (-δ) 0 := by
    have hmul : HasDerivAt φ ((-α)*exp ((α-δ)*0) +
        (1-α+α*exp (-0))*(α-δ)) 0 := hderiv1.mul hderiv2
    rw [mul_zero, exp_zero, neg_zero, exp_zero] at hmul
    convert hmul using 1
    ring
  have htend : Tendsto (fun t : ℝ => ‖t-0‖⁻¹ * ‖φ t-φ 0-(t-0) • (-δ)‖) (𝓝 0) (𝓝 0) :=
    hasDerivAt_iff_tendsto.mp hderiv
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp htend (δ/2) (by positivity)
  let t : ℝ := min (r/2) 1
  have ht_pos : 0 < t := by positivity
  have ht_lt : dist t 0 < r := by
    rw [dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval := hr ht_lt
  rw [dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hval
  simp only [sub_zero, smul_eq_mul, norm_eq_abs, abs_of_pos ht_pos] at hval
  have hbound : |φ t-1+t*δ| < t*(δ/2) := by
    have h2 : t*(t⁻¹ * |φ t-1+t*δ|) < t*(δ/2) :=
      mul_lt_mul_of_pos_left (by
        simpa [hφ0, sub_neg_eq_add, mul_comm t (-δ), mul_neg, sub_eq_add_neg, add_assoc,
          mul_comm t δ] using hval) ht_pos
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h2
  have hφt_lt1 : φ t < 1 := by
    have := (abs_lt.mp hbound).2
    linarith [mul_pos ht_pos hδ]
  have hφt_pos : 0 < φ t := by
    dsimp only [φ]
    have : 0 < 1-α := sub_pos.mpr hα1
    positivity
  refine ⟨φ t, hφt_pos, hφt_lt1, fun m i hi => ?_⟩
  by_cases him : i ≤ m
  · have hmgf : ∑ j ∈ range (m+1), binomP m α j*exp (-t*j) =
        (1-α+α*exp (-t))^m := by
      have hadd := (add_pow (α*exp (-t)) (1-α) m).symm
      calc ∑ j ∈ range (m+1), binomP m α j*exp (-t*j)
          = ∑ j ∈ range (m+1),
              (α*exp (-t))^j*(1-α)^(m-j)*(m.choose j : ℝ) := by
            refine sum_congr rfl fun j _ => ?_
            unfold binomP
            rw [mul_pow, ← exp_nat_mul]
            ring_nf
        _ = (α*exp (-t)+(1-α))^m := hadd
        _ = (1-α+α*exp (-t))^m := by ring
    have hsingle : binomP m α i*exp (-t*i) ≤ (1-α+α*exp (-t))^m := by
      rw [← hmgf]
      exact single_le_sum (f := fun j => binomP m α j*exp (-t*(j:ℝ)))
        (fun j _ => mul_nonneg (binomP_nonneg hα0.le hα1.le j) (exp_pos _).le)
        (mem_range.mpr (Nat.lt_succ_of_le him))
    have hexp_ge : exp (-t*((α-δ)*m)) ≤ exp (-t*i) :=
      exp_le_exp.mpr (by nlinarith)
    have hbi_le : binomP m α i*exp (-t*((α-δ)*m)) ≤
        (1-α+α*exp (-t))^m :=
      (mul_le_mul_of_nonneg_left hexp_ge (binomP_nonneg hα0.le hα1.le i)).trans hsingle
    have hexp_pos : 0 < exp (-t*((α-δ)*m)) := exp_pos _
    calc binomP m α i
        ≤ (1-α+α*exp (-t))^m/exp (-t*((α-δ)*m)) :=
          (le_div_iff₀ hexp_pos).mpr hbi_le
      _ = (1-α+α*exp (-t))^m*exp ((α-δ)*t*m) := by
          rw [div_eq_mul_inv, ← exp_neg]; ring_nf
      _ = (φ t)^m := by
          dsimp only [φ]
          rw [mul_pow, ← exp_nat_mul]
          ring_nf
  · unfold binomP
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact pow_nonneg hφt_pos.le m

private lemma x_div_asymptotic_eq {m l r : ℕ} {a : ℝ} (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a)
    (hrm : r ≤ m) (hr_pos : 0 < r) :
    x m l a r/asymptotic m l a =
      (normNum m l a r*(√(2*π*m*(paramT a*(1-paramT a))))^l *
        (1-(paramQ a)^l)) *
        (1/(normDen l a r*(√l*(√(2*π*r*(paramP a*paramQ a)))^(l-1)))) *
        (√(r/(paramT a*m)))^(l-1) := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0:ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σm : ℝ := √(2*π*m*(θ*(1-θ)))
  let σr0 : ℝ := √(2*π*(θ*m)*(p*q))
  let S : ℝ := √(2*π*r*(p*q))
  have h1mθ : 0 < 1-θ := sub_pos.mpr ht1
  have hσr0_pos : 0 < σr0 := by positivity
  have hS_pos : 0 < S := by positivity
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hsig_eq : S/σr0 = √(r/(θ*m)) := by
    dsimp only [S, σr0]
    rw [← sqrt_div (by positivity)]
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hx_eq : x m l a r/asymptotic m l a =
      normNum m l a r*(1/normDen l a r)*(1/asymNorm m l a) := by
    rw [x_eq_normalized ha hl hrm, asymptotic_eq_normalized hm_pos hl ha]
    have hpow_ne : ((1+2*a)/(1+a))^(m*l) ≠ 0 := by positivity
    field_simp
  have h1asym : 1/asymNorm m l a = (1-q^l)*σm^l/(√l*σr0^(l-1)) := by
    have h1mql_pos : 0 < 1-q^l := sub_pos.mpr (pow_lt_one₀ hq0.le (paramQ_lt_one ha) hl.ne')
    have hσm_pos : 0 < σm := by positivity
    have hhl_ne : (√l*σr0^(l-1)) ≠ 0 := by positivity
    dsimp only [asymNorm]
    change 1/(((1/σm)^l*(1/(1-q^l)))/(1/(√l*σr0^(l-1)))) =
      (1-q^l)*σm^l/(√l*σr0^(l-1))
    rw [div_pow, one_pow, div_div_eq_mul_div, div_eq_div_iff (by positivity) hhl_ne]
    rw [one_mul, one_div_mul_cancel hhl_ne]
    calc (1:ℝ) = 1*1 := (mul_one 1).symm
      _ = ((1-q^l)*(1/(1-q^l)))*(σm^l*(1/σm^l)) := by
          rw [mul_one_div_cancel h1mql_pos.ne', mul_one_div_cancel (pow_ne_zero l hσm_pos.ne')]
      _ = (1-q^l)*σm^l*(1/σm^l*(1/(1-q^l))) := by ring
  rw [hx_eq, h1asym, ← hsig_eq, div_pow]
  calc normNum m l a r*(1/normDen l a r) *
        ((1-q^l)*σm^l/(√l*σr0^(l-1)))
      = (normNum m l a r*σm^l*(1-q^l))/(normDen l a r * √l*σr0^(l-1)) := by
          ring
    _ = ((normNum m l a r*σm^l*(1-q^l))*S^(l-1)) /
          ((normDen l a r * √l*σr0^(l-1))*S^(l-1)) := by
          rw [mul_div_mul_right _ _ (by positivity)]
    _ = (normNum m l a r*σm^l*(1-q^l)) *
          (1/(normDen l a r*(√l*S^(l-1))))*(S^(l-1)/σr0^(l-1)) := by
          ring

private lemma main_lower_bound {m l r₀ K N₁ N_den : ℕ} {a ε₀ u : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hr₀_pos : 0 < r₀) (hr₀_le_m : r₀ ≤ m)
    (hK_le_r₀ : K ≤ r₀) (hNden_le_r₀ : N_den ≤ r₀) (hmN1 : N₁ ≤ m)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hu_pos : 0 < u) (hu_half : u ≤ 1/4)
    (h1mu_pow : 1-ε₀/32 ≤ (1-u)^l) (h1mu2_pow : 1-ε₀/64 ≤ (1-2*u)^l)
    (hK_sum : (1-ε₀/32)/(1-(paramQ a)^l) ≤
      ∑ j ∈ range (K+1), (paramQ a)^(j*l))
    (hK_σm : (K+1 : ℝ) / √(paramT a*(1-paramT a)) ≤ √m)
    (hK_u : (K+1 : ℝ)^2/(2*u*(√(paramT a*(1-paramT a)))^2) ≤ m)
    (h1_θu : 1/(paramT a*u) ≤ m) (hr₀_def : r₀ = ⌊paramT a*m⌋₊)
    (hN₁ : ∀ n : ℕ, N₁ ≤ n → ∀ k : ℕ,
      |(k:ℝ)-paramT a*n| ≤ 1 * √(paramT a*(1-paramT a)) * √n →
      0 < k ∧ k < n ∧
        |√(2*π*n) * √(paramT a*(1-paramT a))*binomP n (paramT a) k /
          exp (-((k:ℝ)-paramT a*n)^2/(2*n*(paramT a*(1-paramT a))))-1| ≤ u)
    (hN_den : ∀ r : ℕ, N_den ≤ r →
      dist (normDen l a r*(√l*(√(2*π*r*(paramP a*paramQ a)))^(l-1))) 1 <
        ε₀/32) :
    1-ε₀/2 ≤ x m l a r₀/asymptotic m l a := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0:ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σθ : ℝ := √(θ*(1-θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q^l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have h1mql_pos : 0 < 1-q^l := sub_pos.mpr hql_lt1
  let σm : ℝ := √(2*π*m*(θ*(1-θ)))
  have hσm_pos : 0 < σm := by
    have : 0 < 1-θ := sub_pos.mpr ht1
    positivity
  rw [x_div_asymptotic_eq hm_pos hl ha hr₀_le_m hr₀_pos]
  have hA_lb : 1-ε₀/16 ≤ normNum m l a r₀*σm^l*(1-q^l) := by
    have hterm_lb : ∀ j ∈ range (K+1),
        (1-ε₀/32)*q^(j*l) ≤ (σm*binomP m θ (r₀-j))^l*q^(j*l) := by
      intro j hj
      have hjk : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjr : j ≤ r₀ := hjk.trans hK_le_r₀
      have hdist : |((r₀-j : ℕ) : ℝ)-θ*m| ≤ 1*σθ * √m := by
        rw [Nat.cast_sub hjr]
        have h1 : (r₀:ℝ) ≤ θ*m := by rw [hr₀_def]; exact Nat.floor_le (by positivity)
        have h2 : θ*m < (r₀:ℝ)+1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
        have h3 : (j:ℝ) ≤ K := by exact_mod_cast hjk
        have h4 : (K+1 : ℝ) ≤ σθ * √m := by
          have := (div_le_iff₀ hσθ_pos).mp hK_σm
          linarith
        rw [abs_le]
        constructor <;> linarith
      have hst := hN₁ m hmN1 (r₀-j) hdist
      have hst_lb : 1-u ≤ σm*binomP m θ (r₀-j) /
          exp (-(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) := by
        have := (abs_le.mp hst.2.2).1
        have hσmeq : σm = √(2*π*m) * √(paramT a*(1-paramT a)) := by
          dsimp only [σm, θ]
          rw [sqrt_mul (by positivity)]
        rw [hσmeq]
        linarith
      have hexp_pos : 0 < exp (-(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) :=
        exp_pos _
      have hst_mul : (1-u) *
          exp (-(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) ≤
          σm*binomP m θ (r₀-j) := (le_div_iff₀ hexp_pos).mp hst_lb
      have hexp_lb : 1-u ≤
          exp (-(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) := by
        have harg_le : (((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ))) ≤ u := by
          have h1 : (r₀:ℝ) ≤ θ*m := by rw [hr₀_def]; exact Nat.floor_le (by positivity)
          have h2 : θ*m < (r₀:ℝ)+1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
          have h3 : (j:ℝ) ≤ K := by exact_mod_cast hjk
          have habs : |((r₀-j : ℕ) : ℝ)-θ*m| ≤ K+1 := by
            rw [Nat.cast_sub hjr, abs_le]
            constructor <;> linarith
          have hsq : (((r₀-j : ℕ) : ℝ)-θ*m)^2 ≤ (K+1 : ℝ)^2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hσ2 : θ*(1-θ) = σθ^2 :=
            (sq_sqrt (mul_pos ht0 (sub_pos.mpr ht1)).le).symm
          have hku' : (K+1 : ℝ)^2 ≤ m*(2*u*σθ^2) := (div_le_iff₀ (by positivity)).mp hK_u
          rw [hσ2, div_le_iff₀ (by positivity)]
          linarith [hsq, hku']
        have hneg := add_one_le_exp
          (-((((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))))
        rw [show -(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ))) =
            -((((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) by ring]
        linarith
      have hprod_lb : 1-2*u ≤ σm*binomP m θ (r₀-j) := by
        have h1u : 0 ≤ 1-u := by linarith [hu_half]
        have hmul : (1-u)*(1-u) ≤
            (1-u)*exp (-(((r₀-j : ℕ) : ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) :=
          mul_le_mul_of_nonneg_left hexp_lb h1u
        have hsq1 : 1-2*u ≤ (1-u)*(1-u) := by
          have : (1-u)*(1-u) = 1-2*u+u^2 := by ring
          linarith [sq_nonneg u]
        exact hsq1.trans (hmul.trans hst_mul)
      have hpow_lb : 1-ε₀/32 ≤ (σm*binomP m θ (r₀-j))^l :=
        (by linarith [hε₀_pos] : 1-ε₀/32 ≤ 1-ε₀/64).trans
          (h1mu2_pow.trans (pow_le_pow_left₀ (by linarith [hu_half]) hprod_lb l))
      exact mul_le_mul_of_nonneg_right hpow_lb (pow_nonneg hq0.le _)
    have hsub_sum : ∑ j ∈ range (K+1), (binomP m θ (r₀-j)^l*q^(j*l)) ≤
        normNum m l a r₀ := by
      unfold normNum
      change ∑ j ∈ range (K+1), binomP m θ (r₀-j)^l*q^(j*l) ≤
        ∑ i ∈ range (r₀+1), binomP m θ i^l*q^((r₀-i)*l)
      have h_eq : ∑ j ∈ range (K+1), binomP m θ (r₀-j)^l*q^(j*l) =
          ∑ i ∈ image (fun j => r₀-j) (range (K+1)),
            binomP m θ i^l*q^((r₀-i)*l) := by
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
        have hj' : j < K+1 := mem_range.mp hj
        exact mem_range.mpr (by omega)
      · exact mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le i) l) (pow_nonneg hq0.le _)
    have hsum_scaled :
        (1-ε₀/32) * ∑ j ∈ range (K+1), q^(j*l) ≤ normNum m l a r₀*σm^l := by
      calc (1-ε₀/32) * ∑ j ∈ range (K+1), q^(j*l)
          = ∑ j ∈ range (K+1), (1-ε₀/32)*q^(j*l) := mul_sum _ _ _
        _ ≤ ∑ j ∈ range (K+1), (σm*binomP m θ (r₀-j))^l*q^(j*l) :=
            sum_le_sum hterm_lb
        _ = (∑ j ∈ range (K+1), binomP m θ (r₀-j)^l*q^(j*l))*σm^l := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_pow]; ring
        _ ≤ normNum m l a r₀*σm^l := mul_le_mul_of_nonneg_right hsub_sum (by positivity)
    calc 1-ε₀/16
        ≤ (1-ε₀/32)*(1-ε₀/32) := by
          have hsq : (1-ε₀/32)*(1-ε₀/32) = 1-ε₀/16+(ε₀/32)^2 := by ring
          linarith [sq_nonneg (ε₀/32)]
      _ = (1-ε₀/32)*(((1-ε₀/32)/(1-q^l))*(1-q^l)) := by
          field_simp [h1mql_pos.ne']
      _ ≤ ((1-ε₀/32) * ∑ j ∈ range (K+1), q^(j*l))*(1-q^l) := by
          have hK_sum' : (1-ε₀/32)/(1-q^l) ≤ ∑ j ∈ range (K+1), q^(j*l) := hK_sum
          have h1mε32 : 0 ≤ 1-ε₀/32 := by linarith [hε₀_le1]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_sum' h1mε32) h1mql_pos.le
      _ ≤ (normNum m l a r₀*σm^l)*(1-q^l) :=
          mul_le_mul_of_nonneg_right hsum_scaled h1mql_pos.le
      _ = normNum m l a r₀*σm^l*(1-q^l) := by ring
  have hB_lb : 1-ε₀/32 ≤
      1/(normDen l a r₀*(√l*(√(2*π*r₀*(p*q)))^(l-1))) := by
    have hnd := hN_den r₀ hNden_le_r₀
    rw [dist_eq] at hnd
    have hnd_ub : normDen l a r₀*(√l*(√(2*π*r₀*(p*q)))^(l-1)) ≤
        1+ε₀/32 := by linarith [(abs_lt.mp hnd).2]
    have h1 : 1-ε₀/32 ≤ 1/(1+ε₀/32) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : (1-ε₀/32)*(1+ε₀/32) = 1-(ε₀/32)^2 := by ring
      linarith [sq_nonneg (ε₀/32)]
    have hnd_pos : 0 < normDen l a r₀ *
        (√l*(√(2*π*r₀*(p*q)))^(l-1)) := by
      have : 0 < normDen l a r₀ := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r₀)
      positivity
    exact h1.trans (one_div_le_one_div_of_le hnd_pos hnd_ub)
  have hC_lb : 1-ε₀/32 ≤ (√(r₀/(θ*m)))^(l-1) := by
    have hr0_ub : (r₀:ℝ)/(θ*m) ≤ 1 := by
      rw [div_le_one (mul_pos ht0 hm_rpos), hr₀_def]
      exact Nat.floor_le (by positivity)
    have hr0_lb : 1-u ≤ (r₀:ℝ)/(θ*m) := by
      have h2 : θ*m < (r₀:ℝ)+1 := by rw [hr₀_def]; exact Nat.lt_floor_add_one _
      have h3 : 1/(θ*m) ≤ u := by
        have := (div_le_iff₀ (mul_pos ht0 hu_pos)).mp h1_θu
        rw [div_le_iff₀ (mul_pos ht0 hm_rpos)]
        linarith
      have h4 : (r₀:ℝ)/(θ*m) ≥ 1-1/(θ*m) := by
        have hθm_pos : 0 < θ*m := mul_pos ht0 hm_rpos
        have heq : (1:ℝ)-1/(θ*m) = (θ*m-1)/(θ*m) := by
          nth_rewrite 1 [← div_self hθm_pos.ne']
          rw [div_sub_div_same]
        rw [ge_iff_le, heq]
        exact div_le_div_of_nonneg_right (by linarith) hθm_pos.le
      linarith
    have hsq_ge : 1-u ≤ √((r₀:ℝ)/(θ*m)) := by
      have hnn : 0 ≤ (r₀:ℝ)/(θ*m) := by positivity
      calc 1-u ≤ (r₀:ℝ)/(θ*m) := hr0_lb
        _ = √(((r₀:ℝ)/(θ*m))^2) := (sqrt_sq hnn).symm
        _ ≤ √((r₀:ℝ)/(θ*m)) := by
            apply sqrt_le_sqrt
            rw [sq]
            exact (mul_le_mul_of_nonneg_left hr0_ub hnn).trans_eq (mul_one _)
    have h1u_le1 : 1-u ≤ 1 := by linarith [hu_pos]
    exact h1mu_pow.trans ((pow_le_pow_of_le_one (by linarith [hu_half]) h1u_le1 (Nat.sub_le l 1)).trans
      (pow_le_pow_left₀ (by linarith [hu_half]) hsq_ge (l-1)))
  have hA_nn : 0 ≤ normNum m l a r₀*σm^l*(1-q^l) := by
    unfold normNum
    have : 0 ≤ ∑ i ∈ range (r₀+1), binomP m (paramT a) i^l*(paramQ a)^((r₀-i)*l) :=
      sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le _) l)
        (pow_nonneg hq0.le _)
    positivity
  have h16_lb : 1-ε₀/16 ≤ 1-ε₀/32 := by linarith
  have hAB : (1-ε₀/16)^2 ≤ (normNum m l a r₀*σm^l*(1-q^l)) *
      (1/(normDen l a r₀*(√l*(√(2*π*r₀*(p*q)))^(l-1)))) :=
    by rw [sq]; exact mul_le_mul hA_lb (h16_lb.trans hB_lb) (by linarith [hε₀_le1]) hA_nn
  have hABC : (1-ε₀/16)^3 ≤ (normNum m l a r₀*σm^l*(1-q^l)) *
      (1/(normDen l a r₀*(√l*(√(2*π*r₀*(p*q)))^(l-1)))) *
      (√(r₀/(θ*m)))^(l-1) := by
    have hB_nn : 0 ≤ 1/(normDen l a r₀*(√l*(√(2*π*r₀*(p*q)))^(l-1))) := by
      have : 0 < normDen l a r₀ := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r₀)
      positivity
    rw [show (1-ε₀/16)^3 = (1-ε₀/16)^2*(1-ε₀/16) by ring]
    exact mul_le_mul hAB (h16_lb.trans hC_lb) (by linarith [hε₀_le1]) (mul_nonneg hA_nn hB_nn)
  have hcube : 1-ε₀/2 ≤ (1-ε₀/16)^3 := by
    have hid : (1-ε₀/16)^3-(1-ε₀/2) =
        (ε₀/16)*(5+3*(ε₀/16)-(ε₀/16)^2) := by ring
    have hsq : (ε₀/16)^2 ≤ 1 := by
      rw [sq]
      exact mul_le_one₀ (by linarith [hε₀_le1]) (by positivity) (by linarith [hε₀_le1])
    have hpos : 0 ≤ 5+3*(ε₀/16)-(ε₀/16)^2 := by linarith [hsq, hε₀_pos]
    have hmul := mul_nonneg (by positivity : 0 ≤ ε₀/16) hpos
    linarith
  exact hcube.trans hABC

private lemma main_upper_mid {m l r K N₁ N_den : ℕ} {a ε₀ u δ : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hrm : r ≤ m) (hmN1 : N₁ ≤ m)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hu_pos : 0 < u) (hδ_pos : 0 < δ)
    (hδ_lt_θ : δ ≤ paramT a/2) (hδ_θu : δ ≤ paramT a*u) (h1u_pow : (1+u)^l ≤ 1+ε₀/32)
    (hK_σm : (K+1 : ℝ) / √(paramT a*(1-paramT a)) ≤ √m)
    (hNden_m : (N_den:ℝ)/(paramT a-δ) ≤ m)
    (hmid : (paramT a-δ)*m ≤ r ∧ (r:ℝ) ≤ (paramT a+δ)*m)
    (hN₁ : ∀ n : ℕ, N₁ ≤ n → ∀ k : ℕ,
      |(k:ℝ)-paramT a*n| ≤ 1 * √(paramT a*(1-paramT a)) * √n →
      0 < k ∧ k < n ∧
        |√(2*π*n) * √(paramT a*(1-paramT a))*binomP n (paramT a) k /
          exp (-((k:ℝ)-paramT a*n)^2/(2*n*(paramT a*(1-paramT a))))-1| ≤ u)
    (hN_den : ∀ r : ℕ, N_den ≤ r →
      dist (normDen l a r*(√l*(√(2*π*r*(paramP a*paramQ a)))^(l-1))) 1 <
        ε₀/32) :
    x m l a r/asymptotic m l a ≤ 1+ε₀/2 := by
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0:ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σθ : ℝ := √(θ*(1-θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q^l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have hql_pos : 0 < q^l := pow_pos hq0 l
  have h1mql_pos : 0 < 1-q^l := sub_pos.mpr hql_lt1
  let σm : ℝ := √(2*π*m*(θ*(1-θ)))
  have hσm_pos : 0 < σm := by
    have : 0 < 1-θ := sub_pos.mpr ht1
    positivity
  have hr_pos : 0 < r := by
    have : 0 < (θ-δ)*m := mul_pos (by linarith [hδ_lt_θ]) hm_rpos
    have : (0:ℝ) < r := lt_of_lt_of_le this hmid.1
    exact_mod_cast this
  have hNden_le_r : N_den ≤ r := by
    have h1 : (N_den:ℝ) ≤ (θ-δ)*m := by
      linarith [(div_le_iff₀ (by linarith [hδ_lt_θ])).mp hNden_m]
    exact_mod_cast h1.trans hmid.1
  rw [x_div_asymptotic_eq hm_pos hl ha hrm hr_pos]
  have hA_ub : normNum m l a r*σm^l*(1-q^l) ≤ 1+ε₀/32 := by
    let k_m : ℕ := ⌊(m+1 : ℝ)*θ⌋₊
    have hk_mode : ∀ i : ℕ, binomP m θ i ≤ binomP m θ k_m := fun i => binomP_le_mode ht0 ht1 i
    have hkm_dist : |(k_m:ℝ)-θ*m| ≤ 1*σθ * √m := by
      have h1 : (k_m:ℝ) ≤ (m+1 : ℝ)*θ := Nat.floor_le (by positivity)
      have h2 : (m+1 : ℝ)*θ < (k_m:ℝ)+1 := Nat.lt_floor_add_one _
      have h4 : (K+1 : ℝ) ≤ σθ * √m := by
        linarith [(div_le_iff₀ hσθ_pos).mp hK_σm]
      have h1K : (1:ℝ) ≤ K+1 := by exact_mod_cast Nat.succ_pos K
      have hm1 : (m+1 : ℝ)*θ = θ*m+θ := by ring
      rw [abs_le]
      constructor <;> linarith [h1, h2, h4, h1K, ht0, ht1, hm1]
    have hst := hN₁ m hmN1 k_m hkm_dist
    have hst_ub : σm*binomP m θ k_m ≤ 1+u := by
      have h1 : σm*binomP m θ k_m /
          exp (-((k_m:ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) ≤ 1+u := by
        have := (abs_le.mp hst.2.2).2
        have hσmeq : σm = √(2*π*m) * √(paramT a*(1-paramT a)) := by
          dsimp only [σm, θ]
          rw [sqrt_mul (by positivity)]
        rw [hσmeq]
        linarith
      have hexp_pos : 0 < exp (-((k_m:ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) :=
        exp_pos _
      have hexp_le1 : exp (-((k_m:ℝ)-θ*m)^2/(2*m*(θ*(1-θ)))) ≤ 1 := by
        apply exp_le_one_iff.mpr
        have : 0 < 2*(m:ℝ)*(θ*(1-θ)) := mul_pos (by positivity) (mul_pos ht0 (sub_pos.mpr ht1))
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) this.le
      have hmul := (div_le_iff₀ hexp_pos).mp h1
      exact hmul.trans ((mul_le_mul_of_nonneg_left hexp_le1 (by positivity : 0 ≤ 1+u)).trans_eq
        (mul_one _))
    have hpow_ub : (σm*binomP m θ k_m)^l ≤ 1+ε₀/32 :=
      (pow_le_pow_left₀ (mul_nonneg hσm_pos.le (binomP_nonneg ht0.le ht1.le k_m)) hst_ub l).trans
        h1u_pow
    have hq_sum_ub : (∑ i ∈ range (r+1), q^((r-i)*l))*(1-q^l) ≤ 1 := by
      have hrev : ∑ i ∈ range (r+1), q^((r-i)*l) =
          ∑ j ∈ range (r+1), (q^l)^j := by
        have h1 := sum_range_reflect (fun j => q^(j*l)) (r+1)
        calc ∑ i ∈ range (r+1), q^((r-i)*l)
            = ∑ i ∈ range (r+1), q^((r+1-1-i)*l) := rfl
          _ = ∑ j ∈ range (r+1), q^(j*l) := h1
          _ = ∑ j ∈ range (r+1), (q^l)^j := by
              refine sum_congr rfl fun j _ => ?_
              rw [← pow_mul, mul_comm j l]
      rw [hrev]
      have hgeo := geom_sum_mul (q^l) (r+1)
      have hsub : (∑ j ∈ range (r+1), (q^l)^j)*(1-q^l) =
          1-(q^l)^(r+1) := by linarith
      rw [hsub]
      have : 0 ≤ (q^l)^(r+1) := pow_nonneg hql_pos.le _
      linarith
    have hnum_ub : normNum m l a r*σm^l ≤
        (σm*binomP m θ k_m)^l * ∑ i ∈ range (r+1), q^((r-i)*l) := by
      unfold normNum
      calc (∑ i ∈ range (r+1), binomP m (paramT a) i^l*(paramQ a)^((r-i)*l))*σm^l
          = ∑ i ∈ range (r+1), (σm*binomP m θ i)^l*q^((r-i)*l) := by
              rw [sum_mul]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_pow]; ring
        _ ≤ ∑ i ∈ range (r+1), (σm*binomP m θ k_m)^l*q^((r-i)*l) := by
              refine sum_le_sum fun i _ => ?_
              have h1 : σm*binomP m θ i ≤ σm*binomP m θ k_m :=
                mul_le_mul_of_nonneg_left (hk_mode i) hσm_pos.le
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (mul_nonneg hσm_pos.le (binomP_nonneg ht0.le ht1.le i)) h1 l)
                (pow_nonneg hq0.le _)
        _ = (σm*binomP m θ k_m)^l * ∑ i ∈ range (r+1), q^((r-i)*l) := by
              rw [← mul_sum]
    calc normNum m l a r*σm^l*(1-q^l)
        ≤ ((σm*binomP m θ k_m)^l * ∑ i ∈ range (r+1), q^((r-i)*l)) *
            (1-q^l) := mul_le_mul_of_nonneg_right hnum_ub h1mql_pos.le
      _ = (σm*binomP m θ k_m)^l *
            ((∑ i ∈ range (r+1), q^((r-i)*l))*(1-q^l)) := by ring
      _ ≤ (σm*binomP m θ k_m)^l*1 :=
            mul_le_mul_of_nonneg_left hq_sum_ub (pow_nonneg (mul_nonneg hσm_pos.le
              (binomP_nonneg ht0.le ht1.le k_m)) l)
      _ ≤ 1+ε₀/32 := by linarith
  have hB_ub : 1/(normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1))) ≤
      1+ε₀/16 := by
    have hnd := hN_den r hNden_le_r
    rw [dist_eq] at hnd
    have hnd_lb : 1-ε₀/32 ≤
        normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1)) := by
      linarith [(abs_lt.mp hnd).1]
    have hpos_lhs : 0 < 1-ε₀/32 := by linarith [hε₀_le1]
    have h1 : 1/(normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1))) ≤
        1/(1-ε₀/32) := one_div_le_one_div_of_le hpos_lhs hnd_lb
    have h2 : 1/(1-ε₀/32) ≤ 1+ε₀/16 := by
      rw [div_le_iff₀ hpos_lhs]
      have hmul : (1+ε₀/16)*(1-ε₀/32) = 1+ε₀/32-ε₀^2/512 := by ring
      have hsq : ε₀^2 ≤ ε₀ := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hε₀_le1 hε₀_pos.le).trans_eq (mul_one _)
      linarith
    exact h1.trans h2
  have hC_ub : (√(r/(θ*m)))^(l-1) ≤ 1+ε₀/32 := by
    have hr_ub : (r:ℝ)/(θ*m) ≤ 1+u := by
      have hδm : δ*m ≤ θ*u*m := mul_le_mul_of_nonneg_right hδ_θu hm_rpos.le
      have hru : (r:ℝ) ≤ (1+u)*(θ*m) := by linarith [hmid.2, hδm]
      exact (div_le_iff₀ (mul_pos ht0 hm_rpos)).mpr hru
    have hsq_le : √((r:ℝ)/(θ*m)) ≤ 1+u := by
      calc √((r:ℝ)/(θ*m)) ≤ √(1+u) := sqrt_le_sqrt hr_ub
        _ ≤ √((1+u)^2) := sqrt_le_sqrt (by
            have : (1+u)^2 = 1+2*u+u^2 := by ring
            linarith [sq_nonneg u, hu_pos])
        _ = 1+u := sqrt_sq (by linarith [hu_pos])
    calc (√(r/(θ*m)))^(l-1)
        ≤ (1+u)^(l-1) := pow_le_pow_left₀ (sqrt_nonneg _) hsq_le (l-1)
      _ ≤ (1+u)^l := pow_le_pow_right₀ (by linarith [hu_pos]) (Nat.sub_le l 1)
      _ ≤ 1+ε₀/32 := h1u_pow
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hB_nn : 0 ≤ 1/(normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1))) :=
    by positivity
  have h16_ub : 1+ε₀/32 ≤ 1+ε₀/16 := by linarith [hε₀_pos]
  have hAB : (normNum m l a r*σm^l*(1-q^l)) *
      (1/(normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1)))) ≤
      (1+ε₀/16)^2 := by
    rw [sq]
    exact mul_le_mul (hA_ub.trans h16_ub) hB_ub hB_nn (by positivity)
  have hABC : (normNum m l a r*σm^l*(1-q^l)) *
      (1/(normDen l a r*(√l*(√(2*π*r*(p*q)))^(l-1)))) *
      (√(r/(θ*m)))^(l-1) ≤ (1+ε₀/16)^3 := by
    rw [show (1+ε₀/16)^3 = (1+ε₀/16)^2*(1+ε₀/16) by ring]
    exact mul_le_mul hAB (hC_ub.trans h16_ub) (pow_nonneg (sqrt_nonneg _) _) (by positivity)
  have hcube : (1+ε₀/16)^3 ≤ 1+ε₀/2 := by
    have hid : (1+ε₀/2)-(1+ε₀/16)^3 =
        (ε₀/16)*(5-3*(ε₀/16)-(ε₀/16)^2) := by ring
    have hsq : (ε₀/16)^2 ≤ ε₀/16 := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (by linarith [hε₀_le1] : ε₀/16 ≤ 1)
        (by positivity)).trans_eq (mul_one _)
    have hpos : 0 ≤ 5-3*(ε₀/16)-(ε₀/16)^2 := by linarith [hε₀_le1]
    have hmul := mul_nonneg (by positivity : 0 ≤ ε₀/16) hpos
    linarith
  exact hABC.trans hcube

private lemma main_upper_tail {m l r : ℕ} {a ε₀ δ ρ : ℝ}
    (hm_pos : 0 < m) (hl : 0 < l) (ha : 0 < a) (hrm : r ≤ m)
    (hρ_pos : 0 < ρ) (hmid_not : ¬ ((paramT a-δ)*m ≤ r ∧ (r:ℝ) ≤ (paramT a+δ)*m))
    (hρ₁ : ∀ m' i : ℕ, (i:ℝ) ≤ (paramT a-δ)*m' → binomP m' (paramT a) i ≤ ρ^m')
    (hρ₂ : ∀ m' i : ℕ, (paramT a+δ/2)*m' ≤ i → binomP m' (paramT a) i ≤ ρ^m')
    (hρ₃ : exp ((δ/2)*log (paramQ a)) ≤ ρ)
    (hpoly_small :
      ((1-(paramQ a)^l)*(√(2*π*(paramT a*(1-paramT a)))+1)^l /
          (√l*(√(2*π*paramT a*(paramP a*paramQ a)))^(l-1))) *
        (((m+1 : ℝ)^(2*l+1))*ρ^m) ≤ ε₀/2) :
    x m l a r/asymptotic m l a ≤ 1+ε₀/2 := by
  have hp0 := paramP_pos ha
  have hq0 := paramQ_pos ha
  have hq1 := paramQ_lt_one ha
  have ht0 := paramT_pos ha
  have ht1 := paramT_lt_one ha
  have hm_rpos : (0:ℝ) < m := by positivity
  let p : ℝ := paramP a
  let q : ℝ := paramQ a
  let θ : ℝ := paramT a
  let σm : ℝ := √(2*π*m*(θ*(1-θ)))
  let σr0 : ℝ := √(2*π*(θ*m)*(p*q))
  have hσm_pos : 0 < σm := by
    have : 0 < 1-θ := sub_pos.mpr ht1
    positivity
  have hql_lt1 : q^l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have h1mql_pos : 0 < 1-q^l := sub_pos.mpr hql_lt1
  let c_asym : ℝ := √l*(√(2*π*θ*(p*q)))^(l-1)
  have hc_asym_pos : 0 < c_asym := by positivity
  let C_asym : ℝ := (1-q^l)*(√(2*π*(θ*(1-θ)))+1)^l/c_asym
  have htail_norm : normNum m l a r ≤ (m+1 : ℝ)*ρ^m := by
    have hterm_tail : ∀ i ∈ range (r+1),
        binomP m θ i^l*q^((r-i)*l) ≤ ρ^m := by
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rcases not_and_or.mp hmid_not with hlo | hhi
      · have hlt : (r:ℝ) < (θ-δ)*m := lt_of_not_ge hlo
        have hi_le : (i:ℝ) ≤ (θ-δ)*m := by
          have : (i:ℝ) ≤ r := by exact_mod_cast hir
          linarith
        have hbi : binomP m θ i ≤ ρ^m := hρ₁ m i hi_le
        have hbi_pow : binomP m θ i^l ≤ binomP m θ i := by
          have hle1 : binomP m θ i ≤ 1 := binomP_le_one ht0.le ht1.le i
          have hnn : 0 ≤ binomP m θ i := binomP_nonneg ht0.le ht1.le i
          calc binomP m θ i^l ≤ binomP m θ i^1 := pow_le_pow_of_le_one hnn hle1 hl
            _ = binomP m θ i := pow_one _
        have hq_le1 : q^((r-i)*l) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        calc binomP m θ i^l*q^((r-i)*l)
            ≤ binomP m θ i^l*1 := mul_le_mul_of_nonneg_left hq_le1 (pow_nonneg
              (binomP_nonneg ht0.le ht1.le i) l)
          _ = binomP m θ i^l := mul_one _
          _ ≤ binomP m θ i := hbi_pow
          _ ≤ ρ^m := hbi
      · have hgt : (θ+δ)*m < r := lt_of_not_ge hhi
        by_cases hsplit : (i:ℝ) ≤ (θ+δ/2)*m
        · have hdiff : (δ/2)*m ≤ ((r-i : ℕ) : ℝ) := by
            rw [Nat.cast_sub hir]
            linarith
          have hq_exp : q^((r-i)*l) ≤ ρ^m := by
            have hq_le1 : q^((r-i)*l) ≤ q^(r-i) :=
              pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_right (r-i) hl)
            have hq_exp_eq : q^(r-i) = exp (((r-i : ℕ) : ℝ)*log q) := by
              rw [← rpow_natCast q (r-i), rpow_def_of_pos hq0]
              dsimp only [q]
              ring_nf
            have hρ₃_eq : (exp ((δ/2)*log q))^m =
                exp (((δ/2)*m)*log q) := by
              rw [← exp_nat_mul]
              ring_nf
            have hlog_neg : log q < 0 := log_neg hq0 hq1
            have hexp_le : exp (((r-i : ℕ) : ℝ)*log q) ≤
                (exp ((δ/2)*log q))^m := by
              rw [hρ₃_eq]
              exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdiff hlog_neg.le)
            calc q^((r-i)*l) ≤ q^(r-i) := hq_le1
              _ = exp (((r-i : ℕ) : ℝ)*log q) := hq_exp_eq
              _ ≤ (exp ((δ/2)*log q))^m := hexp_le
              _ ≤ ρ^m := pow_le_pow_left₀ (exp_pos _).le hρ₃ m
          have hbi_le1 : binomP m θ i^l ≤ 1 :=
            pow_le_one₀ (binomP_nonneg ht0.le ht1.le i) (binomP_le_one ht0.le ht1.le i)
          calc binomP m θ i^l*q^((r-i)*l)
              ≤ 1*q^((r-i)*l) :=
                mul_le_mul_of_nonneg_right hbi_le1 (pow_nonneg hq0.le _)
            _ = q^((r-i)*l) := one_mul _
            _ ≤ ρ^m := hq_exp
        · have hi_ge : (θ+δ/2)*m ≤ i := le_of_lt (lt_of_not_ge hsplit)
          have hbi : binomP m θ i ≤ ρ^m := hρ₂ m i hi_ge
          have hbi_pow : binomP m θ i^l ≤ binomP m θ i := by
            have hle1 : binomP m θ i ≤ 1 := binomP_le_one ht0.le ht1.le i
            have hnn : 0 ≤ binomP m θ i := binomP_nonneg ht0.le ht1.le i
            calc binomP m θ i^l ≤ binomP m θ i^1 := pow_le_pow_of_le_one hnn hle1 hl
              _ = binomP m θ i := pow_one _
          have hq_le1 : q^((r-i)*l) ≤ 1 := pow_le_one₀ hq0.le hq1.le
          calc binomP m θ i^l*q^((r-i)*l)
              ≤ binomP m θ i^l*1 := mul_le_mul_of_nonneg_left hq_le1 (pow_nonneg
                (binomP_nonneg ht0.le ht1.le i) l)
            _ = binomP m θ i^l := mul_one _
            _ ≤ binomP m θ i := hbi_pow
            _ ≤ ρ^m := hbi
    unfold normNum
    calc ∑ i ∈ range (r+1), binomP m (paramT a) i^l*(paramQ a)^((r-i)*l)
        ≤ ∑ _i ∈ range (r+1), ρ^m := sum_le_sum hterm_tail
      _ = (r+1 : ℝ)*ρ^m := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (m+1 : ℝ)*ρ^m := by
          have : (r+1 : ℝ) ≤ m+1 := by exact_mod_cast Nat.add_le_add_right hrm 1
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hρ_pos.le m)
  have hden_ub : 1/normDen l a r ≤ (m+1 : ℝ)^l := by
    have hpos : 0 < ((r+1 : ℝ)^l)⁻¹ := by positivity
    have h1 : 1/normDen l a r ≤ (r+1 : ℝ)^l := by
      have := one_div_le_one_div_of_le hpos (normDen_ge_inv_pow hl ha r)
      simpa [one_div] using this
    have h2 : (r+1 : ℝ)^l ≤ (m+1 : ℝ)^l :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hrm 1) l
    exact h1.trans h2
  have hasym_inv_ub : 1/asymNorm m l a ≤ C_asym*(m+1 : ℝ)^l := by
    have hσm_ub : σm ≤ (√(2*π*(θ*(1-θ)))+1)*(m+1 : ℝ) := by
      have hsq : √(m:ℝ) ≤ m+1 := by
        calc √(m:ℝ) ≤ √((m+1 : ℝ)^2) :=
              sqrt_le_sqrt (by
                have : (m+1 : ℝ)^2 = (m:ℝ)^2+2*m+1 := by ring
                linarith [sq_nonneg (m:ℝ), hm_rpos])
          _ = m+1 := sqrt_sq (by positivity)
      have hσmeq : σm = √(2*π*(θ*(1-θ))) * √m := by
        dsimp only [σm]
        rw [show 2*π*m*(θ*(1-θ)) = (2*π*(θ*(1-θ)))*m by ring,
          sqrt_mul (by
            have : 0 < 1-θ := sub_pos.mpr ht1
            positivity)]
      rw [hσmeq]
      calc √(2*π*(θ*(1-θ))) * √m
          ≤ √(2*π*(θ*(1-θ)))*(m+1 : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _)
        _ ≤ (√(2*π*(θ*(1-θ)))+1)*(m+1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc_lb : c_asym ≤ √l*σr0^(l-1) := by
      dsimp only [c_asym, σr0]
      have h1 : 2*π*θ*(p*q) ≤ 2*π*(θ*m)*(p*q) := by
        have h1m : (1:ℝ) ≤ m := by exact_mod_cast hm_pos
        calc 2*π*θ*(p*q)
            = 2*π*θ*(p*q)*1 := (mul_one _).symm
          _ ≤ 2*π*θ*(p*q)*m := mul_le_mul_of_nonneg_left h1m (by positivity)
          _ = 2*π*(θ*m)*(p*q) := by ring
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h1) (l-1))
        (sqrt_nonneg _)
    have h1asym : 1/asymNorm m l a = (1-q^l)*σm^l/(√l*σr0^(l-1)) := by
      have hhl_ne : (√l*σr0^(l-1)) ≠ 0 := by positivity
      dsimp only [asymNorm]
      change 1/(((1/σm)^l*(1/(1-q^l)))/(1/(√l*σr0^(l-1)))) =
        (1-q^l)*σm^l/(√l*σr0^(l-1))
      rw [div_pow, one_pow, div_div_eq_mul_div, div_eq_div_iff (by positivity) hhl_ne]
      rw [one_mul, one_div_mul_cancel hhl_ne]
      calc (1:ℝ) = 1*1 := (mul_one 1).symm
        _ = ((1-q^l)*(1/(1-q^l)))*(σm^l*(1/σm^l)) := by
            rw [mul_one_div_cancel h1mql_pos.ne', mul_one_div_cancel (pow_ne_zero l hσm_pos.ne')]
        _ = (1-q^l)*σm^l*(1/σm^l*(1/(1-q^l))) := by ring
    rw [h1asym]
    have hnum : (1-q^l)*σm^l ≤
        (1-q^l)*((√(2*π*(θ*(1-θ)))+1)^l*(m+1 : ℝ)^l) := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσm_pos.le hσm_ub l) h1mql_pos.le
    calc (1-q^l)*σm^l/(√l*σr0^(l-1))
        ≤ ((1-q^l)*((√(2*π*(θ*(1-θ)))+1)^l *
            (m+1 : ℝ)^l))/c_asym := div_le_div₀ (by positivity) hnum hc_asym_pos hc_lb
      _ = C_asym*(m+1 : ℝ)^l := by
          dsimp only [C_asym]; ring
  have hdiv_eq : x m l a r/asymptotic m l a =
      normNum m l a r*(1/normDen l a r)*(1/asymNorm m l a) := by
    rw [x_eq_normalized ha hl hrm, asymptotic_eq_normalized hm_pos hl ha]
    have hpow_ne : ((1+2*a)/(1+a))^(m*l) ≠ 0 := by positivity
    field_simp
  have hnorm_nn : 0 ≤ normNum m l a r := by
    unfold normNum
    exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (binomP_nonneg ht0.le ht1.le _) l)
      (pow_nonneg hq0.le _)
  have hden_pos : 0 < normDen l a r := lt_of_lt_of_le (by positivity) (normDen_ge_inv_pow hl ha r)
  have hden_nn : 0 ≤ 1/normDen l a r := by positivity
  have hasym_inv_nn : 0 ≤ 1/asymNorm m l a :=
    div_nonneg zero_le_one (asymNorm_pos hm_pos hl ha).le
  have hprod_bound : x m l a r/asymptotic m l a ≤
      C_asym*(((m+1 : ℝ)^(2*l+1))*ρ^m) := by
    rw [hdiv_eq]
    calc normNum m l a r*(1/normDen l a r)*(1/asymNorm m l a)
        ≤ ((m+1 : ℝ)*ρ^m)*((m+1 : ℝ)^l)*(C_asym*(m+1 : ℝ)^l) := by
          refine mul_le_mul (mul_le_mul htail_norm hden_ub hden_nn (by positivity))
            hasym_inv_ub hasym_inv_nn (by positivity)
      _ = C_asym*(((m+1 : ℝ)^(2*l+1))*ρ^m) := by
          rw [show 2*l+1 = 1+l+l by omega, pow_add, pow_add, pow_one]
          ring
  linarith [hprod_bound, hpoly_small]

theorem max_asymptotic :
    ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a →
      Tendsto (fun m : ℕ => maxValue m l a/asymptotic m l a) atTop (𝓝 1) := by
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
  let σθ : ℝ := √(θ*(1-θ))
  have hσθ_pos : 0 < σθ := sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hql_lt1 : q^l < 1 := pow_lt_one₀ hq0.le hq1 hl.ne'
  have hql_pos : 0 < q^l := pow_pos hq0 l
  have h1mql_pos : 0 < 1-q^l := sub_pos.mpr hql_lt1
  let u : ℝ := min (ε₀/(128*l)) (1/(16*l))
  have hu_pos : 0 < u := by positivity
  have hlu16 : (l:ℝ)*u ≤ 1/16 := by
    have : u ≤ 1/(16*l) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hlu128 : (l:ℝ)*u ≤ ε₀/128 := by
    have : u ≤ ε₀/(128*l) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hu_half : u ≤ 1/4 := by
    have h1 : u ≤ 1/(16*(l:ℝ)) := min_le_right _ _
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have h2 : 1/(16*(l:ℝ)) ≤ 1/16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1u_pow : (1+u)^l ≤ 1+ε₀/32 := by
    have hexp1 : 1+u ≤ exp u := by linarith [add_one_le_exp u]
    have hexp2 : (1+u)^l ≤ exp ((l:ℝ)*u) := by
      calc (1+u)^l ≤ (exp u)^l := pow_le_pow_left₀ (by positivity) hexp1 l
        _ = exp ((l:ℝ)*u) := by rw [← exp_nat_mul]
    have h1 := abs_exp_sub_one_le (by
      rw [abs_of_nonneg (show 0 ≤ (l:ℝ)*u by positivity)]; linarith [hlu16])
    rw [abs_of_nonneg (show 0 ≤ (l:ℝ)*u by positivity)] at h1
    linarith [(abs_le.mp h1).2, hlu128]
  have h1mu2_pow : 1-ε₀/64 ≤ (1-2*u)^l := by
    have h1u : 0 ≤ 1-2*u := by linarith [hu_half]
    have hber : ∀ m : ℕ, 1-(m:ℝ)*(2*u) ≤ (1-2*u)^m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        push_cast
        have hmul := mul_le_mul_of_nonneg_left ih h1u
        have : (1-2*u)*(1-(k:ℝ)*(2*u)) =
            1-((k:ℝ)+1)*(2*u)+(k:ℝ)*(2*u)^2 := by ring
        have hsq : 0 ≤ (k:ℝ)*(2*u)^2 := by positivity
        linarith
    linarith [hber l, hlu128]
  have h1mu_pow : 1-ε₀/32 ≤ (1-u)^l :=
    le_trans (by linarith [hε₀_pos])
      (h1mu2_pow.trans (pow_le_pow_left₀ (by linarith [hu_half]) (by linarith [hu_pos]) l))
  let δ : ℝ := min (θ/2) (min ((1-θ)/2) (θ*u))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_θ : δ ≤ θ/2 := min_le_left _ _
  have hδ_θu : δ ≤ θ*u := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hql_pos.le hql_lt1).eventually
      (ge_mem_nhds (by positivity : 0 < ε₀/32)))
  have hK_sum : (1-ε₀/32)/(1-q^l) ≤
      ∑ j ∈ range (K+1), q^(j*l) := by
    have hgeo : ∑ j ∈ range (K+1), (q^l)^j =
        (1-(q^l)^(K+1))/(1-q^l) := by
      have := geom_sum_mul (q^l) (K+1)
      have hsub : (∑ j ∈ range (K+1), (q^l)^j)*(1-q^l) =
          1-(q^l)^(K+1) := by linarith
      exact eq_div_of_mul_eq h1mql_pos.ne' hsub
    have hpow_le : (q^l)^(K+1) ≤ ε₀/32 := hK (K+1) (Nat.le_succ K)
    calc (1-ε₀/32)/(1-q^l)
        ≤ (1-(q^l)^(K+1))/(1-q^l) := by gcongr
      _ = ∑ j ∈ range (K+1), (q^l)^j := hgeo.symm
      _ = ∑ j ∈ range (K+1), q^(j*l) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm j l]
  obtain ⟨N₁, hN₁⟩ := binom_stirling_unif ht0 ht1 (M := 1) (ε := u) zero_lt_one hu_pos
  obtain ⟨N_den, hN_den⟩ := Metric.tendsto_atTop.mp (tendsto_normDen hl ha) (ε₀/32)
    (by positivity)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_lt1, hρ₁⟩ := binomP_lower_tail ht0 ht1 hδ_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_lt1, hρ₂'⟩ :=
    binomP_lower_tail (sub_pos.2 ht1) (by linarith) (by positivity : 0 < δ/2)
  have hρ₂ : ∀ m' i : ℕ, (θ+δ/2)*m' ≤ i → binomP m' θ i ≤ ρ₂^m' := fun m' i hi => by
    rcases le_or_gt i m' with h | h
    · convert hρ₂' m' (m'-i) (by push_cast [Nat.cast_sub h]; linarith) using 1
      unfold binomP; rw [Nat.choose_symm h, Nat.sub_sub_self h, sub_sub_cancel]; ring
    · unfold binomP; rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
  let ρ₃ : ℝ := exp ((δ/2)*log q)
  have hρ₃_pos : 0 < ρ₃ := exp_pos _
  have hρ₃_lt1 : ρ₃ < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (by positivity) (log_neg hq0 hq1))
  let ρ : ℝ := max ρ₁ (max ρ₂ ρ₃)
  have hρ_pos : 0 < ρ := lt_max_of_lt_left hρ₁_pos
  have hρ_lt1 : ρ < 1 := max_lt hρ₁_lt1 (max_lt hρ₂_lt1 hρ₃_lt1)
  let c_asym : ℝ := √l*(√(2*π*θ*(p*q)))^(l-1)
  let C_asym : ℝ := (1-q^l)*(√(2*π*(θ*(1-θ)))+1)^l/c_asym
  have hpoly_tend : Tendsto (fun m : ℕ => C_asym*(((m+1 : ℝ)^(2*l+1))*ρ^m))
      atTop (𝓝 0) := by
    simpa [pow_succ, ← mul_assoc, hρ_pos.ne'] using (((tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2*l+1)
        (abs_lt.2 ⟨by linarith, hρ_lt1⟩))).div_const ρ).const_mul C_asym
  obtain ⟨N_poly, hN_poly⟩ := eventually_atTop.mp
    (hpoly_tend.eventually (ge_mem_nhds (by positivity : 0 < ε₀/2)))
  let M_req : ℝ := max (max ((K+1 : ℝ)/θ+2) ((K+1 : ℝ)/σθ+2))
    (max (max ((K+1 : ℝ)^2/(2*u*σθ^2)+2) (1/(θ*u)+2))
      (max (N_den/(θ-δ)+2) (2/δ+2)))
  let B_m : ℝ := max M_req (√M_req+2)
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
  have hm_rpos : (0:ℝ) < m := by positivity
  have hasym_pos : 0 < asymptotic m l a := by
    rw [asymptotic_eq_normalized hm_pos hl ha]
    have : 0 < (1+2*a)/(1+a) := by positivity
    exact mul_pos (pow_pos this _) (asymNorm_pos hm_pos hl ha)
  have hBm : B_m ≤ √m := hN_sq m hmSq
  have hMreq_sq : M_req ≤ √m := (le_max_left _ _).trans hBm
  have h1_le_sqm : 1 ≤ √m := by
    calc (1:ℝ) ≤ √4 := by norm_num
      _ ≤ √m := sqrt_le_sqrt (by exact_mod_cast hm4)
  have hMreq_m : M_req ≤ m := by
    calc M_req ≤ √m := hMreq_sq
      _ = √m*1 := (mul_one _).symm
      _ ≤ √m * √m := mul_le_mul_of_nonneg_left h1_le_sqm (by positivity)
      _ = m := mul_self_sqrt hm_rpos.le
  have hK_θm : (K+1 : ℝ)/θ ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_left _ _).trans hMreq_m)
    linarith
  have hK_σm : (K+1 : ℝ)/σθ ≤ √m := by
    have h1 := (le_max_right _ _).trans ((le_max_left _ _).trans hMreq_sq)
    linarith
  have hK_u : (K+1 : ℝ)^2/(2*u*σθ^2) ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have h1_θu : 1/(θ*u) ≤ m := by
    have h1 := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have hNden_m : N_den/(θ-δ) ≤ m := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have hδ_m : 2/δ ≤ m := by
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMreq_m))
    linarith
  have h2_le_δm : 2 ≤ δ*m := by linarith [(div_le_iff₀ hδ_pos).mp hδ_m]
  let r₀ : ℕ := ⌊θ*m⌋₊
  have hr₀_le_m : r₀ ≤ m := by
    have h1 : (r₀:ℝ) ≤ θ*m := Nat.floor_le (by positivity)
    have h2 : θ*m < m := mul_lt_of_lt_one_left hm_rpos ht1
    exact_mod_cast h1.trans h2.le
  have hK_le_r₀ : K ≤ r₀ := by
    have h1 : (K+1 : ℝ) ≤ θ*m := by linarith [(div_le_iff₀ ht0).mp hK_θm]
    have h2 : θ*m < (r₀:ℝ)+1 := Nat.lt_floor_add_one _
    have h3 : (K:ℝ) < (r₀:ℝ) := by linarith
    exact_mod_cast h3.le
  have hr₀_ge_band : (θ-δ)*m ≤ r₀ := by
    have h2 : θ*m < (r₀:ℝ)+1 := Nat.lt_floor_add_one _
    have hsub : (θ-δ)*m ≤ θ*m-2 := by
      have : (θ-δ)*m = θ*m-δ*m := by ring
      linarith [h2_le_δm]
    linarith [hsub, h2]
  have hr₀_pos : 0 < r₀ := by
    have : 0 < (θ-δ)*m := mul_pos (by linarith [hδ_lt_θ]) hm_rpos
    have : (0:ℝ) < r₀ := lt_of_lt_of_le this hr₀_ge_band
    exact_mod_cast this
  have hNden_le_r₀ : N_den ≤ r₀ := by
    have h1 : (N_den:ℝ) ≤ (θ-δ)*m := by
      linarith [(div_le_iff₀ (by linarith [hδ_lt_θ])).mp hNden_m]
    exact_mod_cast h1.trans hr₀_ge_band
  have h_lower : 1-ε₀/2 ≤ maxValue m l a/asymptotic m l a := by
    have hxr_le_max : x m l a r₀/asymptotic m l a ≤ maxValue m l a/asymptotic m l a := by
      apply div_le_div_of_nonneg_right _ hasym_pos.le
      exact le_sup' (x m l a) (mem_range.mpr (Nat.lt_succ_of_le hr₀_le_m))
    exact (main_lower_bound hm_pos hl ha hr₀_pos hr₀_le_m hK_le_r₀ hNden_le_r₀ hmN1
      hε₀_pos hε₀_le1 hu_pos hu_half h1mu_pow h1mu2_pow hK_sum hK_σm hK_u h1_θu rfl
      hN₁ hN_den).trans hxr_le_max
  have h_upper_all : ∀ r ∈ range (m+1),
      x m l a r/asymptotic m l a ≤ 1+ε₀/2 := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    by_cases hmid : (θ-δ)*m ≤ r ∧ (r:ℝ) ≤ (θ+δ)*m
    · exact main_upper_mid hm_pos hl ha hrm hmN1 hε₀_pos hε₀_le1 hu_pos hδ_pos hδ_lt_θ hδ_θu
        h1u_pow hK_σm hNden_m hmid hN₁ hN_den
    · exact main_upper_tail hm_pos hl ha hrm hρ_pos hmid
        (fun m' i hi => (hρ₁ m' i hi).trans (pow_le_pow_left₀ hρ₁_pos.le (le_max_left _ _) m'))
        (fun m' i hi => (hρ₂ m' i hi).trans
          (pow_le_pow_left₀ hρ₂_pos.le ((le_max_left _ _).trans (le_max_right _ _)) m'))
        ((le_max_right _ _).trans (le_max_right _ _)) (hN_poly m hmPoly)
  have h_upper : maxValue m l a/asymptotic m l a ≤ 1+ε₀/2 := by
    rw [div_le_iff₀ hasym_pos]
    unfold maxValue
    refine sup'_le _ _ fun r hr => ?_
    exact (div_le_iff₀ hasym_pos).mp (h_upper_all r hr)
  rw [dist_eq, abs_lt]
  constructor <;> linarith [hε₀_pos, hε₀_leε]

end OMA.Arxiv2604H4


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset
noncomputable section

private def B (m : ℕ) (a : ℝ) (i : ℕ) : ℝ := m.choose i * a^i
private def R (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ := ∑ i ∈ range (r+1), B m a i ^ l

lemma bp {m i : ℕ} {a : ℝ} (ha : 0 < a) (hi : i ≤ m) : 0 < B m a i :=
  mul_pos (by exact_mod_cast Nat.choose_pos hi) (by positivity)

lemma rp (m l r : ℕ) {a : ℝ} (ha : 0 < a) : 0 < R m l a r := by
  refine sum_pos' (fun i _ => by unfold B; positivity) ⟨0,by simp,?_⟩
  simp [B]

lemma rs (m l r : ℕ) (a : ℝ) : R m l a (r+1) = R m l a r + B m a (r+1)^l :=
  sum_range_succ _ _

lemma step {m i : ℕ} (hi : i ≤ m) (a : ℝ) :
    B m a (i+1) * (i+1 : ℝ) = B m a i * (a * (m-i : ℝ)) := by
  have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_succ_right_eq m i)
  push_cast [Nat.cast_sub hi] at e
  unfold B
  rw [pow_succ]
  linear_combination (a^i*a)*e

lemma compare_dn {m l r : ℕ} {a v : ℝ} (ha : 0 < a)
    (hN : R m l a (r+1) < v * R m l a r)
    (hD : v * R r l a r ≤ R (r+1) l a (r+1)) :
    x m l a (r+1) < x m l a r := by
  change R m l a (r+1) / R (r+1) l a (r+1) < R m l a r / R r l a r
  rw [div_lt_div_iff₀ (rp _ _ _ ha) (rp _ _ _ ha)]
  exact (mul_lt_mul_of_pos_right hN (rp _ _ _ ha)).trans_le (by
    rw [mul_right_comm,mul_comm _ (R m l a r)]
    exact mul_le_mul_of_nonneg_left hD (rp _ _ _ ha).le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.lean
lemma pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    (f + A * h) ^ l ≤ (1 + A) ^ l / (1 + A) * f ^ l + A * (1 + A) ^ l / (1 + A) * h ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hc := (convexOn_pow l).2 (show (1 + A) * f ∈ Set.Ici (0:ℝ) from by
      simp only [Set.mem_Ici]; positivity)
    (show (1 + A) * h ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; positivity)
    (show (0:ℝ) ≤ 1 / (1 + A) by positivity) (show (0:ℝ) ≤ A / (1 + A) by positivity)
    (show 1 / (1 + A) + A / (1 + A) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have e1 : 1 / (1 + A) * ((1 + A) * f) + A / (1 + A) * ((1 + A) * h) = f + A * h := by
    field_simp
  rw [e1, mul_pow, mul_pow] at hc
  calc (f + A * h) ^ l ≤ _ := hc
    _ = _ := by field_simp

lemma D_shift (A : ℝ) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l + 1 =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
  simp only [Nat.cast_zero, zero_mul, zero_pow hl.ne', add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, one_pow] at this
  linarith

lemma D_step (A : ℝ) (hA : 0 < A) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l ≤
      (1 + A) ^ l * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  have key : ∀ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤
      (1 + A) ^ l / (1 + A) * ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l +
        A * (1 + A) ^ l / (1 + A) * ((r.choose i : ℝ) * A ^ i) ^ l := by
    intro i _
    have e : ((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1) =
        (r.choose (i + 1) : ℝ) * A ^ (i + 1) + A * ((r.choose i : ℝ) * A ^ i) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    rw [e]
    exact pt_bound A _ _ l hA (by positivity) (by positivity)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hsh := D_shift A l r hl
  have hc1 : 1 ≤ (1 + A) ^ l / (1 + A) := by
    rw [le_div_iff₀ h1, one_mul]
    calc 1 + A = (1 + A) ^ 1 := (pow_one _).symm
      _ ≤ (1 + A) ^ l := pow_le_pow_right₀ (by linarith) hl
  have hsum : (1 + A) ^ l / (1 + A) + A * (1 + A) ^ l / (1 + A) = (1 + A) ^ l := by
    field_simp
  set S := ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
  have hS : S = D - 1 := by linarith
  rw [hS] at hs
  rw [← hsum]
  nlinarith

lemma t_step (a m r : ℕ) (ha : 0 < a) (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    (1 + (a:ℝ)) * ((m.choose r : ℝ) * (a:ℝ) ^ r) ≤ (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1) := by
  have hrm : r < m := by
    by_contra hc
    rw [not_lt] at hc
    have : a * m ≤ a * r := Nat.mul_le_mul_left a hc
    nlinarith
  have hch := Nat.choose_succ_right_eq m r
  have hch' : (m.choose (r + 1) : ℝ) * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hch
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrm.le] at this
    exact this
  have hR : ((r:ℝ) + 1) * ((a:ℝ) + 1) + (a:ℝ) * r ≤ (a:ℝ) * m := by exact_mod_cast h
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hC : (0:ℝ) ≤ (m.choose r : ℝ) := by positivity
  have hpow : (0:ℝ) < (a:ℝ) ^ r := by positivity
  rw [pow_succ]
  have hk : (1 + (a:ℝ)) * (m.choose r : ℝ) ≤ (m.choose (r + 1) : ℝ) * a := by
    have hr1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
    have : (1 + (a:ℝ)) * (m.choose r : ℝ) * ((r:ℝ) + 1) ≤
        (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) := by
      have e : (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) * a := by
        rw [← hch']; ring
      rw [e]
      have : ((r:ℝ) + 1) * (1 + (a:ℝ)) ≤ ((m:ℝ) - r) * a := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hr1
  nlinarith

lemma N_bound (a m l : ℕ) (_hl : 0 < l) (ha : 0 < a) : ∀ r : ℕ,
    (r + 1) * (a + 1) + a * r ≤ a * m →
    (∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) * ((1 + (a:ℝ)) ^ l - 1) <
      ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  intro r
  induction r with
  | zero =>
    intro h
    have ht := t_step a m 0 ha (by simpa using h)
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      one_pow, mul_one, zero_add] at ht ⊢
    have : (1 + (a:ℝ)) ^ l ≤ ((m.choose 1 : ℝ) * (a:ℝ) ^ 1) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    linarith
  | succ r ih =>
    intro h
    have h' : (r + 1) * (a + 1) + a * r ≤ a * m := by nlinarith
    have hI := ih h'
    have ht := t_step a m (r + 1) ha h
    rw [Finset.sum_range_succ]
    set t1 := (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)
    have ht1 : 0 ≤ t1 := by positivity
    have hp : ((1 + (a:ℝ)) * t1) ^ l ≤ ((m.choose (r + 1 + 1) : ℝ) * (a:ℝ) ^ (r + 1 + 1)) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    rw [mul_pow] at hp
    nlinarith

theorem ascent (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a)
    (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    x m l (a : ℝ) r < x m l (a : ℝ) (r + 1) := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have Dpos : ∀ s : ℕ, 0 < ∑ i ∈ Finset.range (s + 1), ((s.choose i : ℝ) * (a:ℝ) ^ i) ^ l := by
    intro s
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
    have : 0 ≤ ∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℝ) * (a:ℝ) ^ (i + 1)) ^ l :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  unfold x
  rw [div_lt_div_iff₀ (Dpos r) (Dpos (r + 1))]
  have hD := D_step (a:ℝ) hA l r hl
  have hN := N_bound a m l hl ha r h
  rw [Finset.sum_range_succ (fun i => ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) (r + 1)]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D' := ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set T := ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => by positivity)
  have hDp := Dpos r
  have e1 : 0 ≤ N * ((1 + (a:ℝ)) ^ l * D - D') := mul_nonneg hN0 (by linarith)
  have e2 : 0 < (T - N * ((1 + (a:ℝ)) ^ l - 1)) * D := mul_pos (by linarith) hDp
  nlinarith


-- Pascal gives a location-independent lower bound.
lemma min_growth {a : ℝ} (ha : 0 < a) {l : ℕ} (hl : 0 < l) (r : ℕ) :
    (1 + a^l) * R r l a r ≤ R (r+1) l a (r+1) := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      u^l + v^l ≤ (u+v)^l := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    gcongr <;> linarith
  have hp (j : ℕ) (_ : j ∈ range (r+1)) :
      B r a (j+1)^l + a^l * B r a j^l ≤ B (r+1) a (j+1)^l := by
    have e : B (r+1) a (j+1) = B r a (j+1) + a * B r a j := by
      unfold B
      rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
      ring
    rw [e, ← mul_pow]
    exact aux _ _ (by unfold B; positivity) (by unfold B; positivity)
  have h := sum_le_sum hp
  rw [sum_add_distrib,← mul_sum] at h
  have hs : (∑ j ∈ range (r+1), B r a (j+1)^l) + 1 = R r l a r :=
    D_shift a l r hl
  have hr : R (r+1) l a (r+1) = (∑ j ∈ range (r+1), B (r+1) a (j+1)^l) + 1 := by
    rw [R,sum_range_succ']; simp [B]
  rw [hr, add_mul, one_mul]
  unfold R at *
  linarith only [h,hs]

-- Deleting one trial from a binomial distribution. Compare Schubr, ed. 9,
-- Lemma 2.2, https://doi.org/10.5281/zenodo.25643349 .
lemma delete_pt (a n i u v w : ℝ) (hn : 0 < n) (hi : 0 ≤ i) (hi' : i ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (n-i)*u + (i+1)*v = n*(1+a)*w) (d : ℕ) :
    n * ((1+a)*((1+a)*n/(n+1))^d*w^(d+1)) ≤ (n-i)*u^(d+1)+(i+1)*v^(d+1) := by
  have aux := (convexOn_pow (d+1)).2 (show u ∈ Set.Ici (0:ℝ) from hu)
    (show v ∈ Set.Ici (0:ℝ) from hv) (show 0 ≤ (n-i)/(n+1) from
      div_nonneg (by linarith) (by positivity)) (show 0 ≤ (i+1)/(n+1) by positivity)
    (show (n-i)/(n+1)+(i+1)/(n+1) = 1 by field_simp; ring)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, h] at aux
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < n+1)).mp aux)
  rw [show n*(1+a)*w/(n+1) = (1+a)*n/(n+1)*w by ring,mul_pow,
    pow_succ ((1+a)*n/(n+1))]
  field_simp
  exact le_of_eq (by ring)

lemma collect (v : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ range (r+1), (((r:ℝ)+1-i)*v i+(i+1:ℝ)*v (i+1)) =
      ((r:ℝ)+1)*∑ i ∈ range (r+2), v i := by
  have e := sum_range_succ' (fun i : ℕ => (i:ℝ)*v i) (r+1)
  rw [sum_range_succ] at e
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero] at e
  rw [sum_add_distrib,← e,sum_range_succ v]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  ring

lemma delete {a : ℝ} (ha : 0 < a) (r d : ℕ) :
    (1+a)*((1+a)*((r:ℝ)+1)/(r+1+1:ℝ))^d * R r (d+1) a r ≤ R (r+1) (d+1) a (r+1) := by
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  unfold R
  rw [mul_sum, mul_sum,← collect (fun i => B (r+1) a i ^ (d+1)) r]
  refine sum_le_sum fun i hi => ?_
  have hii : i ≤ r := by simpa using hi
  have h : (i:ℝ) ≤ r := by exact_mod_cast hii
  apply delete_pt _ _ _ _ _ _ (by positivity) (by positivity) (by linarith)
    (by unfold B; positivity) (by unfold B; positivity)
  have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r i)
  push_cast [Nat.cast_sub (show i ≤ r+1 by omega)] at e
  rw [mul_comm _ (B _ _ (i+1)), step (show i ≤ r+1 by omega)]
  unfold B
  push_cast
  linear_combination -(a^i*(1+a))*e

lemma half_dn {m l r : ℕ} {a : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m) (hm : m ≤ 2*r+1) :
    x m l a (r+1) < x m l a r := by
  refine compare_dn ha ?_ (min_growth ha hl r)
  have ht : B m a (r+1) ≤ a*B m a r := by
    have hb := bp ha hrm.le
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    rw [step hrm.le]
    have h : (m:ℝ) ≤ 2*r+1 := by exact_mod_cast hm
    rw [mul_comm a (B m a r),mul_assoc (B m a r) a ((r:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ha.le) hb.le
  have hs : B m a r ^ l < R m l a r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [rs]; exact lt_add_of_pos_left _ (rp _ _ _ ha)
  rw [rs,add_mul,one_mul]
  apply add_lt_add_right
  have hp := pow_le_pow_left₀ (bp ha hrm).le ht l
  rw [mul_pow] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))

-- A uniform prefix estimate. If the last ratio is t, all earlier
-- reciprocal ratios are at most q. The first moment of the distance
-- from the next index costs at most 1/(1-q^l), with strict endpoint.
lemma moment {r : ℕ} {w : ℕ → ℝ} {q : ℝ} (w0 : 0 < w 0)
    (hq : 0 < q) (h : ∀ i < r, w i ≤ q*w (i+1)) :
    (1-q) * (∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) < ∑ i ∈ range (r+1), w i := by
  have e : ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i - ∑ i ∈ range (r+1), w i =
      ∑ i ∈ range r, ((r:ℝ)-i)*w i := by
    rw [← sum_sub_distrib,sum_range_succ]
    simp only [show ((r:ℝ)+1-r)*w r-w r=0 by ring,add_zero]
    exact sum_congr rfl fun i _ => by ring
  have b : ∑ i ∈ range r, ((r:ℝ)-i)*w i <
      q * ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i := by
    rw [sum_range_succ',mul_add,mul_sum]
    apply lt_add_of_le_of_pos
    · refine sum_le_sum fun i hi => ?_
      have hir := mem_range.mp hi
      have hz : (i:ℝ) ≤ r := by exact_mod_cast hir.le
      push_cast
      convert mul_le_mul_of_nonneg_left (h i hir) (sub_nonneg.mpr hz) using 1
      ring
    · simp only [Nat.cast_zero,sub_zero]; positivity
  linarith only [e,b]

lemma loss_pt {m r l : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) {i : ℕ} (hi : i < r) :
    B m a (i+1)^l - t^l*B m a i^l ≤
      (l:ℝ)*((a+t)/(t*(r+1:ℝ)+a))*((r:ℝ)+1-↑(i+1)) * B m a (i+1)^l := by
  let u := t*((i:ℝ)+1)/(a*(m-i:ℝ))
  have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have mr : (r:ℝ) < m := by exact_mod_cast hrm
  have hp : 0 < a*(m-i:ℝ) := mul_pos ha (by linarith)
  have hu : 0 ≤ u := div_nonneg (by positivity) hp.le
  have hs : u * B m a (i+1) = t * B m a i := by
    unfold u
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne']
    linear_combination t * step (show i ≤ m by omega) a
  have hu' : 1-u ≤ (a+t)/(t*(r+1:ℝ)+a)*((r:ℝ)+1-↑(i+1)) := by
    push_cast
    rw [show 1-u = (a+t)*((r:ℝ)+1-(i+1))/(a*(m-i:ℝ)) by
      unfold u; rw [eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']; linarith only [e]]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
      (by positivity) (by rw [e]; nlinarith only [mul_le_mul_of_nonneg_left ir ha.le])
  have h := one_add_mul_le_pow (a := u-1) (by linarith) l
  rw [show 1+(u-1)=u by ring] at h
  rw [← mul_pow,← hs, mul_pow,← one_sub_mul]
  have nn := (bp ha (show i+1 ≤ m by omega)).le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg nn l)
  linarith only [h,mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) l)]

lemma growth_prefix {m r l : ℕ} {a t q c : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 < l)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) (hq : 0 < q)
    (hqr : (r:ℝ) ≤ q*(t*((r:ℝ)+1)+a))
    (hc : 0 < c) (hcq : ((r:ℝ)+1)*(a+t) ≤ c*(1-q^l)*(t*((r:ℝ)+1)+a)) :
    R m l a (r+1) < (t^l + l*c/((r:ℝ)+1)) * R m l a r := by
  let w := fun i => B m a i ^ l
  let z := (l:ℝ)*((a+t)/(t*(r+1:ℝ)+a))
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have w0 : 0 < w 0 := by simp [w,B]
  have hi (i : ℕ) (hir : i < r) : w i ≤ q^l*w (i+1) := by
    have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast hir
    have mr : (r:ℝ) < m := by exact_mod_cast hrm
    unfold w
    rw [← mul_pow]
    have hbp := bp ha (show i ≤ m by omega)
    apply pow_le_pow_left₀ hbp.le
    apply le_of_mul_le_mul_right _ (show 0 < a*((m:ℝ)-i) from mul_pos ha (by linarith))
    rw [← step (show i ≤ m by omega),mul_comm q (B m a (i+1)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (bp ha (show i+1 ≤ m by omega)).le
    refine ir.trans (hqr.trans (mul_le_mul_of_nonneg_left ?_ hq.le))
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left ir ha.le]
  have hmo := moment w0 (pow_pos hq l) hi
  have hbound : z*(∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) <
      (l*c/((r:ℝ)+1)) * ∑ i ∈ range (r+1), w i := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hmo
      (show 0 < (l:ℝ)*c/((r:ℝ)+1) by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · unfold z
      rw [mul_div_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hcq]
    · refine sum_nonneg fun i h => mul_nonneg ?_ (by unfold w B; positivity)
      exact sub_nonneg.mpr (by exact_mod_cast (mem_range.mp h).le)
  have z0 : 1 ≤ z*((r:ℝ)+1) := by
    have hz : 1 ≤ (a+t)/(t*(r+1:ℝ)+a)*((r:ℝ)+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [show (0:ℝ) ≤ r by positivity]
    unfold z
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le l1 hz
  have b : (∑ i ∈ range (r+1), w i) - t^l * (∑ i ∈ range r, w i) ≤
      z * (∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) := by
    rw [sum_range_succ',sum_range_succ' (fun i : ℕ => ((r:ℝ)+1-i)*w i),mul_add,
      add_sub_right_comm,mul_sum,← sum_sub_distrib,mul_sum]
    refine add_le_add (sum_le_sum fun i h => ?_) ?_
    · rw [← mul_assoc]
      exact loss_pt (l:=l) ha ht hrm e (mem_range.mp h)
    · rw [Nat.cast_zero,sub_zero,← mul_assoc]
      exact le_mul_of_one_le_left w0.le z0
  have te : w (r+1) = t^l*w r := by
    unfold w
    rw [← mul_pow]
    congr 1
    apply mul_right_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
    rw [step hrm.le,mul_comm t (B m a r),mul_assoc,e]
  change (∑ i ∈ range (r+1+1), w i) < (t^l+l*c/((r:ℝ)+1)) * ∑ i ∈ range (r+1), w i
  rw [sum_range_succ,te]
  linarith only [b,hbound,congrArg (fun u : ℝ => t^l*u) (sum_range_succ w r)]

-- For squares the convexity defect is exactly a sum of squared
-- differences. A linear weight telescopes against the row shift.
lemma square_one {a n : ℝ} (ha : 1 ≤ a) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a*(u-v) = n*(u+a*v)) :
    (1+a)*(u^2+a*v^2) - (u+a*v)^2 ≤ a*n*(u^2-v^2) := by
  have e : 0 ≤ n*(u-v) := by
    by_cases hz : 0 < u+a*v
    · apply nonneg_of_mul_nonneg_left _ hz
      have hp : 0 ≤ a*(u-v)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith only [hp,congrArg (fun s : ℝ => s*(u-v)) h]
    have h₀ : 0 ≤ a*v := mul_nonneg (by linarith) hv
    have u0 : u=0 := by linarith
    have v0 : v=0 := by nlinarith
    rw [u0,v0]; simp
  have nn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) hu) e
  linarith only [nn,congrArg (fun s : ℝ => s*(u-v)) h]

lemma square_growth {a : ℝ} (ha : 1 ≤ a) (r : ℕ) :
    ((1+a)^2 - a*(1+a)/((r:ℝ)+1)) * R r 2 a r ≤ R (r+1) 2 a (r+1) := by
  have ha0 : 0 < a := by linarith
  let f := B r a
  let v (i : ℕ) := if i=0 then 0 else f (i-1)
  let y (i : ℕ) := a - (1+a)*(i:ℝ)/((r:ℝ)+1)
  have pe (i : ℕ) : B (r+1) a i = f i + a*v i := by
    cases i with
    | zero => simp [f,B,v]
    | succ i =>
      simp only [f,B,v,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.choose_succ_succ',
        Nat.cast_add,pow_succ]
      ring
  have eq (i : ℕ) (hi : i ∈ range (r+2)) :
      a*(f i-v i) = y i * (f i + a*v i) := by
    cases i with
    | zero => simp [v,y]
    | succ i =>
      simp only [y, Nat.cast_succ,v,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,f]
      field_simp
      linear_combination (1+a)*step (show i ≤ r by simp at hi; omega) a
  have hg (i : ℕ) (hi : i ∈ range (r+2)) :
      (1+a)*(f i^2 + a*v i^2) - B (r+1) a i ^ 2 ≤ a*(y i*f i^2 - y i*v i^2) := by
    rw [pe,← mul_sub,← mul_assoc]
    exact square_one ha (by unfold f B; positivity)
      (by unfold v; split; exact le_rfl; unfold f B; positivity) (eq i hi)
  have hs := sum_le_sum hg
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at hs
  have st (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*f i^2 = ∑ i ∈ range (r+1), g i*f i^2 := by
    rw [sum_range_succ]
    simp [f,B]
  have sv (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*v i^2 = ∑ i ∈ range (r+1), g (i+1)*f i^2 := by
    rw [sum_range_succ']; simp [v]
  have st1 := st (fun _ => 1)
  have sv1 := sv (fun _ => 1)
  simp only [one_mul] at st1 sv1
  rw [st1,sv1,st y,sv y,← sum_sub_distrib] at hs
  have d (i : ℕ) : y i*f i^2-y (i+1)*f i^2 = (1+a)/((r:ℝ)+1)*f i^2 := by
    simp only [y,Nat.cast_succ]; ring
  simp only [d,← mul_sum] at hs
  unfold f at hs
  unfold R
  rw [mul_div_assoc a]
  linarith only [hs]

end
end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

lemma wide_gap {a n t : ℝ} (ha : 2 ≤ a) (hn : 0 < n) (ht : a < t)
    (he : t*n+(1+a) ≤ (1+a)*n) (d : ℕ) :
    t^(d+2) + ((d:ℝ)+2)*3/n ≤ (1+a)*((1+a)*n/(n+1))^(d+1) := by
  have ht0 : 0 < t := by linarith
  have hz : t ≤ (1+a)*n/(n+1) := by
    rw [le_div_iff₀ (by positivity)]
    have : t < 1+a := lt_of_mul_lt_mul_right (by linarith : t*n < (1+a)*n) hn.le
    linarith
  have gp : ((d:ℝ)+2)*3 ≤ (1+a)*t^(d+1) := by
    induction d with
    | zero => push_cast; norm_num; nlinarith
    | succ d ih =>
      rw [pow_succ _ (d+1),← mul_assoc,Nat.cast_succ]
      nlinarith only [ih, show (0:ℝ) ≤ d by positivity,
        mul_le_mul ih (show (2:ℝ) ≤ t by linarith) (by norm_num) (by positivity)]
  have gap : ((d:ℝ)+2)*3/n ≤ (1+a-t)*t^(d+1) := by
    rw [div_le_iff₀ hn]
    linarith only [gp,mul_le_mul_of_nonneg_right he (pow_nonneg ht0.le (d+1))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hz (d+1)) (by linarith : 0 ≤ 1+a))
  rw [pow_succ t (d+1)]
  linarith only [gap]

theorem weight_dn {m r l a : ℕ} (ha : 2 ≤ a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m)
    (hm : a*(m+1)+(a+1) ≤ (2*a+1)*(r+1))
    (he : l = 1 → a*(m+1)+4 ≤ (2*a+1)*(r+1)) :
    x m l a (r+1) < x m l a r := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  by_cases hh : m ≤ 2*r+1
  · exact half_dn ha0 hl hr hrm hh
  let t := (a:ℝ)*(m-r:ℝ)/(r+1:ℝ)
  have hn : 0 < (r:ℝ)+1 := by positivity
  have eq : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ hn.ne'
  have ht : (a:ℝ) < t := by
    have h : 2*(r:ℝ)+1 < m := by exact_mod_cast lt_of_not_ge hh
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [eq]; nlinarith
  have ht0 := ha0.trans ht
  have hq : (r:ℝ) ≤ (1/2:ℝ)*(t*(r+1:ℝ)+a) := by
    nlinarith [show (0:ℝ) ≤ r by positivity]
  have haux : ((r:ℝ)+1)*(a+t) ≤ 2*(t*(r+1:ℝ)+a) := by
    linarith only [mul_lt_mul_of_pos_right ht hn,ha0]
  have hgap : t*((r:ℝ)+1)+(1+a) ≤ (1+a)*((r:ℝ)+1) := by
    have e : (a:ℝ)*(m+1:ℝ)+(a+1:ℝ) ≤ (2*a+1:ℝ)*(r+1:ℝ) := by exact_mod_cast hm
    linarith only [e,eq]
  rcases (show l=1 ∨ 2 ≤ l by omega) with rfl | hl2
  · have h := growth_prefix ha0 ht0 hl hrm eq (by norm_num : 0 < (1/2:ℝ)) hq
      (by norm_num : (0:ℝ) < 4) (by norm_num; linarith only [haux])
    refine compare_dn ha0 (h.trans_le ?_) (delete ha0 r 0)
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
    have h4 : (a:ℝ)*(m+1:ℝ)+4 ≤ (2*a+1:ℝ)*(r+1:ℝ) := by exact_mod_cast he rfl
    norm_num
    rw [← le_sub_iff_add_le', div_le_iff₀ hn]
    linarith only [eq,h4]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl2
    rw [add_comm] at hd
    subst l
    have h := growth_prefix ha0 ht0 hl hrm eq (by norm_num : 0 < (1/2:ℝ)) hq
      (by norm_num : (0:ℝ) < 3) (by
        refine haux.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hp : (1/2:ℝ)^(d+2) ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one
          (by norm_num) (by norm_num) (by omega)
        linarith)
    refine compare_dn ha0 (h.trans_le ?_) (delete ha0 r (d+1))
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
    push_cast
    exact wide_gap ha' hn ht hgap d

-- Comparisons propagate to smaller ambient rows since the forward
-- ratios of the coefficients increase with the ambient row.
lemma smaller {l m r : ℕ} (_ha : 0 < l)
    (h : x (m+1) l 1 (r+1) < x (m+1) l 1 r) (hr : r < m) :
    x m l 1 (r+1) < x m l 1 r := by
  have ch (i : ℕ) (hi : i ≤ m+1) :
      B m 1 i * ((m:ℝ)+1) = B (m+1) 1 i * ((m:ℝ)+1-i) := by
    have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq m i)
    push_cast [Nat.cast_sub hi] at e
    simpa only [B,one_pow,mul_one] using e
  have t (i : ℕ) (hi : i ∈ range (r+1)) :
      B m 1 (r+1)^l * B (m+1) 1 i^l ≤ B (m+1) 1 (r+1)^l * B m 1 i^l := by
    have ir := mem_range.mp hi
    rw [← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by unfold B; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    rw [mul_right_comm, ch _ (by omega),mul_assoc (B (m+1) 1 (r+1)) (B m 1 i),
      ch i (by omega),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast ir.le) _) (by unfold B; positivity)
  have s := sum_le_sum t
  rw [← mul_sum,← mul_sum] at s
  change B m 1 (r+1)^l * R (m+1) l 1 r ≤ B (m+1) 1 (r+1)^l * R m l 1 r at s
  let u := R (m+1) l 1 (r+1) / R (m+1) l 1 r
  have p : 0 < (1:ℝ) := one_pos
  have hN : R m l 1 (r+1) ≤ u * R m l 1 r := by
    unfold u
    rw [div_mul_eq_mul_div,le_div_iff₀ (rp _ _ _ p),rs,rs]
    linarith only [s]
  change R (m+1) l 1 (r+1) / R (r+1) l 1 (r+1) < R (m+1) l 1 r / R r l 1 r at h
  rw [div_lt_div_iff₀ (rp _ _ _ p) (rp _ _ _ p)] at h
  have hD : u*R r l 1 r < R (r+1) l 1 (r+1) := by
    unfold u; rw [div_mul_eq_mul_div,div_lt_iff₀ (rp _ _ _ p)]
    linarith only [h]
  change R m l 1 (r+1) / R (r+1) l 1 (r+1) < R m l 1 r / R r l 1 r
  rw [div_lt_div_iff₀ (rp _ _ _ p) (rp _ _ _ p)]
  linarith only [mul_le_mul_of_nonneg_right hN (rp r l r p).le,
    mul_lt_mul_of_pos_left hD (rp m l r p)]

lemma down_m {l m r M : ℕ} (hl : 0 < l) (hr : r < m) (hm : m ≤ M)
    (h : x M l 1 (r+1) < x M l 1 r) : x m l 1 (r+1) < x m l 1 r := by
  induction M, hm using Nat.le_induction with
  | base => exact h
  | succ M hM ih => exact ih (smaller hl h (by omega))

lemma long_gap (n t : ℝ) (hn : 3 ≤ n) (ht : t*n=2*n-2) (d : ℕ) :
    t^(d+3)+((d:ℝ)+3)*2/n ≤ 2*(2*n/(n+1))^(d+2) := by
  have hn0 : 0 < n := by linarith
  have te : t=(2*n-2)/n := (eq_div_iff hn0.ne').mpr ht
  have ht0 : 0 ≤ t := by apply nonneg_of_mul_nonneg_left _ hn0; linarith
  have hz : t ≤ 2*n/(n+1) := by
    rw [te,div_le_div_iff₀ hn0 (by linarith)]
    linarith
  have hz' : 3/2 ≤ 2*n/(n+1) := by rw [le_div_iff₀ (by linarith)]; linarith
  induction d with
  | zero =>
    rw [te]; push_cast; norm_num
    field_simp
    have h := sub_nonneg.mpr hn
    linarith only [h,pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4]
  | succ d ih =>
    have h1 : t^(d+3) * t ≤ t^(d+3) * (2*n/(n+1)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : ((d:ℝ)+1+3)*2/n ≤ ((d:ℝ)+3)*2/n * (2*n/(n+1)) := by
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn0]
      nlinarith only [hz',mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) d),
        Nat.cast_nonneg (α:=ℝ) d]
    rw [show d+1+3=d+3+1 by omega,pow_succ,show d+1+2=d+2+1 by omega,
      pow_succ (2*n/(n+1)) (d+2),Nat.cast_succ,← mul_assoc]
    exact (add_le_add h1 h2).trans (by rw [← add_mul]; gcongr)

lemma unit_far {m l r : ℕ} (hl : 2 ≤ l) (hr : 0 < r) (hrm : r < m)
    (hm : m ≤ 3*r) : x m l 1 (r+1) < x m l 1 r := by
  by_cases hh : m ≤ 2*r+1
  · exact half_dn one_pos (by omega) hr hrm hh
  apply down_m (by omega) hrm hm
  let t := (2*(r:ℝ))/((r:ℝ)+1)
  have hn : 3 ≤ (r:ℝ)+1 := by exact_mod_cast (show 3 ≤ r+1 by omega)
  have hn0 : 0 < (r:ℝ)+1 := by positivity
  have ht : t*((r:ℝ)+1)=2*r := div_mul_cancel₀ _ hn0.ne'
  have ht0 : 0 < t := by unfold t; positivity
  have e : t*((r:ℝ)+1) = 1*((↑(3*r):ℝ)-r) := by push_cast; linarith
  have hp : (1/2:ℝ)^l ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have h := growth_prefix one_pos ht0 (show 0 < l by omega) (show r < 3*r by omega) e
    (by norm_num : 0 < (1/2:ℝ)) (by linarith only [ht])
    (by norm_num : (0:ℝ) < 2) (by
      have hw := mul_le_mul_of_nonneg_right hp (show 0 ≤ t*((r:ℝ)+1)+1 by positivity)
      linarith only [ht,hw])
  by_cases h2 : l = 2
  · subst l
    refine compare_dn one_pos (h.trans_le ?_) (square_growth le_rfl r)
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
    unfold t
    push_cast
    field_simp
    linarith
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ l by omega)
    rw [add_comm] at hd; subst l
    refine compare_dn one_pos (h.trans_le ?_) (delete one_pos r (d+2))
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
    push_cast
    rw [one_add_one_eq_two]
    exact long_gap _ _ hn (by linarith only [ht]) d

lemma unit_one {m r : ℕ} (hr : 0 < r) (hrm : r < m)
    (hm : m < 3*r) : x m 1 1 (r+1) < x m 1 1 r := by
  apply down_m one_pos hrm (show m ≤ 3*r-1 by omega)
  let t := (2*(r:ℝ)-1)/((r:ℝ)+1)
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht : t*((r:ℝ)+1)=2*r-1 := div_mul_cancel₀ _ (by positivity)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have e : t*((r:ℝ)+1) = 1*((↑(3*r-1):ℝ)-r) := by
    push_cast [Nat.cast_sub (show 1 ≤ 3*r by omega)]; linarith
  have h := growth_prefix one_pos ht0 (show (0:ℕ) < 1 by norm_num)
    (show r < 3*r-1 by omega) e (by norm_num : 0 < (1/2:ℝ))
    (by linarith only [ht]) (by norm_num : (0:ℝ) < 3) (by norm_num; linarith only [ht])
  refine compare_dn one_pos (h.trans_le ?_) (delete one_pos r 0)
  apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
  norm_num
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [ht]

end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- The curvature error can be summed by parts exactly. Only a third
-- moment is needed for the resulting bound, even at very high powers.
lemma telescope (s t e : ℕ → ℝ) (d σ : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i, s (i+1) = s i + t i)
    (ht : ∀ i, t (i+1) = t i + e i) (ht0 : t 0 = 0)
    (he : ∀ i, 0 ≤ e i) (hc : ∀ i, -d*e i ≤ σ*(e (i+1) - e i)) (l : ℕ) :
    2*σ*s l ≤ 2*σ*s 0 + (σ*((l:ℝ)-1)+(l:ℝ)^2/4*d)*t l := by
  let f (i : ℕ) := σ*(i:ℝ)*(l-i:ℝ)*e i +
    (σ*(2*(i:ℝ)-l-1)+(l:ℝ)^2/4*d)*t i - 2*σ*s i
  have inc (i : ℕ) (hi : i < l) : f i ≤ f (i+1) := by
    have il : (i:ℝ)+1 ≤ l := by exact_mod_cast hi
    have b := mul_le_mul_of_nonneg_left (hc i)
      (show 0 ≤ ((i:ℝ)+1)*(l-(i+1):ℝ) from mul_nonneg (by positivity) (sub_nonneg.mpr il))
    have g := mul_nonneg (mul_nonneg hd (he i)) (sq_nonneg ((l:ℝ)-2*(i+1)))
    unfold f
    rw [hs,ht,Nat.cast_succ]
    linarith only [b,g]
  have aux : ∀ i ≤ l, f 0 ≤ f i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => intro h; exact (ih (by omega)).trans (inc i h)
  have h := aux l le_rfl
  simp only [f,Nat.cast_zero,ht0] at h
  linarith only [h]

lemma tilt_pt {a z σ b : ℝ} (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a)
    (ha : 1 ≤ a) (hu : 0 ≤ 1+a*z) (hv : 0 ≤ 1-z)
    (l : ℕ) :
    2*σ*((1+a*z)^l+a*(1-z)^l) ≤ 2*σ*(1+a) +
      (σ*((l:ℝ)-1)+(l:ℝ)^2/4*(b*|z|))*(a*z*((1+a*z)^l-(1-z)^l)) := by
  let s (i : ℕ) := (1+a*z)^i+a*(1-z)^i
  let t (i : ℕ) := a*z*((1+a*z)^i-(1-z)^i)
  let e (i : ℕ) := a*z^2*(a*(1+a*z)^i+(1-z)^i)
  have ha0 : 0 < a := by linarith
  have hp (i : ℕ) : 0 ≤ e i := by unfold e; positivity
  have hq (i : ℕ) : 0 ≤ t i := by
    unfold t
    rcases le_total 0 z with h | h
    · have hh := mul_nonneg ha0.le h
      exact mul_nonneg hh (sub_nonneg.mpr (pow_le_pow_left₀ hv (by linarith) i))
    · have hh := mul_nonpos_of_nonneg_of_nonpos ha0.le h
      exact mul_nonneg_of_nonpos_of_nonpos hh (sub_nonpos.mpr (pow_le_pow_left₀ hu (by linarith) i))
  have hb : 0 ≤ b := by rcases dir with ⟨_,rfl⟩|⟨_,rfl⟩ <;> linarith
  have hc (i : ℕ) : -(b*|z|)*e i ≤ σ*(e (i+1)-e i) := by
    rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,be⟩
    case inr =>
      subst b
      have x : (1+a*z)^(i+1) ≤ (1+a*|z|)*(1+a*z)^i := by
        rw [pow_succ']
        gcongr
        exact le_abs_self _
      have y : (1-z)^(i+1) ≤ (1+a*|z|)*(1-z)^i := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by
          linarith only [neg_le_abs z,mul_le_mul_of_nonneg_right ha (abs_nonneg z)]) (by positivity)
      have xy := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left x ha0.le) y) (show 0 ≤ a*z^2 by positivity)
      unfold e; linarith only [xy]
    have eq : e (i+1)-e i = (a-1)*z*e i + a*z^2*t i := by
      unfold e t; rw [pow_succ,pow_succ]; ring
    rw [eq]
    have aux := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le z) (sub_nonneg.mpr ha)) (hp i)
    linarith only [aux,mul_nonneg (show 0 ≤ a*z^2 by positivity) (hq i)]
  have h := telescope s t e _ σ (mul_nonneg hb (abs_nonneg z))
    (by intro i; unfold s t; simp only [pow_succ]; ring)
    (by intro i; unfold t e; simp only [pow_succ]; ring)
    (by simp [t]) hp hc l
  simpa only [s,t,pow_zero,mul_one] using h

lemma advance_pow {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) {l : ℕ} (hl : 0 < l) :
    (u-v)*u^(l-1) ≤ u^l - v^l := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu (l-1)) hv
  rw [sub_mul,← pow_succ',Nat.sub_add_cancel hl]
  rw [← pow_succ',Nat.sub_add_cancel hl] at h
  linarith only [h]

lemma sq_cost {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v ≤ w)
    (hz : w*z=u-v) {l : ℕ} (hl : 0 < l) :
    z^2*(u^l+v^l) ≤ z*(u^l-v^l) := by
  have aux {u v t : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (ht : 0 ≤ t)
      (hh : (u+v)*t ≤ u-v) : t^2*(u^l+v^l) ≤ t*(u^l-v^l) := by
    have h₀ := advance_pow hv hu hl
    have h₁ : u^l+v^l ≤ (u+v)*u^(l-1) := by
      rw [add_mul,← pow_succ',Nat.sub_add_cancel hl]
      apply add_le_add_right
      simpa only [← pow_succ',Nat.sub_add_cancel hl] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu (l-1)) hv
    rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    rw [← mul_assoc,mul_comm t]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg (hv.trans hu) _)).trans h₀
  rcases le_total 0 z with h | h
  · have h' := mul_le_mul_of_nonneg_right hw h
    exact aux hv (by nlinarith only [hz,h',mul_nonneg (add_nonneg hu hv) h]) h (h'.trans_eq hz)
  · have h' := mul_le_mul_of_nonneg_right hw (neg_nonneg.mpr h)
    have hn : (v+u)*(-z) ≤ v-u := by linarith only [hz,h']
    have he := aux hu (sub_nonneg.mp (le_trans
      (mul_nonneg (add_nonneg hv hu) (neg_nonneg.mpr h)) hn)) (neg_nonneg.mpr h) hn
    linarith only [he]

lemma row_est {a z u v w σ b : ℝ} (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a)
    (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < w) (he : w=u+a*v) (hz : w*z=u-v) (l : ℕ) :
    2*σ*(u^l+a*v^l) ≤ 2*σ*(1+a)*(w/(1+a))^l +
      (σ*((l:ℝ)-1)+(l:ℝ)^2/4*(b*|z|))*(a*z*(u^l-v^l)) := by
  have ha0 : 0 < a := by linarith
  have hw : 0 < w/(1+a) := by positivity
  have h1 : w/(1+a)*(1+a*z)=u := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [he,congrArg (fun s : ℝ => a*s) hz]
  have h2 : w/(1+a)*(1-z)=v := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [he,hz]
  have hm := mul_le_mul_of_nonneg_left (tilt_pt dir ha
    (nonneg_of_mul_nonneg_right (hu.trans_eq h1.symm) hw)
    (nonneg_of_mul_nonneg_right (hv.trans_eq h2.symm) hw) l) (pow_pos hw l).le
  have e1 : (w/(1+a))^l*(1+a*z)^l=u^l := by rw [←mul_pow,h1]
  have e2 : (w/(1+a))^l*(1-z)^l=v^l := by rw [←mul_pow,h2]
  rw [← e1,← e2]
  linarith only [hm]

lemma third {u v y : ℕ → ℝ} {h : ℝ} {n : ℕ} (hh : 0 < h)
    (uy : ∀ i, y i - y (i+1) = h)
    (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ g : ℕ → ℝ, ∑ i ∈ range n, g i*v i = ∑ i ∈ range n, g (i+1)*u i)
    (sqb : ∀ i ∈ range n, y i^2*(u i+v i) ≤ y i*(u i-v i)) :
    ∑ i ∈ range n, y i^3*(u i-v i) ≤ (3*h/2)*∑ i ∈ range n, y i*(u i-v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum sqb) (by positivity : 0 ≤ 3*h/2))
  simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib]
  rw [hs (fun i => y i ^ 3),hs (fun i => y i ^ 2),← sum_sub_distrib,← mul_add,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 : y i^3 - y (i+1)^3 ≤ 3*h/2*(y i^2+y (i+1)^2) := by
    rw [show y i = h + y (i+1) by linarith only [uy i]]
    linarith only [show 0 < h^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h0 (hu i)]

lemma aggregate {n l : ℕ} {a h c σ b : ℝ}
    (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a) (hc : 0 ≤ c) {u v w z : ℕ → ℝ}
    (ha : 1 ≤ a) (hl : 0 < l) (hh : 0 < h)
    (hz : ∀ i, z i - z (i+1)=h)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i ∈ range n, 0 < w i)
    (he : ∀ i ∈ range n, w i = u i+a*v i)
    (hf : ∀ i ∈ range n, w i*z i=u i-v i)
    (hs : ∀ g : ℕ → ℝ, ∑ i ∈ range n, g i*v i^l = ∑ i ∈ range n, g (i+1)*u i^l)
    (hsm : 3*h*((l:ℝ)^2/4*b)^2 ≤ 2*c^2) :
    (2*(1+a)*σ-(σ*(l-1:ℝ)+c)*(a*h))*(∑ i ∈ range n, u i^l) ≤
      (2*(1+a)*σ)*∑ i ∈ range n, (w i/(1+a))^l := by
  let T := fun i => z i*(u i^l-v i^l)
  let k := (l:ℝ)^2/4*b
  have h0 : 0 < a := by linarith
  have bnd (i : ℕ) (hi : i ∈ range n) : z i^2*(u i^l+v i^l) ≤ T i := by
    apply sq_cost (hu i) (hv i) _ (hf i hi) hl
    rw [he i hi]; nlinarith only [mul_le_mul_of_nonneg_right ha (hv i)]
  have h3 := third hh hz (fun i => pow_nonneg (hu i) l) hs bnd
  change _ ≤ 3*h/2 * ∑ i ∈ range n, T i at h3
  have ht (i : ℕ) (hi : i ∈ range n) : 0 ≤ T i :=
    le_trans (mul_nonneg (sq_nonneg _) (add_nonneg (pow_nonneg (hu _) _) (pow_nonneg (hv _) _))) (bnd i hi)
  have ex (i : ℕ) (hi : i ∈ range n) :
      2*c*(k*|z i| * T i) ≤ c^2*T i+k^2*(z i^3*(u i^l-v i^l)) := by
    have aux := mul_nonneg (sq_nonneg (c-k*|z i|)) (ht i hi)
    have es : |z i| ^2=z i^2 := sq_abs _
    unfold T at aux ⊢
    linarith only [aux,congrArg (fun s : ℝ => k^2*s*(z i*(u i^l-v i^l))) es]
  have hE : ∑ i ∈ range n, k*|z i| * T i ≤ c * ∑ i ∈ range n, T i := by
    rcases hc.eq_or_lt with rfl | hc'
    · change 3*h*k^2 ≤ 2*(0:ℝ)^2 at hsm
      have hk : k=0 := by
        by_contra hn
        have := mul_pos (show 0 < 3*h by positivity) (sq_pos_of_ne_zero hn)
        linarith
      simp [hk]
    have H := sum_le_sum ex
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at H
    apply le_of_mul_le_mul_left _ (show 0 < 2*c by positivity)
    change 3*h*k^2 ≤ 2*c^2 at hsm
    linarith only [H,mul_le_mul_of_nonneg_left h3 (sq_nonneg k),
      mul_le_mul_of_nonneg_right hsm (sum_nonneg ht)]
  have sumT : ∑ i ∈ range n, T i = h*∑ i ∈ range n, u i^l := by
    simp only [T,mul_sub,sum_sub_distrib]
    rw [hs z,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sub_mul,hz]
  have hn := hs (fun _ => 1)
  simp only [one_mul] at hn
  have hi (i : ℕ) (hi : i ∈ range n) :
      2*σ*(u i^l+a*v i^l) ≤ (2*(1+a)*σ)*(w i/(1+a))^l+
        σ*((l:ℝ)-1)*a*T i+a*(k*|z i| * T i) := by
    unfold k T
    linarith only [row_est dir ha (hu i) (hv i) (hw i hi) (he i hi) (hf i hi) l]
  have hi' := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,← mul_sum,hn,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,sumT] at hi'
  rw [sumT] at hE
  linarith only [hi',mul_le_mul_of_nonneg_left hE h0.le]

lemma D_control {a c σ b : ℝ} {l : ℕ}
    (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a) (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*b^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    (1+a)^l*(σ-(σ*((l:ℝ)-1)+c)/(2*((r:ℝ)+1))) * R r l a r ≤ σ*R (r+1) l a (r+1) := by
  have ha0 : 0 < a := by linarith
  let h := (1+a)/(a*((r:ℝ)+1))
  let z (i : ℕ) := 1-h*i
  let u := B r a
  let v (i : ℕ) := if i=0 then 0 else u (i-1)
  let w := B (r+1) a
  have hh : 0 < h := by unfold h; positivity
  have hz (i : ℕ) : z i - z (i+1)=h := by simp only [z,Nat.cast_succ]; ring
  have hu (i : ℕ) : 0 ≤ u i := by unfold u B; positivity
  have hv (i : ℕ) : 0 ≤ v i := by unfold v; split; exact le_rfl; exact hu _
  have hw (i : ℕ) (hi : i ∈ range (r+2)) : 0 < w i := bp ha0 (by exact Nat.le_of_lt_succ (mem_range.mp hi))
  have he (i : ℕ) (_ : i ∈ range (r+2)) : w i = u i + a*v i := by
    cases i with
    | zero => simp [u,v,w,B]
    | succ i =>
      simp only [w,v,u,B,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.choose_succ_succ',
        Nat.cast_add,pow_succ]
      ring
  have hf (i : ℕ) (hi : i ∈ range (r+2)) : w i*z i = u i-v i := by
    have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r i)
    push_cast [Nat.cast_sub (show i ≤ r+1 by exact Nat.le_of_lt_succ (mem_range.mp hi))] at e
    have hu' : u i*((r:ℝ)+1) = w i*((r:ℝ)+1-i) := by
      unfold u w B; linear_combination (a^i)*e
    unfold z h
    field_simp
    linear_combination -(1+a)*hu' - ((r:ℝ)+1)*he i hi
  have up (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*u i^l = ∑ i ∈ range (r+1), g i*u i^l := by
    rw [sum_range_succ]; simp [u,B,zero_pow hl.ne']
  have hs (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*v i^l = ∑ i ∈ range (r+2), g (i+1)*u i^l := by
    rw [up (fun i => g (i+1)),sum_range_succ']; simp [v,zero_pow hl.ne']
  have hsm : 3*h*((l:ℝ)^2/4*b)^2 ≤ 2*c^2 := by
    unfold h
    field_simp
    linarith only [hn]
  have H := aggregate dir hc ha1 hl hh hz hu hv hw he hf hs hsm
  have U := up (fun _ => 1)
  simp only [one_mul] at U
  simp only [U,div_pow,← sum_div] at H
  change (2*(1+a)*σ-(σ*((l:ℝ)-1)+c)*(a*h))*R r l a r ≤
    2*(1+a)*σ*(R (r+1) l a (r+1)/(1+a)^l) at H
  have eq : (2*(1+a)*σ-(σ*((l:ℝ)-1)+c)*(a*h)) =
      2*(1+a)*(σ-(σ*((l:ℝ)-1)+c)/(2*((r:ℝ)+1))) := by unfold h; field_simp
  rw [eq,mul_assoc,mul_assoc (2*(1+a)) σ,← mul_div_assoc] at H
  have H' := le_of_mul_le_mul_left H (show 0 < 2*(1+a) by positivity)
  rw [le_div_iff₀ (by positivity)] at H'
  linarith only [H']

lemma refined_D {a c : ℝ} {l : ℕ} (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*(a-1)^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    (1+a)^l*(1-((l:ℝ)-1+c)/(2*((r:ℝ)+1))) * R r l a r ≤ R (r+1) l a (r+1) := by
  simpa only [one_mul] using D_control (σ:=1) (Or.inl ⟨rfl,rfl⟩) ha1 hc hl r hn

lemma reverse_D {a c : ℝ} {l : ℕ} (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*a^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    R (r+1) l a (r+1) ≤ (1+a)^l*(1-((l:ℝ)-1-c)/(2*((r:ℝ)+1))) * R r l a r := by
  have H := D_control (σ:= -1) (Or.inr ⟨rfl,rfl⟩) ha1 hc hl r hn
  rw [show -1*((l:ℝ)-1)+c= -((l:ℝ)-1-c) by ring,neg_div] at H
  linarith only [H]

end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.lean
lemma quadratic (l : ℕ) (h : ℝ) (h0 : 0 ≤ h) (h2 : h ≤ 2) :
    (1-h/2)^l ≤ 1 - l*h/2 + l*((l:ℝ)-1)*h^2/8 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-h/2))
    have hp : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      by_cases h : l=0
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    linarith only [mul_nonneg hp (show 0 ≤ h^3 by positivity)]

lemma compare_mid {n a c t b : ℝ} {l : ℕ}
    (ha : 0 < a) (hn : 1 ≤ n) (he : t*n=(1+a)*n-(1+a)/2)
    (hx : (1+a)^l * ((1-c)*4*n - (l:ℝ)*(l-1:ℝ)) ≥ 8*l*b*n) :
    t^l + l*b/n ≤ (1+a)^l*(1-((l:ℝ)-1+c)/(2*n)) := by
  have hn0 : 0 < n := by linarith
  have hq := quadratic l (1/n) (by positivity)
    ((div_le_iff₀ hn0).mpr (by linarith))
  have ht : t = (1+a)*(1-1/n/2) := by field_simp; linarith only [he]
  rw [ht,mul_pow]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (1+a)^l by positivity)) _).trans ?_
  field_simp
  linarith only [hx]

lemma mid_prefix {m r l : ℕ} {a t : ℝ} (ha : 1 ≤ a)
    (hrm : r < m) (hl : 4 ≤ l)
    (e : t*((r:ℝ)+1)=a*(m-r:ℝ)) (he : t*((r:ℝ)+1)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (h₀ : a=1 ∨ 3 ≤ a) :
    R m l a (r+1) < (t^l + l*(if a=1 then 8/5 else 3)/((r:ℝ)+1)) * R m l a r := by
  have ha0 : 0 < a := by linarith
  have ht : 0 < t := by
    apply pos_of_mul_pos_left _ (show (0:ℝ) ≤ r+1 by positivity)
    rw [e]; exact mul_pos ha0 (sub_pos.mpr (by exact_mod_cast hrm))
  have hq : (r:ℝ) ≤ 1/2 * (t*((r:ℝ)+1)+a) := by
    nlinarith only [ha,he, mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) r)]
  have hp : (1/2:ℝ)^l ≤ (1/2:ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ t*((r:ℝ)+1)+a by positivity)
  refine growth_prefix ha0 ht (by omega) hrm e (by norm_num : (0:ℝ) < 1/2) hq
    (by split <;> norm_num) ?_
  rcases h₀ with h | h
  · rw [h] at he hp' ⊢
    simp only [if_true]
    linarith only [he,hp']
  · rw [if_neg (show a ≠ 1 by linarith)]
    linarith only [he,hp',ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) r),
      Nat.cast_nonneg (α:=ℝ) r]

lemma weight_power (a : ℝ) (ha : 3 ≤ a) (l : ℕ) (hl : 4 ≤ l) :
    64*(l:ℝ) ≤ (1+a)^l := by
  have h : 64*(l:ℝ) ≤ 4^l := by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,show (4:ℝ) ≤ k by exact_mod_cast hk]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith) l)

lemma mid_weight {m r l : ℕ} {a : ℝ} (ha : 3 ≤ a) (hl : 4 ≤ l) (hrm : r < m)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (hn : 3*(a-1)^2*(l:ℝ)^4 ≤ 16*((r:ℝ)+1)) :
    x m l a (r+1) < x m l a r := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let t := a*(m-r:ℝ)/((r:ℝ)+1)
  have eq : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hN := mid_prefix ha1 hrm hl eq (eq.trans he) (Or.inr ha)
  rw [if_neg (show a ≠ 1 by linarith)] at hN
  have hD := refined_D ha1 (by norm_num : (0:ℝ) ≤ 5/6) (show 0 < l by omega) r (by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+a by positivity),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ (r:ℝ)+1 by positivity),
      show 0 ≤ (r:ℝ)+1 by positivity])
  refine compare_dn ha0 (hN.trans_le (mul_le_mul_of_nonneg_right
    (compare_mid ha0 (by simp) (eq.trans he) ?_) (rp _ _ _ ha0).le)) hD
  have h4 : 4 ≤ (l:ℝ) := by exact_mod_cast hl
  have h1 : 12*(l:ℝ)^2 ≤ (r:ℝ)+1 := by
    have hs : (2:ℝ)^2 ≤ (a-1)^2 := by gcongr; linarith
    have hb : (4:ℝ)^2 ≤ (l:ℝ)^2 := by gcongr
    linarith only [hn,mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ l^4 by positivity),
      mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ l^2 by positivity)]
  have h2 := mul_le_mul_of_nonneg_left
    (show 3/8*((r:ℝ)+1) ≤ (1-5/6)*4*((r:ℝ)+1)-(l:ℝ)*(l-1:ℝ) by
      linarith only [h1,h4,show 0 ≤ (r:ℝ)+1 by positivity])
    (show 0 ≤ (1+a)^l by positivity)
  linarith only [h2,mul_le_mul_of_nonneg_right (weight_power a ha l hl)
    (show 0 ≤ (r:ℝ)+1 by positivity)]

lemma mid_square {m r : ℕ} {a : ℝ} (ha : 3 ≤ a) (hrm : r < m)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (hn : a ≤ r) (hb : 4 ≤ a ∨ 10 ≤ (r:ℝ)) :
    x m 2 a (r+1) < x m 2 a r := by
  have ha0 : 0 < a := by linarith
  let t := a*(m-r:ℝ)/((r:ℝ)+1)
  have et : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ (by positivity)
  have ht : 0 < t := div_pos (mul_pos ha0 (sub_pos.mpr (by exact_mod_cast hrm))) (by positivity)
  let c := (1+a)/2*(1-(1+a)/(4*((r:ℝ)+1)))
  have hc : 0 < c := mul_pos (by positivity)
    (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  have hq : (r:ℝ) ≤ 1/(1+a) * (t*((r:ℝ)+1)+a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),et,he]; linarith
  have hp : ((r:ℝ)+1)*(a+t) ≤ c*(1-(1/(1+a))^2)*(t*((r:ℝ)+1)+a) := by
    have h1 : 1- (1/(1+a))^2 ≥ 0 := by
      have he1 : 1/(1+a) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) he1)
    have e : ((r:ℝ)+1)*(a+t) = (2*(1+a)-1)*((r:ℝ)+1)-(1+a)/2 := by linarith only [et,he]
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1+a)*((r:ℝ)+1) ≤ t*((r:ℝ)+1)+a by linarith) (mul_nonneg hc.le h1))
    have bound : (1+a)*((1+a)^2-5) ≤ 4*((1+a)^2-4*(1+a)+1)*((r:ℝ)+1) := by
      rcases hb with h | h
      · have pp := sub_nonneg.mpr h
        have rr := sub_nonneg.mpr hn
        linarith only [pp,sq_nonneg (a-4),pow_nonneg pp 3,rr,
          mul_nonneg pp rr,mul_nonneg (sq_nonneg (a-4)) rr]
      · have pp := sub_nonneg.mpr ha
        have rr := sub_nonneg.mpr hn
        linarith only [pp,sq_nonneg (a-3),pow_nonneg pp 3,h,
          mul_nonneg pp rr,mul_nonneg (sq_nonneg (a-3)) rr]
    unfold c
    have ident : (1+a)/2*(1-(1+a)/(4*((r:ℝ)+1)))*(1-(1/(1+a))^2)*((1+a)*((r:ℝ)+1)) =
        ((1+a)^2-1)/2*((r:ℝ)+1-(1+a)/4) := by field_simp
    rw [ident]
    linarith only [bound]
  have hN := growth_prefix ha0 ht (by decide : (0:ℕ) < 2) hrm et
    (by positivity : 0 < 1/(1+a)) hq hc hp
  refine compare_dn ha0 (hN.trans_le ?_) (square_growth (by linarith : 1 ≤ a) r)
  apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
  have tt : t = ((1+a)*((r:ℝ)+1)-(1+a)/2)/((r:ℝ)+1) := (eq_div_iff (by positivity)).mpr (et.trans he)
  rw [tt]
  unfold c
  push_cast
  exact le_of_eq (by field_simp; ring)

lemma unit_small {r l : ℕ} (hl : 4 ≤ l)
    (hs : (l ≤ 5 ∧ 15 ≤ r+1) ∨ (6 ≤ l ∧ 14*(r+1) ≥ 5*l*(l-1))) :
    x (3*r+1) l 1 (r+1) < x (3*r+1) l 1 r := by
  let t := ((r:ℝ)+1-1/2)*2/((r:ℝ)+1)
  have et : t*((r:ℝ)+1) = ((r:ℝ)+1-1/2)*2 := div_mul_cancel₀ _ (by positivity)
  have eq : t*((r:ℝ)+1)=1*(↑(3*r+1)-r:ℝ) := by push_cast; linarith only [et]
  have he : t*((r:ℝ)+1)=(1+(1:ℝ))*((r:ℝ)+1)-(1+1)/2 := by linarith only [et]
  have hN := mid_prefix le_rfl (by omega : r < 3*r+1) hl eq he (Or.inl rfl)
  rw [if_pos rfl] at hN
  have hD := refined_D (le_rfl : (1:ℝ) ≤ 1) (le_rfl : (0:ℝ) ≤ 0) (show 0 < l by omega) r (by norm_num)
  refine compare_dn one_pos (hN.trans_le (mul_le_mul_of_nonneg_right
    (compare_mid one_pos (by simp) he ?_) (rp _ _ _ one_pos).le)) hD
  rcases hs with ⟨hl5,hr⟩ | ⟨hl6,hr⟩
  · have hn : (15:ℝ) ≤ r+1 := by exact_mod_cast hr
    interval_cases l <;> norm_num <;> linarith
  · have h : (32:ℝ)*l ≤ 3*2^l := by
      clear hN hD hl hr
      induction l,hl6 using Nat.le_induction with
      | base => norm_num
      | succ d hd ih =>
        rw [pow_succ,Nat.cast_succ]; linarith only [ih,show (6:ℝ) ≤ d by exact_mod_cast hd]
    have hn : 5*(l:ℝ)*(l-1:ℝ) ≤ 14*((r:ℝ)+1) := by
      have hb := (Nat.cast_le (α:=ℝ)).mpr hr
      push_cast [Nat.cast_sub (show 1 ≤ l by omega)] at hb
      exact hb
    rw [one_add_one_eq_two]
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ (2:ℝ)^l by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (r:ℝ)+1 by positivity)]

end GPPeak


namespace GPUnit
open OMA.S_arxiv_2604_14639 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H2.lean
-- Adapted from @Oceanswave.
lemma case_l1 (k : ℕ) (hk : 1 ≤ k) :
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.lean
lemma nat_of_x_eq (m l r : ℕ) (h : x m l (1 : ℝ) r = x m l (1 : ℝ) (r + 1)) :
    (∑ i ∈ Finset.range (r + 1), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 2), ((r + 1).choose i) ^ l) =
      (∑ i ∈ Finset.range (r + 2), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 1), (r.choose i) ^ l) := by
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    by apply Finset.sum_pos' (fun i _ => by positivity); exact ⟨0,by simp,by simp⟩
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    by apply Finset.sum_pos' (fun i _ => by positivity); exact ⟨0,by simp,by simp⟩
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  simp only [one_pow, mul_one] at h
  exact_mod_cast h

lemma choose_prefix_bound (k : ℕ) (hk : 1 ≤ k) : ∀ j : ℕ, j ≤ k →
    (k + 2) * ∑ i ∈ Finset.range j, (3 * k + 1).choose i < k * (3 * k + 1).choose j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.choose_zero_right, mul_one]
    omega
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have hch := Nat.choose_succ_right_eq (3 * k + 1) j
      have hsub : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      have h1 : (2 * k + 2) * (j + 1) ≤ k * (3 * k + 1 - j) := by nlinarith
      have h2 : (2 * k + 2) * (3 * k + 1).choose j * (j + 1) ≤
          k * (3 * k + 1).choose (j + 1) * (j + 1) := by
        calc (2 * k + 2) * (3 * k + 1).choose j * (j + 1)
            = (2 * k + 2) * (j + 1) * (3 * k + 1).choose j := by ring
          _ ≤ k * (3 * k + 1 - j) * (3 * k + 1).choose j := Nat.mul_le_mul_right _ h1
          _ = k * ((3 * k + 1).choose j * (3 * k + 1 - j)) := by ring
          _ = k * ((3 * k + 1).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = k * (3 * k + 1).choose (j + 1) * (j + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
    linarith

lemma choose_sum_lt_mod1 (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), (3 * k + 1).choose i < (3 * k + 1).choose (k + 1) := by
  have hpre := choose_prefix_bound k hk k le_rfl
  rw [Finset.sum_range_succ]
  have h1 : (k + 2) * (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (2 * k + 2) * (3 * k + 1).choose k := by
    rw [mul_add]; linarith
  have hch := Nat.choose_succ_right_eq (3 * k + 1) k
  have hsub : 3 * k + 1 - k = 2 * k + 1 := by omega
  rw [hsub] at hch
  have hpos : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  have h2 : (2 * k + 2) * (k + 1) < (2 * k + 1) * (k + 2) := by nlinarith
  have h3 : (k + 2) * (k + 1) *
        (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by
    calc (k + 2) * (k + 1) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)
        = (k + 1) * ((k + 2) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)) := by ring
      _ < (k + 1) * ((2 * k + 2) * (3 * k + 1).choose k) :=
          Nat.mul_lt_mul_of_pos_left h1 (Nat.succ_pos k)
      _ = (2 * k + 2) * (k + 1) * (3 * k + 1).choose k := by ring
      _ < (2 * k + 1) * (k + 2) * (3 * k + 1).choose k := Nat.mul_lt_mul_of_pos_right h2 hpos
      _ = (k + 2) * ((3 * k + 1).choose k * (2 * k + 1)) := by ring
      _ = (k + 2) * ((3 * k + 1).choose (k + 1) * (k + 1)) := by rw [← hch]
      _ = (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

lemma no_tie_l1_mod1 (k : ℕ) (hk : 1 ≤ k) :
    x (3 * k + 1) 1 (1 : ℝ) k ≠ x (3 * k + 1) 1 (1 : ℝ) (k + 1) := by
  intro heq
  have hnat := nat_of_x_eq (3 * k + 1) 1 k heq
  simp only [pow_one] at hnat
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1)] at hnat
  have hlt := choose_sum_lt_mod1 k hk
  have hpow : 0 < 2 ^ k := by positivity
  rw [pow_succ] at hnat
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R3.lean
-- Adapted from @qadmium.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11fe42f5a2b607df0ea80a2f7073d032c5ee51a7/reductions/oeis-a242169.R1.H2.R1.lean#L24-L109 (via LTS Wiki)
theorem recurrence (j : ℕ) : (j+2)^2 * (∑ i ∈ Finset.range ((j+2) + 1), ((j+2).choose i) ^ 3) =
    (7*j^2+21*j+16)*(∑ i ∈ Finset.range ((j+1) + 1), ((j+1).choose i) ^ 3) + 8*(j+1)^2*(∑ i ∈ Finset.range ((j) + 1), ((j).choose i) ^ 3) := by
  let franel (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i)^3
  change (j+2)^2 * franel (j+2) = (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

private lemma franel_squeeze (k : ℕ) (hk : 1 ≤ k) :
    8*k*(k+1)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) ≤ (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ∧
    (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ≤ (8*k*(k+1)+4)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec := recurrence k
    generalize (∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) = a at *
    generalize (∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) = b at *
    generalize (∑ i ∈ Finset.range ((k+2) + 1), ((k+2).choose i) ^ 3) = c at *
    rw [hrec]
    constructor
    · have aux : (k^2+3*k)*(8*k*(k+1)+4) ≤ 8*(k+1)^4 := by nlinarith
      have hh : (k^2+3*k)*((k+1)^2*b) ≤ 8*(k+1)^4*a := calc
        _ ≤ (k^2+3*k)*((8*k*(k+1)+4)*a) := Nat.mul_le_mul_left _ ih.2
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ aux
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]
    · have aux : 8*(k+1)^4 ≤ 8*k*(k+1)*(k^2+3*k+4) := by nlinarith
      have hh : 8*(k+1)^4*a ≤ (k^2+3*k+4)*((k+1)^2*b) := calc
        _ ≤ 8*k*(k+1)*(k^2+3*k+4)*a := Nat.mul_le_mul_right _ aux
        _ = (k^2+3*k+4)*(8*k*(k+1)*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih.1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]

open Finset

private theorem prefix_bound (k l j : ℕ) (hj : j ≤ k) :
    (2*k+2)^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) ≤
      k^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) + (2*k+2)^l * ((3*k+1).choose j)^l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2*k+2) * (3*k+1).choose j ≤ k * (3*k+1).choose (j+1) := calc
      _ ≤ (3*k+1).choose j * (3*k+1-j) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = (3*k+1).choose (j+1) * (j+1) := (Nat.choose_succ_right_eq (3*k+1) j).symm
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have hp := Nat.pow_le_pow_left h l
    rw [mul_pow, mul_pow] at hp
    rw [sum_range_succ]
    linarith only [ih (by omega), hp]

private lemma lower_prefix (k l : ℕ) (hk : 1 ≤ k) :
    ((2*k+2)^l + k^l) * ((3*k+1).choose k)^l ≤ (2*k+2)^l * (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr := Nat.choose_succ_right_eq (3*(j+1)+1) j
  rw [show 3*(j+1)+1-j = 2*(j+1)+2 by omega] at hr
  have hp := congrArg (fun t : ℕ => t^l) hr
  rw [mul_pow, mul_pow] at hp
  rw [sum_range_succ, sum_range_succ]
  rw [add_mul, mul_comm ((j+1)^l), hp]
  rw [mul_comm _ ((2*(j+1)+2)^l)]
  rw [add_comm, ← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) _)

lemma constraints (k l : ℕ) (hk : 1 ≤ k) (h : (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1), ((k).choose i)^l)) :
    ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ∣ ((3*k+1).choose (k+1))^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ∧
    ((2*k+1)^l * (2*k+2)^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ≤
      (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) * (2*k+2)^l + (2*k+1)^l * k^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) ∧
    (((2*k+2)^l + k^l) * (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ≤
      (2*k+2)^l * (2*k+1)^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) := by
  have ht := prefix_bound k l k le_rfl
  have hs := lower_prefix k l hk
  have hh := Nat.choose_succ_right_eq (3*k+1) k
  rw [show 3*k+1-k = 2*k+1 by omega] at hh
  have hr : (k+1)^l*((3*k+1).choose (k+1))^l = (2*k+1)^l*((3*k+1).choose k)^l := by
    rw [mul_comm, ← mul_pow, hh, mul_pow, mul_comm]
  have hc : 0 < ((3*k+1).choose k)^l := pow_pos (Nat.choose_pos (by omega)) _
  have hn : 0 < (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
    rw [sum_range_succ]
    exact Nat.add_pos_right _ hc
  rw [sum_range_succ (fun i => ((3*k+1).choose i)^l) (k+1)] at h
  generalize (∑ i ∈ range (k+1), ((k).choose i)^l) = d at *
  generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = e at *
  generalize (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) = n at *
  generalize ((3*k+1).choose k)^l = u at *
  generalize ((3*k+1).choose (k+1))^l = v at *
  have de : d ≤ e := Nat.le_of_mul_le_mul_left (by rw [h]; exact Nat.mul_le_mul_right _ (Nat.le_add_right n v) : n*d ≤ n*e) hn
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le de
  subst e
  rw [Nat.add_sub_cancel_left]
  have hn' : n*g = v*d := by linarith only [h]
  refine ⟨⟨n, by rw [← hn', mul_comm]⟩, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) ht,
      congrArg (fun t => (2*k+2)^l*t) hng, congrArg (fun t => k^l*t) hng]
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) hs, congrArg (fun t => (2*k+2)^l*t) hng]

private lemma numeric_gap (k : ℕ) (hk : 11 ≤ k) :
    (7*k^2+6*k+3)*(k+1)*(2*k+2)^3 + (2*k+1)^3*k^3 < (2*k+1)^3*(2*k+2)^3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  linarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]

lemma no_cube (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) ≠ (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1), ((k).choose i)^3) := by
  by_cases h : 11 ≤ k
  · intro htie
    have low := (constraints k 3 hk htie).2.1
    have up := (franel_squeeze k hk).2
    have pos : 0 < (∑ i ∈ range (k+1), ((k).choose i)^3) := by
      rw [sum_range_succ]
      exact Nat.add_pos_right _ (by simp)
    generalize (∑ i ∈ range (k+1), ((k).choose i)^3) = d at *
    generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) = e at *
    have sub : (k+1)^2*(e-d) ≤ (7*k^2+6*k+3)*d := by
      rcases le_total e d with hle|hle
      · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; omega
      · have hh := congrArg (fun x => (k+1)^2*x) (Nat.sub_add_cancel hle)
        linarith only [hh, up]
    have gap := Nat.mul_lt_mul_of_pos_right (numeric_gap k h) pos
    linarith only [low, gap, Nat.mul_le_mul_right ((k+1)*(2*k+2)^3) sub]
  · interval_cases k <;> decide +kernel

lemma unit_index (l : ℕ) (hl : 4 ≤ l) :
    (∑ i ∈ range (1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1+1), ((1+1).choose i)^l) ≠ (∑ i ∈ range (1+1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1), ((1).choose i)^l) := by
  intro h
  have up := (constraints 1 l le_rfl h).2.2
  have h43 : 2 * 3^l < 4^l := by
    clear h up
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ, pow_succ]; linarith [Nat.zero_le (3^l)]
  norm_num [sum_range_succ, Nat.choose] at up
  have pw : 2^l * 2^l = 4^l := by rw [← mul_pow]; norm_num
  have he : 1 + 2^l + 1 - 2 = 2^l := by rw [add_comm 1, add_assoc, Nat.add_sub_cancel]
  rw [he, mul_assoc _ (2^l), pw] at up
  nlinarith [Nat.mul_lt_mul_of_pos_left h43 (pow_pos (by decide : 0 < (4 : ℕ)) l)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L41-L59 (via LTS Wiki)
lemma geom (k : ℕ) : ∀ j ≤ k,
    (k + 2) * (3 * k + 2) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 2 ≤
      (2 * k + 2) ^ 2 * ((3 * k + 1).choose j) ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp; nlinarith
  | succ j ih =>
    intro hj
    rw [sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have hc := Nat.choose_succ_right_eq (3 * k + 1) j
    have h2 : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have ht : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      calc (2 * k + 2) * (3 * k + 1).choose j ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := hc.symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have h3 := Nat.mul_le_mul h2 h2
    nlinarith [h1, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L61-L90 (via LTS Wiki)
theorem tie_two : ∀ k : ℕ, 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 2) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 2) := by
  intro k hk
  have hg := geom k k le_rfl
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i) ^ 2) (k + 1), Nat.sum_range_choose_sq,
    Nat.sum_range_choose_sq]
  have hD := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at hD
  have hc := Nat.choose_succ_right_eq (3 * k + 1) k
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hc
  have hc0 : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  generalize ∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ 2 = N at *
  generalize (3 * k + 1).choose (k + 1) = c1 at *
  generalize (3 * k + 1).choose k = c at *
  have hB : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  generalize (2 * k).choose k = B0 at *
  generalize (2 * (k + 1)).choose (k + 1) = B1 at *
  have key : (3 * k + 1) * N < (k + 1) * c1 ^ 2 := by
    have hpos : 0 < (k + 2) * (3 * k + 2) * (k + 1) ^ 2 := by positivity
    refine Nat.lt_of_mul_lt_mul_right (a := (k + 2) * (3 * k + 2) * (k + 1) ^ 2) ?_
    have e : (k + 1) * c1 ^ 2 * ((k + 2) * (3 * k + 2) * (k + 1) ^ 2) =
        (k + 1) * (k + 2) * (3 * k + 2) * (c * (2 * k + 1)) ^ 2 := by rw [← hc]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul_left ((3 * k + 1) * (k + 1) ^ 2) hg, mul_pos (mul_pos hc0 hc0) (by positivity : 0 < (k + 1) * (4 * k ^ 3 + 3 * k ^ 2))]
  apply ne_of_lt
  refine Nat.lt_of_mul_lt_mul_left (a := k + 1) ?_
  nlinarith [key, hD]


end GPUnit


namespace GPArith
open OMA.S_arxiv_2604_14639 Finset

private def S (m l a r : ℕ) : ℕ := ∑ i ∈ range (r+1), (m.choose i*a^i)^l

lemma row_one (m l a r : ℕ) : S m l a r ≡ 1 [MOD a^l] := by
  rw [S,sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

lemma tie_nat {l a m r : ℕ} (ha : 0 < a)
    (h : x m l a r = x m l a (r+1)) :
    S m l a r * S (r+1) l a (r+1) =
      (S m l a r + (a^l)^(r+1) * (m.choose (r+1))^l)*S r l a r := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hd (s : ℕ) : 0 < ∑ i ∈ range (s+1), ((s.choose i:ℝ)*a^i)^l := by
    refine sum_pos' (fun i _ => by positivity) ⟨0,by simp,by simp⟩
  unfold x at h
  rw [div_eq_div_iff (hd _).ne' (hd _).ne'] at h
  have eq : S m l a r * S (r+1) l a (r+1) = S m l a (r+1) * S r l a r := by
    unfold S; exact_mod_cast h
  have e : S m l a (r+1) = S m l a r + (a^l)^(r+1)*(m.choose (r+1))^l := by
    rw [S,sum_range_succ,S,mul_pow,←pow_mul,mul_comm (r+1) l,pow_mul,mul_comm ((m.choose (r+1))^l)]
  rw [eq,e]

-- The extra digit of the increment is determined by the ambient row.
lemma quotient {t N D E B n : ℕ} (ht : 0 < t) (hN : 0 < N)
    (un : N ≡ 1 [MOD t]) (ud : D ≡ 1 [MOD t])
    (h : N*E = (N+t^n*B)*D) :
    ∃ v : ℕ, E = D+t^n*v ∧ N*v = B*D ∧ v ≡ B [MOD t] := by
  have hc : Nat.Coprime N t := Nat.coprime_of_mul_modEq_one 1 (by simpa using un)
  have de : D ≤ E := Nat.le_of_mul_le_mul_left
    (by rw [h]; exact Nat.mul_le_mul_right D (Nat.le_add_right _ _)) hN
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le de
  have eg : N*g = t^n*(B*D) := by linarith only [h]
  have hd : t^n ∣ g := (hc.symm.pow_left _).dvd_of_dvd_mul_left ⟨_,eg⟩
  obtain ⟨v,rfl⟩ := hd
  have ev : N*v = B*D := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ht n)
    linarith only [eg]
  refine ⟨v,rfl,ev,?_⟩
  have cm : N*v ≡ B*D [MOD t] := ev ▸ Nat.ModEq.refl _
  simpa using ((un.mul_right v).symm.trans cm).trans (ud.mul_left B)

lemma point {a m r l : ℕ} (ha : 0 < a)
    (h : x m l a r = x m l a (r+1)) :
    ∃ v : ℕ, S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v ∧
      S m l a r*v=(m.choose (r+1))^l*S r l a r ∧ v ≡ (m.choose (r+1))^l [MOD a^l] := by
  have hp : 0 < S m l a r := by
    rw [S,sum_range_succ']; simp
  exact quotient (pow_pos ha _) hp (row_one _ _ _ _) (row_one _ _ _ _) (tie_nat ha h)

lemma row_two (m l a r : ℕ) :
    S m l a (r+1) ≡ 1+a^l*m^l [MOD a^l*a^l] := by
  rw [S,sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow,zero_add,Nat.choose_one_right,pow_one]
  rw [add_assoc,mul_pow,mul_comm (m^l),add_comm 1]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  rw [←mul_pow]
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (by rw [pow_succ,pow_succ]; exact ⟨a^i,by ring⟩) _

lemma first_digit {a l r v : ℕ} (ha : 0 < a) (hr : 0 < r)
    (he : S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v) :
    a^l ∣ (r+1)^l-r^l := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h : S (s+1) l a (s+1) ≡ S (s+1+1) l a (s+1+1) [MOD a^l*a^l] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_two]
    exact pow_dvd_pow _ (by omega)
  have hd := ((row_two (s+1) l a s).symm.trans h).trans (row_two (s+1+1) l a (s+1))
  exact (Nat.ModEq.mul_left_cancel' (pow_ne_zero l ha.ne')
    (Nat.ModEq.add_left_cancel' 1 hd)).dvd'

lemma row_three (m l a r : ℕ) :
    S m l a (r+2) ≡ 1+a^l*(m^l+a^l*(m.choose 2)^l) [MOD a^l*((a^l)^2)] := by
  rw [S,sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow,zero_add,Nat.choose_one_right,pow_one]
  rw [add_assoc _ _ (_ ^ _),add_assoc,add_assoc]
  have h : ∀ y : ℕ, (m.choose (1+1)*a^(1+1))^l+((m*a)^l+1)=1+a^l*(m^l+a^l*(m.choose 2)^l) := by
    intro y; rw [mul_pow,mul_pow,←pow_mul,mul_comm (1+1) l,pow_mul]; ring
  rw [h 0]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  rw [pow_two,←mul_pow,←mul_pow]
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (by rw [pow_succ,pow_succ,pow_succ]; exact ⟨a^i,by ring⟩) _

lemma second_digit {a l r v : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (he : S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v) :
    ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2] := by
  have aux (j : ℕ) (hj : 2 ≤ j) :
      S j l a j ≡ 1+a^l*(j^l+a^l*(j.choose 2)^l) [MOD a^l*((a^l)^2)] := by
    simpa [Nat.sub_add_cancel hj] using row_three j l a (j-2)
  have h : S r l a r ≡ S (r+1) l a (r+1) [MOD a^l*((a^l)^2)] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have hd := ((aux r hr).symm.trans h).trans (aux (r+1) (by omega))
  have e := (Nat.ModEq.mul_left_cancel' (pow_ne_zero l ha.ne')
    (Nat.ModEq.add_left_cancel' 1 hd)).mul_left (2^l)
  have cc (j : ℕ) : 2*j.choose 2 = j*(j-1) := by
    have ee := Nat.choose_succ_right_eq j 1
    simpa [Nat.choose_one_right,mul_comm] using ee
  rw [mul_add,mul_left_comm (2^l) (a^l),← mul_pow,← mul_pow,cc,
    mul_add (2^l),mul_left_comm (2^l) (a^l),← mul_pow 2 (r+1),← mul_pow 2 ((r+1).choose 2),cc,Nat.add_sub_cancel] at e
  exact e

-- Adapted and strengthened from @hristovassilev.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R3.lean
private theorem powDiff_dvd (x y n : ℕ) (hyx : y ≤ x) :
    x - y ∣ x ^ n - y ^ n := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub hyx, Nat.cast_sub (Nat.pow_le_pow_left hyx n)]
  push_cast
  exact sub_dvd_pow_sub_pow (x : ℤ) (y : ℤ) n

theorem power_info {p r l k : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hl : l ≠ 0) (hk : k ≠ 0) (h : p ^ k ∣ (r + 1) ^ l - r ^ l) :
    (¬ p ∣ r) ∧ (¬ p ∣ r + 1) ∧
      2 ≤ Nat.gcd l (p-1) ∧
      (Nat.gcd l (p-1) = 2 → p ∣ 2*r+1) ∧
      (∀ d : ℕ, 0 < d → p ∣ (r+1)^d-r^d → p^k ∣ l*((r+1)^d-r^d)) ∧
      p^k ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpDiff : p ∣ (r + 1) ^ l - r ^ l := (dvd_pow_self _ hk).trans h
  have hlt : r ^ l < (r + 1) ^ l := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hpDiff
  rw [Nat.cast_sub hlt.le] at hz
  push_cast at hz
  have heq := sub_eq_zero.mp hz
  have hr : (r : ZMod p) ≠ 0 := by
    intro hr
    rw [hr, zero_pow hl] at heq
    exact (pow_ne_zero l (by simp)) heq
  have hs : (r : ZMod p) + 1 ≠ 0 := by
    intro hs
    rw [hs, zero_pow hl] at heq
    exact hr ((pow_eq_zero_iff hl).1 heq.symm)
  have hrd : ¬ p ∣ r := fun hd => hr ((ZMod.natCast_eq_zero_iff r p).2 hd)
  have hsd : ¬ p ∣ r + 1 := by
    intro hd
    apply hs
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r + 1) p).2 hd
  let u : ZMod p := (r+1:ZMod p)/r
  have h₁ : u^l = 1 := by
    unfold u; rw [div_pow,heq,div_self (pow_ne_zero _ hr)]
  have h₂ : u^(p-1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (div_ne_zero hs hr)
  let g := Nat.gcd l (p-1)
  have hg : u^g=1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr h₁) (orderOf_dvd_iff_pow_eq_one.mpr h₂))
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hl)
  have g2 : 2 ≤ g := by
    by_contra! H
    rw [show g=1 by omega,pow_one] at hg
    have h0 := (div_eq_iff hr).mp hg
    simp at h0
  have bg : p ∣ (r+1)^g-r^g := by
    unfold u at hg
    rw [div_pow,div_eq_iff (pow_ne_zero _ hr),one_mul] at hg
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) g)]
    push_cast
    rw [hg,sub_self]
  have lift (d : ℕ) (hd : 0 < d) (hb : p ∣ (r+1)^d-r^d) :
      p^k ∣ l*((r+1)^d-r^d) := by
    have hlt' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hd.ne'
    have hUnit : ¬ p ∣ (r + 1) ^ d := fun h => hsd (hp.dvd_of_dvd_pow h)
    have hLift : p ^ k ∣ ((r + 1) ^ d) ^ l - (r ^ d) ^ l := by
      simpa only [← pow_mul, Nat.mul_comm d l] using
        h.trans (powDiff_dvd ((r + 1) ^ l) (r ^ l) d hlt.le)
    have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
      (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hlt' hl))).1 hLift
    rw [padicValNat.pow_sub_pow hpOdd hlt' hb hUnit hl] at hval
    refine (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
      (mul_ne_zero hl (Nat.sub_ne_zero_of_lt hlt'))).2 ?_
    rwa [padicValNat.mul hl (Nat.sub_ne_zero_of_lt hlt'), add_comm]
  refine ⟨hrd,hsd,g2,?_,lift,lift _ gpos bg⟩
  intro hg'
  change g=2 at hg'
  rw [hg',show (r+1)^2-r^2=2*r+1 by
    rw [show (r+1)^2=r^2+(2*r+1) by ring,Nat.add_sub_cancel_left]] at bg
  exact bg

lemma odd_weight {a r l : ℕ} (hl : 0 < l) (hd : a^l ∣ (r+1)^l - r^l) :
    Odd a := by
  apply Nat.odd_iff.mpr
  have hn : 2 ∣ a → False := by
    intro h
    have he := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_succ r) l)).mpr
      ((dvd_pow h hl.ne').trans hd)
    unfold Nat.ModEq at he
    rw [Nat.pow_mod,Nat.pow_mod (r+1)] at he
    rcases (show r%2=0 ∨ r%2=1 by omega) with h0|h1
    · rw [h0,show (r+1)%2=1 by omega,zero_pow hl.ne',one_pow] at he
      omega
    · rw [h1,show (r+1)%2=0 by omega,zero_pow hl.ne',one_pow] at he
      omega
  by_contra hf
  apply hn
  omega

lemma at_prime {p k r a l : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : p^k ∣ a)
    (hl : 0 < l) (hd : a^l ∣ (r+1)^l-r^l) :
    (¬ p ∣ r) ∧ (¬ p ∣ r+1) ∧ 2 ≤ Nat.gcd l (p-1) ∧
    (Nat.gcd l (p-1)=2 → p ∣ 2*r+1) ∧
    (p ∣ 2*r+1 → p^(k*l) ∣ l*(2*r+1)) ∧
    p^(k*l) ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := by
  have ho : Odd p := by
    rcases hp.eq_two_or_odd with h|h
    · subst p
      exact ((odd_weight hl hd).not_two_dvd_nat ((dvd_pow_self 2 hk.ne').trans ha)).elim
    · exact Nat.odd_iff.mpr h
  have h1 := (pow_dvd_pow_of_dvd ha l).trans hd
  rw [←pow_mul] at h1
  obtain ⟨hn,hm,hg,h₂,hc,hg'⟩ := power_info hp ho hl.ne' (Nat.mul_pos hk hl).ne' h1
  refine ⟨hn,hm,hg,h₂,?_,hg'⟩
  have e : (r+1)^2-r^2=2*r+1 := by
    rw [show (r+1)^2=r^2+(2*r+1) by ring,Nat.add_sub_cancel_left]
  simpa only [e] using hc 2 (by decide)

lemma central {a l r : ℕ} (hl : 0 < l) (hd : a^l ∣ (r+1)^l-r^l)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1) :
    a^l ∣ l*(2*r+1) ∧ a ∣ 2*r+1 := by
  have hv (p k : ℕ) (hp : p.Prime) (hk : p^k ∣ a) :
      p^(k*l) ∣ l*(2*r+1) := by
    by_cases k0 : k=0
    · simp [k0]
    exact (at_prime hp (by omega) hk hl hd).2.2.2.2.1
      (h _ hp ((dvd_pow_self p k0).trans hk))
  constructor
  · apply (Nat.factorization_prime_le_iff_dvd (by
      have ha := odd_weight hl hd
      have : a ≠ 0 := by rintro rfl; simp at ha
      positivity) (by positivity)).mp
    intro p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_comm]
    exact (hp.pow_dvd_iff_le_factorization (by positivity)).mp
      (hv p _ hp (Nat.ordProj_dvd a p))
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    rcases Nat.eq_zero_or_pos k with rfl|hk'
    · simp
    let _ : Fact p.Prime := ⟨hp⟩
    have hkl := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity : l*(2*r+1) ≠ 0)).mp
      (hv p k hp hk)
    rw [padicValNat.mul hl.ne' (by positivity)] at hkl
    have hll : padicValNat p l < l := by
      by_contra! he
      have ht := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hl.ne').mpr he
      exact (Nat.lt_two_pow_self : l < 2^l).not_ge
        ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hl ht))
    apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity : 2*r+1 ≠ 0)).mpr
    nlinarith

end GPArith


namespace GPArith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R3.lean
private theorem swap_powers {p n : ℕ} (hp : 3 ≤ p) (hpn : p ≤ n) : n ^ p ≤ p ^ n := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hp0 : (0 : ℝ) < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 ≤ (p : ℝ) := Real.exp_one_lt_three.le.trans hp'
  have hlog := Real.log_div_self_antitoneOn he (he.trans hpn') hpn'
  have hc := (div_le_div_iff₀ hn0 hp0).1 hlog
  have out : (n : ℝ)^p ≤ (p : ℝ)^n := by
    apply (Real.log_le_log_iff (pow_pos hn0 _) (pow_pos hp0 _)).1
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast out

theorem exponent_le_index {a l r : ℕ} (ha : 3 ≤ a) (ho : Odd a)
    (hl : 0 < l) (hr : 1 ≤ r) (hd : a^l ∣ (r+1)^l - r^l) :
    a ≤ r ∧ l ≤ r := by
  have ht := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hlow := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
  have har : a ≤ r := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn l
    have hpos : 0 < r^l := pow_pos hr _
    omega
  refine ⟨har, ?_⟩
  by_contra! hrl
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd _
  have hpo : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exact False.elim (ho.not_two_dvd_nat (h ▸ hpa))
    · exact Nat.odd_iff.mpr h
  have hp3 : 3 ≤ p := by obtain ⟨k,h⟩ := hpo; have := hp.two_le; omega
  have hpl : p ≤ l := (Nat.le_of_dvd (by omega) hpa).trans (by omega)
  have hpDiff := (pow_dvd_pow_of_dvd hpa l).trans hd
  obtain ⟨_,_,_,_,lift,_⟩ := power_info hp hpo hl.ne' hl.ne' hpDiff
  have hLift := lift _ (show 0 < p-1 by omega) (by
    let _ : Fact p.Prime := ⟨hp⟩
    have ne := power_info hp hpo hl.ne' hl.ne' hpDiff
    have he : (r : ZMod p) ≠ 0 := fun hu => ne.1 ((ZMod.natCast_eq_zero_iff _ _).1 hu)
    have he' : (↑(r+1) : ZMod p) ≠ 0 := fun hu => ne.2.1 ((ZMod.natCast_eq_zero_iff _ _).1 hu)
    apply (ZMod.natCast_eq_zero_iff _ p).1
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) (p-1)), Nat.cast_pow,Nat.cast_pow,
      ZMod.pow_card_sub_one_eq_one he',ZMod.pow_card_sub_one_eq_one he,sub_self])
  have h1 : 0 < (r+1)^(p-1) - r^(p-1) :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by omega))
  have h2 := Nat.le_of_dvd (Nat.mul_pos hl h1) hLift
  have hsmall : (r+1)^(p-1) - r^(p-1) < (r+1)^(p-1) := by
    have := pow_pos (n := p-1) (show 0 < r by omega)
    omega
  have h3 : l * ((r+1)^(p-1) - r^(p-1)) < l^p := calc
    _ < l * (r+1)^(p-1) := Nat.mul_lt_mul_of_pos_left hsmall hl
    _ ≤ l * l^(p-1) := Nat.mul_le_mul_left l (Nat.pow_le_pow_left hrl _)
    _ = l^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (not_lt_of_ge (swap_powers hp3 hpl)) (h2.trans_lt h3)

lemma central_even {a l r : ℕ} (ha : 3 ≤ a) (hl : 0 < l)
    (hd : a^l ∣ (r+1)^l-r^l) (hz : a ∣ 2*r+1) : Even l := by
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpa : p ∣ a := Nat.minFac_dvd _
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  have hr : (r : ZMod p) ≠ 0 := fun he => ne.1 ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have e := (ZMod.natCast_eq_zero_iff _ p).2 (hpa.trans hz)
  push_cast at e
  have e' : (r:ZMod p)+1 = -r := by linear_combination e
  have oh := (ZMod.natCast_eq_zero_iff _ p).2 ((dvd_pow hpa hl.ne').trans hd)
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) l)] at oh
  push_cast at oh
  rw [e',ho.neg_pow] at oh
  have h2 : (2:ZMod p) * (r:ZMod p)^l = 0 := by linear_combination -oh
  have hh := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hr)
  rw [hh,zero_mul,zero_add] at e
  exact one_ne_zero e

-- Once 8 a^l dominates 3(a-1)^2 l^5, the central congruence puts
-- the row in the uniform third moment range.
lemma exp_step {a l : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (ha' : 4 ≤ a ∨ 5 ≤ l) :
    (l+1)^5 ≤ l^5*a := by
  rcases ha' with ha' | hl'
  · have h := Nat.pow_le_pow_left (show 4*(l+1) ≤ 5*l by omega) 5
    rw [mul_pow,mul_pow] at h
    linarith only [h,Nat.mul_le_mul_left (l^5) ha',Nat.zero_le (l^5)]
  · have h := Nat.pow_le_pow_left (show 5*(l+1) ≤ 6*l by omega) 5
    rw [mul_pow,mul_pow] at h
    linarith only [h,Nat.mul_le_mul_left (l^5) ha,Nat.zero_le (l^5)]

lemma big_power {a l b : ℕ} (ha : 3 ≤ a) (hb : 4 ≤ b) (ha' : 4 ≤ a ∨ 5 ≤ b)
    (h : 3*(a-1)^2*b^5 ≤ 8*a^b) (hl : b ≤ l) :
    3*(a-1)^2*l^5 ≤ 8*a^l := by
  induction l,hl using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    refine le_trans (Nat.mul_le_mul_left _ (exp_step ha (hb.trans hi) (by omega))) ?_
    rw [← mul_assoc,pow_succ a,← mul_assoc]
    exact Nat.mul_le_mul_right a ih

lemma power_or_exception {a l : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (hodd : Odd a) (he : Even l) :
    3*(a-1)^2*l^5 ≤ 8*a^l ∨
    (a=3 ∧ (l=4 ∨ l=6 ∨ l=8 ∨ l=10)) ∨ (a=5 ∧ (l=4 ∨ l=6)) ∨ (7 ≤ a ∧ a ≤ 17 ∧ l=4) := by
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at he
  by_cases h19 : 19 ≤ a
  · left; apply big_power ha (by decide : 4 ≤ 4) (by omega) _ hl
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h19
    rw [show 19+x-1=18+x by omega]
    linarith only [Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3),Nat.zero_le (x^4)]
  by_cases h7 : 7 ≤ a
  · by_cases h6 : 6 ≤ l
    · left; apply big_power ha (by decide : 4 ≤ 6) (by omega) _ h6
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h7
      rw [show 7+x-1=6+x by omega]
      linarith only [Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3),Nat.zero_le (x^4),
        Nat.zero_le (x^5),Nat.zero_le (x^6)]
    · right; omega
  have hs : a=3 ∨ a=5 := by omega
  rcases hs with rfl | rfl
  · by_cases ht : 12 ≤ l
    · exact Or.inl (big_power ha (by decide : 4 ≤ 12) (by omega) (by decide) ht)
    · right; omega
  · by_cases ht : 8 ≤ l
    · exact Or.inl (big_power ha (by decide : 4 ≤ 8) (by omega) (by decide) ht)
    · right; omega

private lemma c3_4 (r : ℕ) (hv : 3^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+3^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+3^4*((r+1)*r)^4) [MOD (3^4)^2]) :
    3*(3-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=40 ∨ r=121 by omega) with rfl | rfl <;>
    (revert h2; decide +kernel)

private lemma c3_6 (r : ℕ) (hv : 3^6 ∣ 6*(2*r+1))
    (h2 : ((2*r)^6+3^6*(r*(r-1))^6) ≡
      ((2*(r+1))^6+3^6*((r+1)*r)^6) [MOD (3^6)^2]) :
    3*(3-1)^2*6^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=121 ∨ r=364 ∨ r=607 ∨ r=850 by omega) with rfl | rfl | rfl | rfl <;>
    (revert h2; decide +kernel)

private lemma c3_8 (r : ℕ) (hv : 3^8 ∣ 8*(2*r+1))
    (_h2 : ((2*r)^8+3^8*(r*(r-1))^8) ≡
      ((2*(r+1))^8+3^8*((r+1)*r)^8) [MOD (3^8)^2]) :
    3*(3-1)^2*8^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c3_10 (r : ℕ) (hv : 3^10 ∣ 10*(2*r+1))
    (_h2 : ((2*r)^10+3^10*(r*(r-1))^10) ≡
      ((2*(r+1))^10+3^10*((r+1)*r)^10) [MOD (3^10)^2]) :
    3*(3-1)^2*10^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c5_4 (r : ℕ) (hv : 5^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+5^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+5^4*((r+1)*r)^4) [MOD (5^4)^2]) :
    3*(5-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=312 by omega) with rfl
  revert h2
  decide +kernel

private lemma c5_6 (r : ℕ) (hv : 5^6 ∣ 6*(2*r+1))
    (_h2 : ((2*r)^6+5^6*(r*(r-1))^6) ≡
      ((2*(r+1))^6+5^6*((r+1)*r)^6) [MOD (5^6)^2]) :
    3*(5-1)^2*6^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c7_4 (r : ℕ) (hv : 7^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+7^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+7^4*((r+1)*r)^4) [MOD (7^4)^2]) :
    3*(7-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=1200 by omega) with rfl
  revert h2
  decide +kernel

private lemma c9_4 (r : ℕ) (hv : 9^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+9^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+9^4*((r+1)*r)^4) [MOD (9^4)^2]) :
    3*(9-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c11_4 (r : ℕ) (hv : 11^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+11^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+11^4*((r+1)*r)^4) [MOD (11^4)^2]) :
    3*(11-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c13_4 (r : ℕ) (hv : 13^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+13^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+13^4*((r+1)*r)^4) [MOD (13^4)^2]) :
    3*(13-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c15_4 (r : ℕ) (hv : 15^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+15^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+15^4*((r+1)*r)^4) [MOD (15^4)^2]) :
    3*(15-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c17_4 (r : ℕ) (hv : 17^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+17^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+17^4*((r+1)*r)^4) [MOD (17^4)^2]) :
    3*(17-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

theorem central_size {a l r : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (ho : Odd a) (he : Even l)
    (hv : a^l ∣ l*(2*r+1))
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2]) :
    3*(a-1)^2*l^4 ≤ 16*(r+1) := by
  rcases power_or_exception ha hl ho he with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨h₁,h₂,rfl⟩
  · have hv' := Nat.le_of_dvd (by positivity) hv
    apply Nat.le_of_mul_le_mul_right _ (show 0 < l by omega)
    rw [mul_assoc (3*(a-1)^2),←pow_succ]
    change 3*(a-1)^2*l^5 ≤ _
    linarith only [h,hv',hl]
  · rcases h with rfl|rfl|rfl|rfl
    · exact c3_4 r hv h2
    · exact c3_6 r hv h2
    · exact c3_8 r hv h2
    · exact c3_10 r hv h2
  · rcases h with rfl|rfl
    · exact c5_4 r hv h2
    · exact c5_6 r hv h2
  · rw [Nat.odd_iff] at ho
    rcases (show a=7 ∨ a=9 ∨ a=11 ∨ a=13 ∨ a=15 ∨ a=17 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c7_4 r hv h2
    · exact c9_4 r hv h2
    · exact c11_4 r hv h2
    · exact c13_4 r hv h2
    · exact c15_4 r hv h2
    · exact c17_4 r hv h2

end GPArith


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- Odd-index dominance at large powers, following the argument of
-- @MonMothma1ABY in Left to Solve note 3200556.
lemma prefix_cap {m l s : ℕ} {q : ℝ} (hs : s ≤ m)
    (h0 : 0 ≤ q) (hh : (s:ℝ) ≤ q*((m:ℝ)-s+1)) (hq : q^l ≤ 1/56) :
    R m l 1 s ≤ 56/55*B m 1 s^l := by
  have hb (i : ℕ) (hi : i < s) : B m 1 i^l ≤ 1/56 * B m 1 (i+1)^l := by
    have ih : (i:ℝ)+1 ≤ s := by exact_mod_cast hi
    have mh : (s:ℝ) ≤ m := by exact_mod_cast hs
    have hp : 0 < (m:ℝ)-i := by linarith
    have ht : B m 1 i ≤ q*B m 1 (i+1) := by
      apply le_of_mul_le_mul_right _ hp
      have he := step (show i ≤ m by omega) (1:ℝ)
      rw [one_mul] at he
      rw [← he,mul_comm q,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
      exact ih.trans (hh.trans (mul_le_mul_of_nonneg_left (by linarith) h0))
    have aux := pow_le_pow_left₀ (bp one_pos (show i ≤ m by omega)).le ht l
    rw [mul_pow] at aux
    exact aux.trans (mul_le_mul_of_nonneg_right hq (by unfold B; positivity))
  have h : ∑ i ∈ range s, B m 1 i^l ≤ 1/56*∑ i ∈ range (s+1), B m 1 i^l := by
    rw [sum_range_succ',mul_add,mul_sum]
    exact le_add_of_le_of_nonneg (sum_le_sum (fun i hi => hb i (mem_range.mp hi)))
      (by unfold B; positivity)
  unfold R
  rw [sum_range_succ] at h ⊢
  linarith only [h]

lemma prefix_cap_num {r s l : ℕ} (hr : 2 ≤ r) (hs : s ≤ r+1) (hl : 2*(r+2) ≤ l) :
    R (3*r+1) l 1 s ≤ 56/55 * B (3*r+1) 1 s^l := by
  refine prefix_cap (by omega) (by norm_num : (0:ℝ) ≤ 3/5) ?_ ?_
  · have h : (s:ℝ) ≤ r+1 := by exact_mod_cast hs
    have h' : (2:ℝ) ≤ r := by exact_mod_cast hr
    push_cast; linarith
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 8 ≤ l by omega)).trans (by norm_num)

lemma odd_cap {k l : ℕ} (hk : 0 < k) (hl : 4*k ≤ l) :
    R (2*k+1) l 1 (2*k+1) ≤ 2*(56/55)*B (2*k+1) 1 k^l := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have aux : ((k:ℝ)/(k+2))^l ≤ 1/56 := by
    have hg : (3:ℝ) ≤ (1+2/(k:ℝ))^k := by
      have hb := one_add_mul_le_pow (a:=2/(k:ℝ)) (by linarith [show 0 < 2/(k:ℝ) by positivity]) k
      rw [mul_div_cancel₀ _ hk'.ne'] at hb
      linarith
    have hm : 56 ≤ (1+2/(k:ℝ))^l := calc
      (56:ℝ) ≤ 3^4 := by norm_num
      _ ≤ ((1+2/(k:ℝ))^k)^4 := pow_le_pow_left₀ (by norm_num) hg _
      _ ≤ (1+2/(k:ℝ))^l := by
        rw [←pow_mul,mul_comm k]
        apply pow_le_pow_right₀ _ hl
        linarith [show 0 < 2/(k:ℝ) by positivity]
    rw [show (k:ℝ)/(k+2)=(1+2/(k:ℝ))⁻¹ by field_simp,inv_pow,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 56) hm
  have h := prefix_cap (by omega : k ≤ 2*k+1) (by positivity : (0:ℝ) ≤ k/(k+2:ℝ))
    (by push_cast; field_simp; linarith) aux
  have he : R (2*k+1) l 1 (2*k+1) = 2*R (2*k+1) l 1 k := by
    rw [two_mul (R _ _ _ _)]
    unfold R
    rw [show 2*k+1+1=k+1+(k+1) by omega,sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [B, one_pow, mul_one]
    rw [show k+1+(k+1-1-i)=2*k+1-i by omega,Nat.choose_symm (by omega)]
  rw [he]; linarith only [h]

lemma central_term {s i : ℕ} (l : ℕ) (hi : i ≤ s) :
    B s 1 i^l ≤ R s l 1 s :=
  single_le_sum (f:= fun j => B s 1 j^l) (fun j _ => by unfold B; positivity)
    (mem_range.mpr (Nat.lt_add_one_of_le hi))

lemma tail_product {u v : ℝ} (_hu : 0 < u) (hv : 0 < v)
    (r l : ℕ) (hl : 2*(r+2) ≤ l)
    (hg : 4*v ≤ 9*((r:ℝ)+2)*(u-v)) :
    2*(56/55)^2*v^l < u^l := by
  have ht : 0 ≤ u/v-1 := by
    rw [sub_nonneg,le_div_iff₀ hv]
    have nn : (0:ℝ) < r+2 := by positivity
    by_contra! h
    nlinarith only [hg,hv,mul_neg_of_pos_of_neg nn (show u-v < 0 by linarith)]
  have h0 : (13:ℝ)/9 ≤ (u/v)^(r+2) := by
    have he := one_add_mul_le_pow (a:=u/v-1) (by linarith) (r+2)
    rw [show 1+(u/v-1)=u/v by ring] at he
    push_cast at he
    refine le_trans ?_ he
    field_simp
    linarith only [hg]
  have h : 2*(56/55:ℝ)^2 < (u/v)^l := calc
    _ < (13/9:ℝ)^2 := by norm_num
    _ ≤ ((u/v)^(r+2))^2 := pow_le_pow_left₀ (by norm_num) h0 _
    _ ≤ (u/v)^l := by
      rw [←pow_mul,mul_comm (r+2)]
      exact pow_le_pow_right₀ (by linarith) hl
  rwa [div_pow u v,lt_div_iff₀ (pow_pos hv l)] at h

lemma win_odd {r l s k : ℕ} (hr : 2 ≤ r) (hl : 2*(r+2) ≤ l)
    (hk : 0 < k) (hs : s ≤ r+1) (hk' : 2*k+1 ≤ r+1) (hs' : s/2 ≤ s)
    (hg : 4*(B (3*r+1) 1 s*B (2*k+1) 1 k) ≤
      9*((r:ℝ)+2)*(B (3*r+1) 1 (2*k+1)*B s 1 (s/2) - B (3*r+1) 1 s*B (2*k+1) 1 k)) :
    x (3*r+1) l 1 s < x (3*r+1) l 1 (2*k+1) := by
  change R (3*r+1) l 1 s/R s l 1 s < R (3*r+1) l 1 (2*k+1)/R (2*k+1) l 1 (2*k+1)
  rw [div_lt_div_iff₀ (rp _ _ _ one_pos) (rp _ _ _ one_pos)]
  have hl' : 4*k ≤ l := by omega
  have hU := mul_le_mul (prefix_cap_num hr hs hl) (odd_cap hk hl') (rp _ _ _ one_pos).le
    (by unfold B; positivity)
  have g := tail_product (mul_pos (bp one_pos (by omega : 2*k+1 ≤ 3*r+1)) (bp one_pos hs'))
    (mul_pos (bp one_pos (by omega : s ≤ 3*r+1)) (bp one_pos (by omega : k ≤ 2*k+1))) r l hl hg
  rw [mul_pow,mul_pow (B _ _ _)] at g
  have hL := mul_le_mul
    (show B (3*r+1) 1 (2*k+1)^l ≤ R (3*r+1) l 1 (2*k+1) from
      single_le_sum (f:=fun j => B (3*r+1) 1 j^l) (fun i _ => by unfold B; positivity) (by simp))
    (central_term l hs') (by unfold B; positivity) (rp _ _ _ one_pos).le
  linarith only [hU,g,hL]

lemma tail_ratio (r : ℕ) :
    B (3*r+1) 1 (r+1)*((r:ℝ)+1)=B (3*r+1) 1 r * (2*(r:ℝ)+1) := by
  rw [step (by omega : r ≤ 3*r+1)]; push_cast; ring

lemma center_ratio (r k : ℕ) (hk : k ≤ r) :
    B (r+1) 1 k*((r:ℝ)+1-k)=B r 1 k*((r:ℝ)+1) := by
  have h := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub (show k ≤ r+1 by omega)] at h
  simpa only [B,one_pow,mul_one] using h.symm

lemma even_tail (k l : ℕ) (hk : 0 < k) (hl : 2*(2*k+2) ≤ l) :
    x (3*(2*k)+1) l 1 (2*k) < x (3*(2*k)+1) l 1 (2*k+1) := by
  apply win_odd (by omega) hl hk (by omega) le_rfl (by omega)
  rw [show 2*k/2=k by omega]
  have hp := tail_ratio (2*k)
  have hc := center_ratio (2*k) k (by omega)
  push_cast at hp hc ⊢
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hgap : 4*(2*(k:ℝ)+1)^2 ≤ 9*(2*(k:ℝ)+2)*
      ((4*(k:ℝ)+1)*(k+1)-(2*k+1)^2) := by nlinarith
  let f := B (3*(2*k)+1) 1 (2*k)
  let g := B (2*k) 1 k
  have hf : 0 < f := bp one_pos (by omega)
  have hg : 0 < g := bp one_pos (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (2*(k:ℝ)+1)*(k+1) by positivity)
  have hh := mul_le_mul_of_nonneg_right hgap (mul_pos hf hg).le
  unfold f g at hh
  linear_combination hh + (9*(2*(k:ℝ)+2)+4)*(2*k+1)*B (3*(2*k)+1) 1 (2*k)*hc -
    9*(2*(k:ℝ)+2)*(k+1)*B (2*k) 1 k*hp

lemma odd_tail (k l : ℕ) (hk : 0 < k) (hl : 2*(2*k+1+2) ≤ l) :
    x (3*(2*k+1)+1) l 1 (2*k+1+1) < x (3*(2*k+1)+1) l 1 (2*k+1) := by
  apply win_odd (by omega) hl hk le_rfl (by omega) (by omega)
  rw [show (2*k+1+1)/2=k+1 by omega]
  have hp := tail_ratio (2*k+1)
  have hc : B (2*k+1+1) 1 (k+1) = 2*B (2*k+1) 1 k := by
    simp only [B, one_pow, mul_one]
    rw [Nat.choose_succ_succ',Nat.cast_add]
    rw [show (2*k+1).choose (k+1) = (2*k+1).choose k by
      rw [← Nat.choose_symm (by omega : k ≤ 2*k+1),show 2*k+1-k=k+1 by omega]]
    ring
  rw [hc]
  let f := B (3*(2*k+1)+1) 1 (2*k+1)
  let g := B (2*k+1) 1 k
  have hf : 0 < f := bp one_pos (by omega)
  have hg : 0 < g := bp one_pos (by omega)
  have hgap : 4*(2*(↑(2*k+1):ℝ)+1) ≤ 9*((↑(2*k+1):ℝ)+2) := by linarith [Nat.cast_nonneg (α:=ℝ) (2*k+1)]
  apply le_of_mul_le_mul_right _ (show 0 < (↑(2*k+1):ℝ)+1 by positivity)
  have hh := mul_le_mul_of_nonneg_right hgap (mul_pos hf hg).le
  unfold f g at hh
  linear_combination hh + (9*((↑(2*k+1):ℝ)+2)+4)*B (2*k+1) 1 k*hp

theorem tail_bound {r l : ℕ} (hr : 2 ≤ r) (h : x (3*r+1) l 1 r = x (3*r+1) l 1 (r+1)) :
    l < 2*(r+2) := by
  by_contra! hl
  rcases (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega) with he|ho
  · have he' := even_tail (r/2) l (by omega) (by omega)
    rw [← he] at he'
    exact he'.ne h
  · have ho' := odd_tail (r/2) l (by omega) (by omega)
    rw [← ho] at ho'
    exact ho'.ne' h
end GPPeak


namespace GPPeak
open Finset OMA.S_arxiv_2604_14639

-- Effective localization uses the second side of the moment estimate.
lemma prefix_floor {m r l : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 < l)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) :
    (t^l + 1/((r:ℝ)+1)) * R m l a r ≤ R m l a (r+1) := by
  let q := (r:ℝ)/(r+1)
  have hq : q*((r:ℝ)+1)=r := div_mul_cancel₀ _ (by positivity)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h (i : ℕ) (hi : i ∈ range r) :
      t^l * B m a i^l ≤ q * B m a (i+1)^l := by
    have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hi
    have him := (mem_range.mp hi).trans hrm
    have e' : t * B m a i ≤ q * B m a (i+1) := by
      apply le_of_mul_le_mul_right _ (mul_pos ha (sub_pos.mpr
        (show (i:ℝ) < m by exact_mod_cast him)))
      rw [mul_assoc t,← step him.le,mul_comm t,mul_comm q _ ,mul_assoc,
        mul_assoc (B m a (i+1))]
      apply mul_le_mul_of_nonneg_left _ (bp ha him).le
      have h0 : t * (i+1:ℝ) ≤ t*r := mul_le_mul_of_nonneg_left ir ht.le
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show (i:ℝ) ≤ r by linarith) ha.le) hq0
      linarith only [h0,h1,congrArg (fun s => q*s) e,congrArg (fun s => t*s) hq]
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg ht.le (bp ha him.le).le) e' l).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 hl.ne') (by unfold B; positivity)
  have hb : t^l * (∑ i ∈ range r, B m a i^l) ≤ q*R m l a r := by
    unfold R
    rw [sum_range_succ',mul_add,mul_sum,mul_sum]
    exact le_add_of_le_of_nonneg (sum_le_sum h) (by unfold B; positivity)
  have et : t*B m a r = B m a (r+1) := by
    apply mul_right_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
    rw [step hrm.le, mul_comm t,mul_assoc,e]
  rw [rs,← et,mul_pow,add_mul]
  have he : R m l a r = (∑ i ∈ range r, B m a i^l)+B m a r ^ l := sum_range_succ _ _
  have eq : q+1/((r:ℝ)+1) = 1 := by unfold q; field_simp
  linarith only [hb,congrArg (fun s => t^l*s) he,congrArg (fun s => s*R m l a r) eq]

lemma tie_bounds {m r l : ℕ} {a t c : ℝ} (ha : 5 ≤ a) (ht : a ≤ t)
    (hl : 3 ≤ l) (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ))
    (hc : 0 ≤ c) (hn : 3*(1+a)*a*(l:ℝ)^4 ≤ 32*c^2*((r:ℝ)+1))
    (tie : x m l a r = x m l a (r+1)) :
    t^l + 1/((r:ℝ)+1) ≤ (1+a)^l*(1-((l:ℝ)-1-c)/(2*((r:ℝ)+1))) ∧
    (1+a)^l*(1-((l:ℝ)-1+c)/(2*((r:ℝ)+1))) < t^l + l*3/((r:ℝ)+1) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := by omega
  have he : 3*(1+a)*a^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1) := by
    linarith only [mul_le_mul_of_nonneg_left hn ha0.le]
  constructor
  · have hD := reverse_D ha1 hc hl0 r he
    have hN := prefix_floor ha0 ht0 hl0 hrm e
    change R m l a r/R r l a r=R m l a (r+1)/R (r+1) l a (r+1) at tie
    rw [div_eq_div_iff (rp _ _ _ ha0).ne' (rp _ _ _ ha0).ne'] at tie
    apply le_of_mul_le_mul_right _ (mul_pos (rp m l r ha0) (rp r l r ha0))
    linarith only [mul_le_mul_of_nonneg_right hN (rp r l r ha0).le,
      mul_le_mul_of_nonneg_left hD (rp m l r ha0).le,tie]
  · have hs : (a-1)^2 ≤ a^2 := by nlinarith
    have hD := refined_D ha1 hc hl0 r (le_trans (by gcongr) he)
    have hm := Nat.cast_nonneg (α:=ℝ) r
    have h0 := mul_le_mul_of_nonneg_right ht hm
    have h1 := mul_le_mul_of_nonneg_right ha hm
    have hq : (r:ℝ) ≤ 1/2*(t*((r:ℝ)+1)+a) := by linarith
    have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
    have hN := growth_prefix ha0 ht0 hl0 hrm e (by norm_num : (0:ℝ) < 1/2) hq
      (by norm_num : (0:ℝ) < 3) (by
        linarith only [mul_le_mul_of_nonneg_right h2
          (show 0 ≤ t*((r:ℝ)+1)+a by positivity),ht,h0,ha,h1,hm])
    by_contra! h
    exact (compare_dn ha0 (hN.trans_le (mul_le_mul_of_nonneg_right h (rp _ _ _ ha0).le)) hD).ne' tie

lemma power_scaled (A : ℝ) (hA : 6 ≤ A) (l : ℕ) (hl : 3 ≤ l) :
    12*(l:ℝ)*A ≤ A^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    norm_num
    linarith only [mul_le_mul_of_nonneg_right
      (show (6:ℝ)^2 ≤ A^2 by gcongr) (show 0 ≤ A by linarith)]
  | succ k hk ih =>
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ,Nat.cast_succ]
    have p := mul_le_mul_of_nonneg_right ih (show 0 ≤ A by linarith)
    linarith only [p,mul_le_mul_of_nonneg_right hA (show 0 ≤ (k:ℝ)*A by
      apply mul_nonneg <;> linarith),mul_le_mul_of_nonneg_right hk' (show 0 ≤ A by linarith),hA]

lemma scale_compare {A t n δ c : ℝ} {l : ℕ} (hA : 6 ≤ A) (hn : 1 ≤ n)
    (hd : 0 ≤ δ) (hd' : δ ≤ A) (hl : 3 ≤ l) (he : t*n=A*n-δ)
    (lo : t^l+1/n ≤ A^l*(1-((l:ℝ)-1-c)/(2*n)))
    (hi : A^l*(1-((l:ℝ)-1+c)/(2*n)) < t^l+l*3/n) :
    ((l:ℝ)-1)*A+2*A/A^l ≤ 2*l*δ+A*c ∧
    2*l*δ < ((l:ℝ)-1)*A + A*c + (l:ℝ)^2*A/n + 1/2 := by
  have An : 0 < A := by linarith
  have nn : 0 < n := by linarith
  let y := δ/(A*n)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1/n := by unfold y; field_simp; linarith
  have hy2 : y ≤ 1 := hy1.trans (by rw [div_le_iff₀ nn]; linarith)
  have te : t = A*(1-y) := by unfold y; field_simp; linarith only [he]
  rw [te,mul_pow] at lo hi
  constructor
  · have pp := one_add_mul_le_pow (a:= -y) (by linarith) l
    rw [← sub_eq_add_neg] at pp
    have hh := (add_le_add_left (mul_le_mul_of_nonneg_left pp (pow_pos An l).le) _).trans lo
    unfold y at hh
    field_simp at hh ⊢
    linarith only [hh]
  · have h := quadratic l (2*y) (by positivity) (by linarith)
    have h' : (1-y)^l ≤ 1-l*y+(l:ℝ)^2/(2*n^2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero] at h
      have H := pow_le_pow_left₀ hy hy1 2
      rw [div_pow 1 n,one_pow] at H
      rw [show (l:ℝ)^2/(2*n^2) = (l:ℝ)^2/2*(1/n^2) by ring]
      linarith only [h,mul_le_mul_of_nonneg_left H (sq_nonneg (l:ℝ)),
        show 0 ≤ (l:ℝ)*y^2 by positivity]
    have hh := hi.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left h' (pow_pos An l).le) _)
    have hlA := power_scaled A hA l hl
    unfold y at hh
    field_simp at hh ⊢
    apply lt_of_mul_lt_mul_right _ (pow_pos An l).le
    linarith only [hh,mul_le_mul_of_nonneg_right hlA nn.le]

lemma threshold {A n d L : ℝ} (hA : 6 ≤ A) (hL : 3 ≤ L)
    (hd : 2 ≤ d) (hu : d ≤ 2*L*A) (hn : 1 ≤ n) (hg : A^4*L^4 ≤ n*d^2) :
    3*A*(A-1)*L^4 ≤ 32*(d/(2*A))^2*n ∧ L^2*A/n ≤ d/4 := by
  have A0 : 0 < A := by linarith
  have n0 : 0 < n := by linarith
  have l0 : 0 < L := by linarith
  constructor
  · field_simp
    linarith only [hg,show 0 ≤ n*d^2 by positivity, show 0 ≤ A^3*L^4 by positivity]
  · field_simp
    apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
    have h1 : 8 ≤ A^2*L := by
      have : (6:ℝ)^2*3 ≤ A^2*L := by gcongr
      linarith
    linarith only [hg,mul_le_mul_of_nonneg_left hu (show 0 ≤ L^2*A by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ A^2*L^3 by positivity)]

lemma real_limit {m r l : ℕ} {a δ : ℝ} (ha : 5 ≤ a) (hl : 3 ≤ l) (hrm : r < m)
    (hd : 0 ≤ δ) (hd' : δ ≤ a) (hr : a ≤ (r:ℝ)+1)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ)
    (tie : x m l a r = x m l a (r+1)) :
    let d := |2*(l:ℝ)*δ-(l-1:ℝ)*(1+a)|
    (2 ≤ d → ((r:ℝ)+1)*d^2 < (1+a)^4*(l:ℝ)^4) ∧
    (d=0 → (r:ℝ)+1 < (1+a)^(2*l+2)*(l:ℝ)^4) := by
  let A := 1+a
  let n := (r:ℝ)+1
  let t := a*(m-r:ℝ)/n
  let D := 2*(l:ℝ)*δ-((l:ℝ)-1)*A
  have hA : 6 ≤ A := by unfold A; linarith
  have A0 : 0 < A := by linarith
  have hn : 1 ≤ n := by unfold n; simp
  have hn0 : 0 < n := by linarith
  have hL : (3:ℝ) ≤ l := by exact_mod_cast hl
  have et : t*n = a*(m-r:ℝ) := div_mul_cancel₀ _ hn0.ne'
  have ht : a ≤ t := by
    apply le_of_mul_le_mul_right _ hn0
    rw [et,he]; unfold n; linarith
  have aux (c : ℝ) (hc : 0 ≤ c) (hc' : 3*A*(A-1)*(l:ℝ)^4 ≤ 32*c^2*n) :
      2*A/A^l-A*c ≤ D ∧ D < A*c+(l:ℝ)^2*A/n+1/2 := by
    rw [show A-1=a by unfold A; ring] at hc'
    obtain ⟨lo,hi⟩ := tie_bounds ha ht hl hrm et hc hc' tie
    obtain ⟨g,h⟩ := scale_compare hA hn hd (by unfold A; linarith) hl (et.trans he) lo hi
    unfold D
    constructor <;> linarith only [g,h]
  change (2 ≤ |D| → n*|D| ^2 < A^4*(l:ℝ)^4) ∧ (|D|=0 → n < A^(2*l+2)*(l:ℝ)^4)
  constructor
  · intro h
    by_contra! hx
    have hu : |D| ≤ 2*l*A := by
      have hδ : δ ≤ A := by unfold A; linarith
      unfold D
      rw [abs_le]
      constructor <;> nlinarith only [hL,hA,hd,hδ]
    obtain ⟨h₁,h₂⟩ := threshold hA hL h hu hn hx
    obtain ⟨g,g'⟩ := aux _ (by positivity) h₁
    have e : A*(|D|/(2*A))=|D|/2 := by field_simp
    have f : 0 < 2*A/A^l := by positivity
    rcases abs_choice D with eq|eq <;> linarith only [h,h₂,g,g',e,f,eq]
  · intro h
    by_contra! hx
    rw [abs_eq_zero] at h
    have hc : 3*A*(A-1)*(l:ℝ)^4 ≤ 32*(1/A^l)^2*n := by
      rw [pow_add,mul_comm 2 l,pow_mul] at hx
      field_simp
      linarith only [hx,show 0 ≤ n by positivity, show 0 ≤ A*(l:ℝ)^4*(A^l)^2 by positivity]
    have g := (aux _ (by positivity) hc).1
    rw [h] at g
    field_simp at g
    linarith

end GPPeak


namespace GPArith
open OMA.S_arxiv_2604_14639

lemma power_limit {a p r l : ℕ} (ha : 5 ≤ a) (hp : 3 ≤ p) (hpa : p ≤ a)
    (hl : 3 ≤ l) (hlr : l ≤ r) (hg : p^l ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)))
    (hN : r+1 < (1+a)^4*l^4) : l < 16*a := by
  by_contra! hh
  let b := l/16
  have hab : a ≤ b := by unfold b; omega
  have hlb : l+1 ≤ 16*(b+1) := by unfold b; omega
  have hb : 5 ≤ b := by omega
  have hba : (1+a)*l ≤ b^4 := by
    calc
      _ ≤ (1+b)*(16*(b+1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4*(b+1))^2 := by ring
      _ ≤ (b^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = b^4 := by ring
  have hgp := Nat.gcd_le_right l (show 0 < p-1 by omega)
  have hg0 := Nat.gcd_pos_of_pos_left (p-1) (show 0 < l by omega)
  have hL := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < l) (Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self r) hg0.ne'))) hg
  have hRb : r+1 < (b^4)^4 := by
    rw [← mul_pow] at hN
    exact hN.trans_le (Nat.pow_le_pow_left hba _)
  have h := calc
    p^l ≤ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := hL
    _ ≤ (r+1)*(r+1)^(p-1) := Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by omega) hgp))
    _ = (r+1)^p := by rw [←pow_succ', Nat.sub_add_cancel (by omega)]
    _ < ((b^4)^4)^p := Nat.pow_lt_pow_left hRb (by omega)
    _ = (b^p)^16 := by rw [←pow_mul,←pow_mul,←pow_mul]; ring
    _ ≤ (p^b)^16 := Nat.pow_le_pow_left (swap_powers hp (by omega)) _
    _ ≤ p^l := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by unfold b; omega)
  exact lt_irrefl _ h

lemma restrict_indices {a m r l p : ℕ} (ha : 5 ≤ a) (hp : 3 ≤ p) (hpa : p ≤ a)
    (hrm : r < m) (hl : 3 ≤ l) (hlr : l ≤ r) (har : a ≤ r)
    (hg : p^l ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)))
    (ho : Odd a) (he : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (tie : x m l a r = x m l a (r+1)) :
    let d := Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))
    l < 16*a ∧ ((2 ≤ d ∧ (r+1)*d^2 < (1+a)^4*l^4) ∨
      (2*l*((r+1)%a)=(l-1)*(1+a) ∧ l ∣ 1+a ∧ r+1 < (1+a)^(2*l+2)*l^4)) := by
  let δ := (r+1)%a
  have hδ : δ < a := Nat.mod_lt _ (by omega)
  have he' : (a:ℝ)*((m:ℝ)-r)=(1+(a:ℝ))*((r:ℝ)+1)-δ := by
    have h : (a:ℝ)*m+δ=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast he
    linarith
  have lim := GPPeak.real_limit (by exact_mod_cast ha : (5:ℝ) ≤ a) hl hrm
    (Nat.cast_nonneg δ) (by exact_mod_cast hδ.le) (by exact_mod_cast har.trans (Nat.le_succ r)) he' tie
  let u := 2*l*δ
  let v := (l-1)*(1+a)
  let d := Nat.dist u v
  have eu : (u:ℝ) = 2*l*(δ:ℝ) := by unfold u; push_cast; rfl
  have ev : (v:ℝ) = ((l:ℝ)-1)*(1+a:ℝ) := by
    unfold v; push_cast [Nat.cast_sub (show 1 ≤ l by omega)]; rfl
  have ed : (d:ℝ) = |(u:ℝ)-v| := by
    unfold d Nat.dist
    rcases le_total u v with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [eu,ev] at ed
  dsimp only at lim ⊢
  rw [← ed] at lim
  by_cases eq : u=v
  · have d0 : d=0 := by simp [d,eq,Nat.dist]
    have ln : l ∣ 1+a := by
      have e : 1+a+2*l*δ=l*(1+a) := by
        unfold u v at eq
        rw [eq,add_comm,← Nat.succ_mul,show (l-1).succ=l by omega]
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left l 2) δ)).mp (by rw [e]; exact dvd_mul_right _ _)
    have hle := Nat.le_of_dvd (by omega) ln
    exact ⟨by omega, Or.inr ⟨eq,ln,by exact_mod_cast lim.2 (by simp [d0])⟩⟩
  · have h2 : 2 ≤ d := by
      obtain ⟨k,hk⟩ := ho
      have e : v=2*((l-1)*(k+1)) := by unfold v; rw [hk]; ring
      have f : u=2*(l*δ) := by unfold u; ring
      unfold d Nat.dist
      omega
    have hd : (r+1)*d^2 < (1+a)^4*l^4 := by exact_mod_cast lim.1 (by exact_mod_cast h2)
    have hN : r+1 < (1+a)^4*l^4 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hd
    exact ⟨power_limit ha hp hpa hl hlr hg hN, Or.inl ⟨h2,hd⟩⟩

end GPArith


namespace GPArith
open OMA.S_arxiv_2604_14639 GPPeak

-- For cubes the first digit forces the weight to be 1 modulo 6.
lemma all_one {a : ℕ} (ha : 0 < a) (h : ∀ p : ℕ, p.Prime → p ∣ a → p%6=1) :
    a%6=1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h1 : a=1
    · simp [h1]
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k,rfl⟩ := hpa
    have hk : 0 < k := Nat.pos_of_mul_pos_left ha
    have hlt : k < p*k := by nlinarith [hp.two_le]
    rw [Nat.mul_mod,h p hp (dvd_mul_right p k),
      ih k hlt hk (fun q hq d => h q hq (dvd_mul_of_dvd_right d _))]

lemma cubic_residue {a r : ℕ} (ha : 0 < a) (hd : a^3 ∣ (r+1)^3-r^3) : a%6=1 := by
  apply all_one ha
  intro p hp hpa
  have h := (at_prime hp (by decide : 0 < 1) (by simpa using hpa) (by decide) hd).2.2.1
  have h1 := Nat.gcd_dvd_left 3 (p-1)
  have h2 := Nat.gcd_dvd_right 3 (p-1)
  have h3 := Nat.le_of_dvd (by decide : 0 < 3) h1
  have hn := hp.two_le
  have hg : Nat.gcd 3 (p-1)=3 := by
    rcases (show Nat.gcd 3 (p-1) = 2 ∨ Nat.gcd 3 (p-1)=3 by omega) with h|h
    · rw [h] at h1; contradiction
    · exact h
  rw [hg] at h2
  rcases hp.eq_two_or_odd with he|he <;> omega

lemma recast {a b c : ℤ} (h : a ∣ b) (e : c=b) : a ∣ c := by rwa [e]

lemma cubic_distance {a r : ℕ} (ha : 7 ≤ a) (hd : a^3 ∣ (r+1)^3-r^3) :
    let D := 6*(↑((r+1)%a):ℝ)-2*(1+(a:ℝ))
    4 ≤ |D| ∧ (13 ≤ a → 3*(a:ℝ) ≤ |D| ^2) := by
  let U := 3*(↑((r+1)%a):ℤ)-(1+(a:ℤ))
  have h : (a:ℤ) ∣ (↑(r+1):ℤ)^3-(r:ℤ)^3 := by
    have hv := (dvd_pow_self a (by decide : 3 ≠ 0)).trans hd
    have e := (Int.natCast_dvd_natCast.mpr hv)
    rw [Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_succ r) 3)] at e
    push_cast at e ⊢; exact e
  have hU : U ≡ 3*(↑(r+1):ℤ)-1 [ZMOD a] := by
    have hm := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (r+1) a)
    unfold U
    apply Int.modEq_iff_dvd.mpr
    refine recast (dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hm) (3:ℤ)) (dvd_refl (a:ℤ))) ?_
    ring
  have hd' : (a:ℤ) ∣ U^2-U+1 := by
    apply (((hU.pow 2).sub hU).add (Int.ModEq.refl 1)).dvd_iff.mpr
    refine recast (dvd_mul_of_dvd_right h (3:ℤ)) ?_
    push_cast; ring
  have hle := Int.le_of_dvd (by nlinarith [sq_nonneg (2*U-1)] : 0 < U^2-U+1) hd'
  have hA : (7:ℤ) ≤ a := by exact_mod_cast ha
  have g : (4:ℤ) ≤ |2*U| := by
    by_contra! hh
    rw [abs_lt] at hh
    nlinarith
  have hh : 13 ≤ a → (3:ℤ)*(a:ℤ) ≤ |2*U| ^2 := by
    intro h13
    rw [sq_abs]
    have hA' : (13:ℤ) ≤ a := by exact_mod_cast h13
    have h' : U ≤ -4 ∨ 2 ≤ U := by
      by_contra! hf
      have hm : U= -3 := by
        by_contra he
        have := (show -2 ≤ U by omega); nlinarith
      have : a=13 := by rw [hm] at hle; omega
      unfold U at hm
      omega
    rcases h' with ht|ht <;> nlinarith
  have he : 6*(↑((r+1)%a):ℝ)-2*(1+(a:ℝ)) = ↑(2*U) := by
    unfold U; generalize (r+1)%a=b; push_cast; ring
  dsimp only
  rw [he]
  exact ⟨by exact_mod_cast g,fun h => by exact_mod_cast hh h⟩

lemma cubic_cut {m r : ℕ} {a δ : ℝ} (ha : 7 ≤ a) (har : a ≤ r)
    (hrm : r < m) (hd : 0 ≤ δ) (hd' : δ ≤ a)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ)
    (tie : x m 3 a r=x m 3 a (r+1)) (hb : 4 ≤ |6*δ-2*(1+a)|) :
    ((r:ℝ)+1)*|6*δ-2*(1+a)| ^2 < 12*(1+a)^4 := by
  let A := 1+a
  let n := (r:ℝ)+1
  let t := a*(m-r:ℝ)/n
  let D := 6*δ-2*A
  let d := |D|
  have hA : 8 ≤ A := by unfold A; linarith
  have An : 0 < A := by linarith
  have hn : 1 ≤ n := by unfold n; simp
  have nn : 0 < n := by linarith
  have hh : 4 ≤ d := hb
  have hu : d ≤ 4*A := by
    unfold d D A; rw [abs_le]; constructor <;> linarith
  have et : t*n = a*(m-r:ℝ) := div_mul_cancel₀ _ nn.ne'
  have ht : a ≤ t := by
    apply le_of_mul_le_mul_right _ nn
    rw [et,he]; unfold n; linarith
  change n*d^2 < 12*A^4
  by_contra! hx
  let c := 4*d/(5*A)
  have hc : 0 ≤ c := by unfold c d; positivity
  have he' : 3*A*a*(↑(3:ℕ):ℝ)^4 ≤ 32*c^2*n := by
    unfold c
    rw [show a=A-1 by unfold A; ring]
    norm_num
    field_simp
    linarith only [hx,show 0 ≤ A^4 by positivity,show 0 ≤ A^3 by positivity]
  obtain ⟨lo,hi⟩ := tie_bounds (by linarith) ht (by decide) hrm et hc he' tie
  obtain ⟨g,h⟩ := scale_compare (by linarith : 6 ≤ A) hn hd (by unfold A; linarith)
    (by decide) (et.trans he) lo hi
  norm_num at g h
  have ec : A*c=4*d/5 := by unfold c; field_simp
  have hp : 0 < 2*A/A^3 := by positivity
  have hy : 9*A/n ≤ d/20 := by
    field_simp
    apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
    have hAA : (8:ℝ)^2 ≤ A^2 := by gcongr
    linarith only [hx,mul_le_mul_of_nonneg_right hu An.le,
      mul_le_mul_of_nonneg_right hAA (sq_nonneg A),sq_nonneg A]
  have eq : d=D ∨ d= -D := abs_choice D
  unfold D at eq
  rcases eq with e|e <;> linarith only [g,h,ec,hp,hy,e,hh]

lemma cubic_size {a r m : ℕ} (ha : 7 ≤ a) (har : a ≤ r) (hrm : r < m)
    (hd : a^3 ∣ (r+1)^3-r^3) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (tie : x m 3 a r=x m 3 a (r+1)) :
    (a=7 → r < 3100) ∧ (13 ≤ a → 2*(r+1) < 11*a^3) := by
  obtain ⟨h4,h⟩ := cubic_distance ha hd
  let δ := (r+1)%a
  let D := |6*(δ:ℝ)-2*(1+(a:ℝ))|
  have he : (a:ℝ)*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ := by
    have h : (a:ℝ)*m+δ=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast hs
    linarith
  have limit : ((r:ℝ)+1)*D^2 < 12*(1+(a:ℝ))^4 := cubic_cut
    (by exact_mod_cast ha) (by exact_mod_cast har) hrm (Nat.cast_nonneg δ)
    (by exact_mod_cast (Nat.mod_lt (r+1) (by omega : 0 < a)).le) he tie h4
  constructor
  · intro heq
    have he' : (a:ℝ)=7 := by exact_mod_cast heq
    rw [he'] at limit
    have hb : (4:ℝ)^2 ≤ D^2 := pow_le_pow_left₀ (by norm_num) h4 2
    have hl : (r:ℝ) < 3100 := by
      linarith only [limit,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (r:ℝ)+1)]
    exact_mod_cast hl
  · intro ha13
    have h13 : (13:ℝ) ≤ a := by exact_mod_cast ha13
    have h14 : (1+(a:ℝ))^4 ≤ (14/13*(a:ℝ))^4 := by gcongr; linarith
    have hD : 3*(a:ℝ) ≤ D^2 := h ha13
    have hl : 2*((r:ℝ)+1) < 11*(a:ℝ)^3 := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) a)
      linarith only [limit,h14,mul_le_mul_of_nonneg_right hD
        (by positivity : 0 ≤ (r:ℝ)+1),show 0 ≤ (a:ℝ)^4 by positivity]
    exact_mod_cast hl

end GPArith


namespace GPArith
private def cubetest (r : ℕ) : ℕ := 12*(3*r^2+3*r+1)+343*(3*r+2)
private def cv (v : ℕ) : ℕ := 6561*v^2+349-1863*v

theorem seven : ∀ r ∈ List.range 3100, 0 < cubetest r % (343^2) := by
  decide +kernel

-- Blocks keep the numerical part within a small memory footprint.
private def block3 (i : ℕ) : Bool :=
  (List.range 10).all fun j =>
    (List.range 1106).all fun v => cv v % ((6*(10*i+j)+13)^3) != 0

private lemma b3_0 : block3 0 = true := by decide +kernel
private lemma b3_1 : block3 1 = true := by decide +kernel
private lemma b3_2 : block3 2 = true := by decide +kernel
private lemma b3_3 : block3 3 = true := by decide +kernel
private lemma b3_4 : block3 4 = true := by decide +kernel
private lemma b3_5 : block3 5 = true := by decide +kernel
private lemma b3_6 : block3 6 = true := by decide +kernel
private lemma b3_7 : block3 7 = true := by decide +kernel
private lemma b3_8 : block3 8 = true := by decide +kernel
private lemma b3_9 : block3 9 = true := by decide +kernel
private lemma b3_10 : block3 10 = true := by decide +kernel
private lemma b3_11 : block3 11 = true := by decide +kernel
private lemma b3_12 : block3 12 = true := by decide +kernel
private lemma b3_13 : block3 13 = true := by decide +kernel
private lemma b3_14 : block3 14 = true := by decide +kernel
private lemma b3_15 : block3 15 = true := by decide +kernel
private lemma b3_16 : block3 16 = true := by decide +kernel
private lemma b3_17 : block3 17 = true := by decide +kernel
private lemma b3_18 : block3 18 = true := by decide +kernel
private lemma b3_19 : block3 19 = true := by decide +kernel
private lemma b3_20 : block3 20 = true := by decide +kernel
private lemma b3_21 : block3 21 = true := by decide +kernel
private lemma b3_22 : block3 22 = true := by decide +kernel
private lemma b3_23 : block3 23 = true := by decide +kernel
private lemma b3_24 : block3 24 = true := by decide +kernel
private lemma b3_25 : block3 25 = true := by decide +kernel
private lemma b3_26 : block3 26 = true := by decide +kernel
private lemma b3_27 : block3 27 = true := by decide +kernel
private lemma b3_28 : block3 28 = true := by decide +kernel
private lemma b3_29 : block3 29 = true := by decide +kernel
private lemma b3_30 : block3 30 = true := by decide +kernel
private lemma b3_31 : block3 31 = true := by decide +kernel
private lemma b3_32 : block3 32 = true := by decide +kernel
private lemma b3_33 : block3 33 = true := by decide +kernel

lemma cubetest1 (v : ℕ) (hv : v < 1106) (j : ℕ) (hj : j < 340) :
    (cv v % ((6*j+13)^3) != 0) = true := by
  have h (i : ℕ) (hi : i < 34) : block3 i = true := by
    interval_cases i
    · exact b3_0
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
    · exact b3_8
    · exact b3_9
    · exact b3_10
    · exact b3_11
    · exact b3_12
    · exact b3_13
    · exact b3_14
    · exact b3_15
    · exact b3_16
    · exact b3_17
    · exact b3_18
    · exact b3_19
    · exact b3_20
    · exact b3_21
    · exact b3_22
    · exact b3_23
    · exact b3_24
    · exact b3_25
    · exact b3_26
    · exact b3_27
    · exact b3_28
    · exact b3_29
    · exact b3_30
    · exact b3_31
    · exact b3_32
    · exact b3_33

  have t := h (j/10) (by omega)
  unfold block3 at t
  have a := List.all_eq_true.mp (List.all_eq_true.mp t (j%10) (List.mem_range.mpr (by omega)))
    v (List.mem_range.mpr hv)
  rw [show 10*(j/10)+j%10=j by omega] at a
  exact a

end GPArith


namespace GPArith
open Finset OMA.S_arxiv_2604_14639

lemma four_terms (j a : ℕ) (hj : 3 ≤ j) :
    S j 3 a j ≡ 1+a^3*(j^3+a^3*((j.choose 2)^3+a^3*(j.choose 3)^3))
      [MOD a^3*(a^3)^3] := by
  unfold S
  rw [show j+1=4+(j-3) by omega, sum_range_add]
  have h0 : ∑ i ∈ range 4, (j.choose i*a^i)^3 =
      1+a^3*(j^3+a^3*((j.choose 2)^3+a^3*(j.choose 3)^3)) := by
    norm_num [sum_range_succ]; ring
  rw [h0]
  apply Nat.ModEq.symm
  apply Nat.left_modEq_add_iff.mpr
  apply dvd_sum
  intro i _
  rw [show a^3*(a^3)^3=(a^4)^3 by ring]
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

lemma scaled_three (j : ℕ) (hj : 3 ≤ j) (q : ℤ) :
    216*((j:ℤ)^3+q*((j.choose 2:ℤ)^3+q*(j.choose 3:ℤ)^3)) =
    216*(j:ℤ)^3+27*q*((j:ℤ)*(j-1:ℤ))^3+q^2*((j:ℤ)*(j-1:ℤ)*(j-2:ℤ))^3 := by
  have g := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq j 1)
  have h := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq j 2)
  simp only [Nat.choose_one_right] at g
  push_cast [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_sub (show 2 ≤ j by omega)] at g h
  have e₂ : (j:ℤ)*(j-1:ℤ)=2*(j.choose 2:ℤ) := by linarith only [g]
  have e₃ : (j:ℤ)*(j-1:ℤ)*(j-2:ℤ)=6*(j.choose 3:ℤ) := by
    rw [e₂]; linarith only [h]
  rw [e₃,e₂]; ring

lemma third_cubic {r a v : ℕ} (ha : 0 < a) (hr : 3 ≤ r)
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*v) :
    let n := (r:ℤ)+1
    let q := (a:ℤ)^3
    q^3 ∣ 216*(n^3-(n-1)^3) + 27*q*((n*(n-1))^3-((n-1)*(n-2))^3)
      + q^2*((n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3) := by
  have h : S r 3 a r ≡ S (r+1) 3 a (r+1) [MOD a^3*(a^3)^3] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have hd := ((four_terms r a hr).symm.trans h).trans (four_terms (r+1) a (by omega))
  have hh := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero 3 ha.ne') (Nat.ModEq.add_left_cancel' 1 hd)))
  push_cast at hh
  have hh' := dvd_mul_of_dvd_right hh (216:ℤ)
  have g := scaled_three r hr ((a:ℤ)^3)
  have f := scaled_three (r+1) (by omega) ((a:ℤ)^3)
  push_cast at f
  dsimp only
  refine recast hh' ?_
  linear_combination g - f

-- Eliminate the higher powers of n from the second and third digits
-- by polynomial division by F = n^3 - (n-1)^3.
lemma cubic_elim (q n : ℤ) (h2 : IsCoprime q 2) (hf : q ∣ n^3-(n-1)^3)
    (hd : q^3 ∣ 216*(n^3-(n-1)^3) + 27*q*((n*(n-1))^3-((n-1)*(n-2))^3)
      + q^2*((n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3)) :
    q^3 ∣ 81*(12*(n^3-(n-1)^3)+q*(3*n-1))+q^2*(14-51*n) := by
  let F := n^3-(n-1)^3
  let G := (n*(n-1))^3-((n-1)*(n-2))^3
  let H := (n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3
  let L := 3*n^3-12*n^2+18*n-11
  let W := 536+2988*n-9978*n^2+12456*n^3-8028*n^4+2700*n^5-378*n^6
  have e : 3*G=2*(3*n-1+L*F) := by unfold G L F; ring
  have f : 36*H-81*L*G=8*(14-51*n)+W*F := by unfold H L G W F; ring
  change q^3 ∣ 216*F+27*q*G+q^2*H at hd
  have hF : q^3 ∣ q^2*F := by rw [show q^3=q^2*q by ring]; exact mul_dvd_mul_left _ hf
  have hh := dvd_add (dvd_sub (dvd_mul_of_dvd_right hd (3*(12-q*L))) (dvd_mul_of_dvd_right hF W))
    (dvd_mul_right (q^3) (3*L*H))
  apply (show IsCoprime (q^3) 8 from h2.pow (m:=3) (n:=3)).dvd_of_dvd_mul_left
  change q^3 ∣ 8*(81*(12*F+q*(3*n-1))+q^2*(14-51*n))
  refine recast hh ?_
  linear_combination -(324*q)*e - q^2*f

lemma cube_certificate {r a w : ℕ} (ha : 0 < a) (hr : 3 ≤ r) (ha6 : a%6=1)
    (hf : a^3 ∣ (r+1)^3-r^3)
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*w) :
    ∃ v : ℕ, 12*(3*r^2+3*r+1)+a^3*(3*r+2)=(a^3)^2*v ∧ a^3 ∣ cv v := by
  let q := (a:ℤ)^3
  let n := (r:ℤ)+1
  have q2 : IsCoprime q 2 :=
    (show IsCoprime (a:ℤ) 2 from ⟨1,-(↑(a/2):ℤ),by omega⟩).pow_left
  have q3 : IsCoprime q 3 :=
    (show IsCoprime (a:ℤ) 3 from ⟨1,-(↑(a/3):ℤ),by omega⟩).pow_left
  have hF : q ∣ n^3-(n-1)^3 := by
    have h := Int.natCast_dvd_natCast.mpr hf
    rw [Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_succ r) 3)] at h
    push_cast at h
    unfold n; rw [add_sub_cancel_right]; exact h
  have H := cubic_elim q n q2 hF (third_cubic ha hr he)
  have hs : q^2 ∣ 12*(n^3-(n-1)^3)+q*(3*n-1) := by
    apply (show IsCoprime (q^2) 81 from q3.pow (m:=2) (n:=4)).dvd_of_dvd_mul_left
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans H)
  have hN : (a^3)^2 ∣ 12*(3*r^2+3*r+1)+a^3*(3*r+2) := by
    rw [← Int.natCast_dvd_natCast]; push_cast
    unfold n q at hs
    refine recast hs ?_
    ring
  obtain ⟨v,hv⟩ := hN
  refine ⟨v,hv,?_⟩
  have e : 12*(n^3-(n-1)^3)+q*(3*n-1)=q^2*v := by
    have t := congrArg (fun x : ℕ => (x:ℤ)) hv
    push_cast at t
    unfold n q
    linear_combination t
  rw [e,show q^3=q^2*q by ring,mul_left_comm 81,← mul_add] at H
  have H' : q ∣ 81*(v:ℤ)+(14-51*n) := by
    obtain ⟨k,hk⟩ := H
    rw [mul_assoc] at hk
    exact ⟨k,mul_left_cancel₀ (show q^2 ≠ 0 by unfold q; positivity) hk⟩
  have hh := dvd_add (dvd_mul_of_dvd_right H' (81*(v:ℤ)+14+51*n-51))
    (dvd_mul_of_dvd_right hF 867)
  have vv : 1863*v ≤ 6561*v^2+349 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) v]
  unfold cv
  rw [← Int.natCast_dvd_natCast,Int.natCast_sub vv]
  push_cast
  refine recast hh ?_
  ring

end GPArith


namespace GPArith
open OMA.S_arxiv_2604_14639

lemma cube_check {a r v : ℕ} (ha : 13 ≤ a) (ha6 : a%6=1)
    (hn : 2*(r+1) < 11*a^3)
    (hv : 12*(3*r^2+3*r+1)+a^3*(3*r+2)=(a^3)^2*v)
    (hcv : a^3 ∣ cv v) : False := by
  have hl : v < 1106 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (a^3)^2)
    have h1 := Nat.pow_le_pow_left hn.le 2
    linarith only [hv,h1,Nat.mul_le_mul_left (a^3) hn.le,
      show 0 < a^3 by positivity,show 0 < (a^3)^2 by positivity,Nat.zero_le r]
  have hp : 0 < cv v := by
    unfold cv
    exact Nat.sub_pos_of_lt (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) v])
  have hi : a < 2053 := by
    by_contra! he
    have h := Nat.le_of_dvd hp hcv
    have hm := Nat.pow_le_pow_left (show v ≤ 1105 by omega) 2
    unfold cv at h
    have h2 := Nat.pow_le_pow_left he 3
    norm_num at h2 hm
    omega
  obtain ⟨j,hj,ej⟩ : ∃ j : ℕ, j < 340 ∧ a=6*j+13 := ⟨a/6-2,by omega,by omega⟩
  have test := cubetest1 v hl j hj
  rw [← ej,Nat.mod_eq_zero_of_dvd hcv] at test
  contradiction

theorem no_weight_cube {a m r v : ℕ} (ha : 5 ≤ a) (har : a ≤ r) (hrm : r < m)
    (hd : a^3 ∣ (r+1)^3-r^3) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*v)
    (tie : x m 3 a r=x m 3 a (r+1)) : False := by
  have ha6 := cubic_residue (by omega) hd
  obtain ⟨w,hw,hq⟩ := cube_certificate (by omega) (by omega) ha6 hd he
  have hb := cubic_size (by omega) har hrm hd hs tie
  rcases (show a=7 ∨ 13 ≤ a by omega) with h|h
  · subst a
    have h7 : 343^2 ∣ cubetest r := ⟨w,hw⟩
    exact (Nat.ne_of_gt (seven r (List.mem_range.mpr (hb.1 rfl)))) (Nat.mod_eq_zero_of_dvd h7)
  · exact cube_check h ha6 (hb.2 h) hw hq

end GPArith


namespace GPTheta
open Real Finset
noncomputable section

-- Compare the discrete Gaussian on any translated lattice with the
-- centered one. The error bound is needed only on the half lattice.
private def g (b x : ℝ) (j : ℤ) := exp (-b*((j:ℝ)-x)^2)
private def G (b x : ℝ) := ∑' j : ℤ, g b x j

lemma geom {b : ℝ} (hb : 0 < b) :
    HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|)) (1+2/(exp b-1)) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))
  have h' : HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|))
      ((1-exp (-b))⁻¹+(1-exp (-b))⁻¹-exp (-b*|(↑(0:ℤ):ℝ)|)) := by
    apply HasSum.of_nat_of_neg
    · simpa only [Int.cast_natCast,Nat.abs_cast, mul_comm, exp_nat_mul] using h
    · simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast,mul_comm,exp_nat_mul] using h
  have h1 : 1 < exp b := one_lt_exp_iff.mpr hb
  have h2 : 0 < exp b := exp_pos _
  convert h' using 1
  simp only [Int.cast_zero,abs_zero,mul_zero,exp_zero,exp_neg]
  have h₃ : 0 < exp b-1 := by linarith
  rw [show 1-(exp b)⁻¹=(exp b-1)/exp b by field_simp]
  field_simp
  ring

lemma sg {b : ℝ} (hb : 0 < b) (x : ℝ) : Summable (g b x) := by
  apply Summable.of_nonneg_of_le (fun i => (exp_pos _).le) _
    ((geom hb).summable.mul_left (exp (b*(|x|+1))))
  intro j
  rw [← exp_add,exp_le_exp]
  have he : |(j:ℝ)| ≤ |(j:ℝ)-x|+|x| := by
    linarith only [abs_sub_abs_le_abs_sub (j:ℝ) x]
  have h0 := sq_nonneg (|(j:ℝ)-x|-1/2)
  rw [sub_sq,sq_abs] at h0
  linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_nonneg hb.le h0,hb]

lemma upperG {b : ℝ} (hb : 0 < b) : G b 0 ≤ 1+2/(exp b-1) := by
  apply hasSum_le _ (sg hb 0).hasSum (geom hb)
  intro j
  have h : |(j:ℝ)| ≤ (j:ℝ)^2 := by
    have d : |j| ≤ j^2 := by
      rw [← sq_abs]
      rcases eq_or_ne j 0 with rfl|h
      · simp
      · nlinarith [show (1:ℤ) ≤ |j| from Int.add_one_le_of_lt (abs_pos.mpr h)]
    exact_mod_cast d
  unfold g
  rw [sub_zero,exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (by linarith)

lemma s_bounds {f : ℤ → ℂ} (hs : Summable f) (h0 : f 0=1) :
    2-(∑' j, ‖f j‖) ≤ ‖∑' j, f j‖ ∧ ‖∑' j, f j‖ ≤ ∑' j, ‖f j‖ := by
  refine ⟨?_,norm_tsum_le_tsum_norm hs.norm⟩
  let a (j : ℤ) : ℂ := if j=0 then 1 else 0
  have ha : HasSum a 1 := hasSum_ite_eq 0 1
  have ha' : HasSum (fun j => ‖a j‖) 1 := by
    apply (hasSum_ite_eq (0:ℤ) (1:ℝ)).congr_fun; intro i
    by_cases h : i=0 <;> simp [a,h]
  have he (i : ℤ) : ‖a i-f i‖=‖f i‖-‖a i‖ := by
    by_cases h : i=0 <;> simp [a,h,h0]
  have hh := norm_tsum_le_tsum_norm ((ha.summable.sub hs).norm)
  simp_rw [he] at hh
  rw [ha.summable.tsum_sub hs,ha.tsum_eq,hs.norm.tsum_sub ha'.summable,ha'.tsum_eq] at hh
  have hn := norm_sub_norm_le (1:ℂ) (∑' j, f j)
  rw [norm_one] at hn
  linarith

private def C (b : ℝ) := ‖1/((↑(π/b:ℝ):ℂ)^(1/2:ℂ))‖
private def F (b x : ℝ) (j : ℤ) := Complex.exp ((↑(-(π^2/b)*(j:ℝ)^2):ℂ) +
    ↑(2*π*x*(j:ℝ))*Complex.I)

lemma fourier {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ‖∑' j : ℤ, F b x j‖ = C b*G b x := by
  let a := π/b
  have ha : 0 < (a:ℂ).re := by rw [Complex.ofReal_re]; unfold a; positivity
  have H := Complex.tsum_exp_neg_quadratic ha (Complex.I*x)
  have e (j : ℤ) : F b x j = Complex.exp
      (-↑π*(a:ℂ)*(j:ℂ)^2+2*↑π*(Complex.I*x)*j) := by
    unfold F a; congr 1; push_cast; ring
  have e' (j : ℤ) : Complex.exp (-↑π/(a:ℂ)*((j:ℂ)+Complex.I*(Complex.I*x))^2) =
      ↑(g b x j) := by
    rw [← mul_assoc Complex.I,← sq,Complex.I_sq]
    unfold g a
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hB : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  simp_rw [← e,e'] at H
  rw [← Complex.ofReal_tsum] at H
  rw [H,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ∑' j : ℤ, g b x j from tsum_nonneg (fun i => (exp_pos _).le))]
  rfl

lemma fnorm (b x : ℝ) (j : ℤ) : ‖F b x j‖ = g (π^2/b) 0 j := by
  rw [F, Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simp [g]

lemma bounds {b : ℝ} (hb : 0 < b) (x : ℝ) :
    2-G (π^2/b) 0 ≤ C b*G b x ∧ C b*G b x ≤ G (π^2/b) 0 := by
  have hs : Summable (F b x) := by
    apply Summable.of_norm
    simp_rw [fnorm]
    exact sg (by positivity) 0
  have h := s_bounds hs (by simp [F])
  simp_rw [fnorm,fourier hb] at h
  exact h

lemma peak0 {b : ℝ} (hb : 0 < b) : C b*G b 0 = G (π^2/b) 0 := by
  have h (j : ℤ) : F b 0 j = (g (π^2/b) 0 j:ℂ) := by
    simp [F,g,Complex.ofReal_exp]
  rw [←fourier hb]
  simp_rw [h]
  rw [← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (tsum_nonneg (fun i => (exp_pos _).le))

lemma compareG {b c u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : (∃ i : ℤ, c=i) ∨ 4*u+3 ≤ exp (π^2/b)) (x : ℝ) :
    G b x ≤ exp (1/u)*G b c := by
  have hp : 0 < C b := by
    apply norm_pos_iff.mpr
    refine div_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ?_))
    exact_mod_cast (show π/b ≠ 0 by positivity)
  have h0 : 0 ≤ G b c := tsum_nonneg fun i => (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (1/u)) h0)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm (C b)]
  apply (bounds hb x).2.trans
  rcases hc with ⟨i,rfl⟩|he
  · have eq : G b i=G b 0 := by
      unfold G
      rw [← (Equiv.subRight i).tsum_eq (g b 0)]
      exact tsum_congr fun j => by simp [g]
    rw [eq,peak0 hb]
    exact le_mul_of_one_le_left (tsum_nonneg fun j => (exp_pos _).le)
      (by linarith [show 0 < 1/u by positivity])
  have e : 0 < exp (π^2/b)-1 := by linarith
  have h := upperG (by positivity : 0 < π^2/b)
  have k : (2*u+1)*(G (π^2/b) 0-1) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h)
      (show 0 ≤ 2*u+1 by positivity)).trans
    rw [←mul_div_assoc,div_le_iff₀ e]
    linarith
  have w := (bounds hb c).1
  field_simp
  linarith only [k,w,mul_le_mul_of_nonneg_left w hu.le]

lemma tilted {b : ℝ} (hb : 0 < b) (c z : ℝ) :
    HasSum (fun j : ℤ => g b c j * exp (z*((j:ℝ)-c)))
      (exp (z^2/(4*b))*G b (c+z/(2*b))) := by
  apply ((sg hb (c+z/(2*b))).hasSum.mul_left (exp (z^2/(4*b)))).congr_fun
  intro j
  unfold g
  rw [← exp_add,← exp_add]
  congr 1
  field_simp
  ring

lemma cosh_sum {b c u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : (∃ i : ℤ, c=i) ∨ 4*u+3 ≤ exp (π^2/b)) (z : ℝ) :
    ∃ w : ℝ, HasSum (fun j : ℤ => g b c j * cosh (z*((j:ℝ)-c))) w ∧
      w ≤ exp (z^2/(4*b)+1/u)*G b c := by
  have h := ((tilted hb c z).add (tilted hb c (-z))).div_const 2
  refine ⟨_,h.congr_fun ?_,?_⟩
  · intro j
    rw [cosh_eq]
    simp only [neg_mul]; ring
  · rw [exp_add,neg_sq,mul_assoc]
    have aux (x : ℝ) := mul_le_mul_of_nonneg_left (compareG hb hu hc x) (exp_pos (z^2/(4*b))).le
    linarith only [aux (c+z/(2*b)),aux (c+ -z/(2*b))]

end
end GPTheta


namespace GPTheta
open Real Finset GPPeak
noncomputable section

lemma double_factorial (l i : ℕ) :
    l.descFactorial (2*i) ≤ (l*(l-1))^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ',← mul_assoc]
    apply Nat.mul_le_mul _ ih
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

lemma even_sum (f : ℕ → ℝ) (h : ∀ i : ℕ, Odd i → f i=0) (l : ℕ) :
    ∑ i ∈ range (l+1), f i = ∑ i ∈ range (l/2+1), f (2*i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd (l+1) with ⟨k,hk⟩|ho
    · rw [show (l+1)/2=l/2+1 by omega,sum_range_succ _ (l/2+1),show 2*(l/2+1)=l+1 by omega]
    · rw [h _ ho,add_zero,show (l+1)/2=l/2 by obtain ⟨k,hk⟩ := ho; omega]

lemma tilt {l : ℕ} (hl : 1 ≤ l) {q : ℝ} (hq : q^2=(l:ℝ)*(l-1:ℝ)) (t : ℝ) :
    ((1+t)^l+(1-t)^l)/2 ≤ cosh (q*t) := by
  rw [add_comm (1:ℝ),sub_eq_add_neg,add_comm (1:ℝ),add_pow,add_pow,←sum_add_distrib,
    sum_div]
  refine le_trans ((even_sum _ ?_ _).le) ?_
  · intro i hi
    rw [hi.neg_pow]
    ring
  apply le_trans _ (sum_le_hasSum (range (l/2+1))
    (fun i _ => by rw [pow_mul]; positivity) (hasSum_cosh (q*t)))
  refine sum_le_sum fun i _ => ?_
  rw [show (-t)^(2*i)=t^(2*i) by rw [pow_mul,pow_mul,neg_sq]]
  have h := double_factorial l i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub hl] at hh
  rw [← hq,←pow_mul] at hh
  rw [le_div_iff₀ (by positivity),mul_pow]
  simp only [one_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t^(2*i) by rw [pow_mul]; positivity)]

lemma exp_step {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    exp (2*(x-y)/(x+y)) ≤ x/y := by
  have xp : 0 < x := by linarith
  have h := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hx) hy.le)
  rw [show 1+(x-y)/y=x/y by field_simp; ring] at h
  rw [← le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ h
  have hz : 0 ≤ (x-y)/y := div_nonneg (sub_nonneg.mpr hx) hy.le
  apply le_of_eq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

private def u (n i : ℕ) := (i:ℝ)-n/2
private def b (n l : ℕ) := 2*(l:ℝ)/(n+1)
private def W (n l i : ℕ) := (n.choose i:ℝ)^l
private def L (n i : ℕ) := (n.choose i:ℝ)*exp (2/((n:ℝ)+1)*(u n i)^2)

lemma L_down {n i : ℕ} (hi : n ≤ 2*i+1) (hn : i < n) :
    L n (i+1) ≤ L n i := by
  have h0 : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hn)
  have h1 : (n:ℝ) ≤ 2*i+1 := by exact_mod_cast hi
  have h := exp_step h0 (show (n:ℝ)-i ≤ i+1 by linarith)
  rw [show (i:ℝ)+1+((n:ℝ)-i)=n+1 by ring,
    show 2*((i:ℝ)+1-(n-i:ℝ))/((n:ℝ)+1)=
      2/((n:ℝ)+1)*(u n (i+1))^2-2/((n:ℝ)+1)*(u n i)^2 by
        unfold u; push_cast; ring,exp_sub] at h
  rw [div_le_div_iff₀ (exp_pos _) h0] at h
  have e := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hn.le] at e
  unfold L
  apply le_of_mul_le_mul_right _ h0
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n.choose (i+1))).trans_eq ?_
  rw [←mul_assoc,e]; ring

lemma L_symm {n i : ℕ} (h : i ≤ n) :
    L n (max i (n-i))=L n i ∧ u n (max i (n-i))=|u n i| := by
  have ha : (i:ℝ) ≤ n := by exact_mod_cast h
  rcases le_total i (n-i) with hi|hi
  · have e : 2*(i:ℝ) ≤ n := by exact_mod_cast (show 2*i ≤ n by omega)
    rw [max_eq_right hi]
    have he : u n (n-i)= -u n i := by unfold u; rw [Nat.cast_sub h]; ring
    constructor
    · unfold L; rw [Nat.choose_symm h,he,neg_sq]
    · rw [he,abs_of_nonpos (by unfold u; linarith)]
  · have e : (n:ℝ) ≤ 2*i := by exact_mod_cast (show n ≤ 2*i by omega)
    rw [max_eq_left hi]
    exact ⟨rfl,(abs_of_nonneg (show 0 ≤ u n i by unfold u; linarith)).symm⟩

lemma Likelihood {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : |u n i| ≤ |u n j|) :
    L n j ≤ L n i := by
  obtain ⟨fi,ei⟩ := L_symm hi
  obtain ⟨fj,ej⟩ := L_symm hj
  rw [←fi,←fj]
  rw [←ei,←ej] at h
  unfold u at h
  have hh : max i (n-i) ≤ max j (n-j) := by exact_mod_cast (sub_le_sub_iff_right _).mp h
  have aux {k m : ℕ} (h1 : k ≤ m) (hk : n ≤ 2*k+1) (hm : m ≤ n) : L n m ≤ L n k := by
    induction m,h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ m he ih => exact (L_down (by omega) (by omega)).trans (ih (by omega))
  exact aux hh (by omega) (by omega)

lemma ratio (n l i : ℕ) :
    W n l i / g (b n l) (n/2:ℝ) i = (L n i)^l := by
  simp only [g,W,L,b,u,Int.cast_natCast,mul_pow,div_eq_mul_inv,← exp_neg,← exp_nat_mul]
  congr 2
  ring

lemma pair {n i j : ℕ} (l : ℕ) (z : ℝ) (hi : i ≤ n) (hj : j ≤ n)
    (h : |u n i| ≤ |u n j|) :
    0 ≤ (W n l i*g (b n l) (n/2:ℝ) j-W n l j*g (b n l) (n/2:ℝ) i) *
      (cosh (z*u n j)-cosh (z*u n i)) := by
  apply mul_nonneg
  · rw [sub_nonneg,← div_le_div_iff₀ (by unfold g; positivity) (by unfold g; positivity),ratio,ratio]
    exact pow_le_pow_left₀ (by unfold L; positivity) (Likelihood hi hj h) l
  · rw [sub_nonneg,cosh_le_cosh,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma compare_finite (S : Finset ℕ) (w g f : ℕ → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (w i*g j-w j*g i)*(f j-f i)) :
    0 ≤ ∑ j ∈ S, g j*(f j*(∑ i ∈ S, w i) - ∑ i ∈ S, w i*f i) := by
  let A (i j : ℕ) := w i*g j*(f j-f i)
  have e : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (A i j+A j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    unfold A
    linarith only [h i hi j hj]
  simp only [sum_add_distrib] at e
  rw [sum_comm (f:=A)] at e
  have hh : 0 ≤ ∑ j ∈ S, ∑ i ∈ S, A i j := by linarith
  refine hh.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_sub,mul_sum,mul_sum,mul_sum]
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold A; ring

lemma dominate (n l : ℕ) (z : ℝ) {U : ℝ} (hl : 0 < l) (hu : 0 < U)
    (hc : (∃ i : ℤ, (n:ℝ)/2=i) ∨ 4*U+3 ≤ exp (π^2/b n l)) :
    ∑ i ∈ range (n+1), W n l i*cosh (z*u n i) ≤
      exp (z^2/(4*b n l)+1/U)*∑ i ∈ range (n+1), W n l i := by
  let c := (n:ℝ)/2
  let a := b n l
  let S := range (n+1)
  let w := W n l
  let f (i : ℤ) := cosh (z*((i:ℝ)-c))
  let V := ∑ i ∈ S, w i
  let Z := ∑ i ∈ S, w i*f i
  have ha : 0 < a := by unfold a b; positivity
  obtain ⟨v,tv,hv⟩ := cosh_sum ha hu hc z
  have ht := (tv.mul_right V).sub ((sg ha c).hasSum.mul_right Z)
  have h0 : 0 ≤ V := sum_nonneg (fun i _ => by unfold w W; positivity)
  have hG : 0 < G a c := (sg ha c).tsum_pos (fun j => (exp_pos _).le) 0 (exp_pos _)
  have hvz : 0 ≤ v*V-G a c*Z := by
    apply le_trans _ (sum_le_hasSum (S.image ((↑) : ℕ → ℤ)) _ ht)
    · rw [sum_image Nat.cast_injective.injOn]
      have he : ∀ i ∈ S, ∀ j ∈ S,
          0 ≤ (w i*g a c j-w j*g a c i)*(f j-f i) := by
        intro i hi j hj
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        simp only [f,Int.cast_natCast]
        rcases le_total |u n i| |u n j| with h|h
        · exact pair l z hi' hj' h
        · rw [← neg_sub (w j*g a c i),← neg_sub (cosh (z*((i:ℝ)-c))),neg_mul_neg]
          exact pair l z hj' hi' h
      refine (compare_finite S w (fun i => g a c i) (fun i => f i) he).trans_eq ?_
      apply sum_congr rfl
      intro j _
      change g a c j*(f j*V-Z)=g a c j*f j*V-g a c j*Z
      ring
    · intro j hj
      have alt : j<0 ∨ (n:ℤ)<j := by
        by_contra! h
        exact hj (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩)
      have hcc : c ≤ |(j:ℝ)-c| := by
        unfold c
        rw [le_abs]
        rcases alt with h|h
        · right; linarith only [show (j:ℝ) < 0 by exact_mod_cast h]
        · left; linarith only [show (n:ℝ) < j by exact_mod_cast h]
      have fj : Z ≤ f j * V := by
        unfold Z V
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have h1 : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
        rw [mul_comm (f j)]
        apply mul_le_mul_of_nonneg_left _ (by unfold w W; positivity)
        simp only [f,cosh_le_cosh,abs_mul,Int.cast_natCast]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine le_trans ?_ hcc
        rw [abs_le]
        unfold c
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
      change 0 ≤ g a c j*f j*V-g a c j*Z
      rw [mul_assoc,←mul_sub]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr fj)
  change Z ≤ exp (z^2/(4*a)+1/U)*V
  apply le_of_mul_le_mul_left _ hG
  linarith only [hvz,mul_le_mul_of_nonneg_right hv h0]

lemma tilt_sum (r l : ℕ) (hl : 0 < l) {q : ℝ} (hq : q^2=(l:ℝ)*(l-1:ℝ)) :
    2^l*R r l 1 r ≤ ∑ i ∈ range (r+2), W (r+1) l i *
      cosh ((2*q/((r:ℝ)+1))*u (r+1) i) := by
  let x (i : ℕ) := 2/((r:ℝ)+1)*u (r+1) i
  have h0 (i : ℕ) (hi : i ∈ range (r+2)) :
      W (r+1) l i*(1-x i)^l=2^l*(r.choose i:ℝ)^l := by
    have hi' : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_mul_succ_eq r i)
    push_cast [Nat.cast_sub hi'] at h
    unfold W x u
    rw [←mul_pow,←mul_pow,Nat.cast_succ]
    congr 1
    field_simp
    linarith only [h]
  have h1 : ∑ i ∈ range (r+2), W (r+1) l i*(1-x i)^l = 2^l*R r l 1 r := by
    rw [sum_congr rfl h0,← mul_sum,sum_range_succ]
    simp [R,B,zero_pow hl.ne']
  have h2 : ∑ i ∈ range (r+2), W (r+1) l i*(1+x i)^l = 2^l*R r l 1 r := by
    rw [← h1,← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show r+2-1-i=r+1-i by omega]
    have hx : x (r+1-i)= -x i := by unfold x u; rw [Nat.cast_sub hi']; push_cast; ring
    unfold W
    rw [hx,Nat.choose_symm hi',← sub_eq_add_neg]
  have H : (∑ i ∈ range (r+2), W (r+1) l i*((1+x i)^l+(1-x i)^l)/2) = 2^l*R r l 1 r := by
    simp only [← sum_div, mul_add, sum_add_distrib,h1,h2,add_self_div_two]
  rw [←H]
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc, show 2*q/((r:ℝ)+1)*u (r+1) i=q*x i by unfold x; ring]
  exact mul_le_mul_of_nonneg_left (tilt hl hq _) (by unfold W; positivity)

end
end GPTheta


namespace GPTheta
open Real Finset GPPeak OMA.S_arxiv_2604_14639

lemma spare {t : ℝ} (ht : 15/8 ≤ t) {l : ℕ} (hl : 12 ≤ l) :
    (l:ℝ)*(8/5)*64 ≤ t^l := by
  have h : (l:ℝ)*(8/5)*64 ≤ (15/8)^l := by
    induction l,hl using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,show (12:ℝ) ≤ i by exact_mod_cast hi]
  exact h.trans (pow_le_pow_left₀ (by norm_num) ht _)

lemma round_gap {n p U : ℝ} (hn : 8 ≤ n) (hp : 0 ≤ p)
    (h : (p ≤ n ∧ U=16*n) ∨ (4*p ≤ 5*n ∧ U=64*n)) :
    (p-1)*(n+1)/(2*n^2)+1/U+1/(64*n) ≤ p*(2/(4*n-1)) := by
  have h0 : 0 < n := by linarith
  have h1 : 0 < 4*n-1 := by linarith
  have k : (4*n+1)/(8*n^2) ≤ 2/(4*n-1) := by
    rw [div_le_div_iff₀ (by positivity) h1]; nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left k hp)
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> field_simp <;> linarith

lemma scale {n t U : ℝ} {l : ℕ} (hn : 8 ≤ n) (hl : 12 ≤ l)
    (ht : t*n=2*n-1) (h : ((l:ℝ) ≤ n ∧ U=16*n) ∨ (4*(l:ℝ) ≤ 5*n ∧ U=64*n)) :
    (t^l+l*(8/5)/n)*exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U) ≤ 2^l := by
  have nn : 0 < n := by linarith
  have h0 : 15/8 ≤ t := by apply le_of_mul_le_mul_right _ nn; linarith only [ht,hn]
  have tp : 0 < t := by linarith
  have hh : t*exp (2/(4*n-1)) ≤ 2 := by
    have hb := exp_step (show 0 < 2*n-1 by linarith) (by linarith : 2*n-1 ≤ 2*n)
    rw [show 2*(2*n-(2*n-1))/(2*n+(2*n-1))=2/(4*n-1) by ring] at hb
    apply (mul_le_mul_of_nonneg_left hb tp.le).trans
    rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith only [ht]
  have hN : t^l+l*(8/5)/n ≤ t^l*exp (1/(64*n)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (pow_pos tp l).le)
    field_simp
    linarith only [spare h0 hl]
  apply (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans
  have hg := round_gap hn (Nat.cast_nonneg l) h
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t*exp (2/(4*n-1))) hh l
  rw [mul_pow,←exp_nat_mul] at h'
  rw [mul_assoc,←exp_add]
  apply le_trans _ h'
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hg])) (pow_pos tp l).le

lemma lattice {n l : ℕ} (hl : 0 < l)
    (h : (64*n+3)^l ≤ 2^(7*(n+1))) :
    4*(16*(n:ℝ))+3 ≤ exp (π^2/b n l) := by
  have h1 : 7*log 2 ≤ π^2/2 := by
    linarith only [log_two_lt_d9,pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2]
  have hh : (4*(16*(n:ℝ))+3)^l ≤ (2:ℝ)^(7*(n+1)) := by
    rw [show 4*(16*(n:ℝ))=64*n by ring]
    exact_mod_cast h
  apply le_of_pow_le_pow_left₀ hl.ne' (exp_pos _).le
  refine hh.trans ?_
  rw [← exp_nat_mul,← Real.exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,exp_le_exp]
  unfold b
  push_cast
  field_simp
  linarith only [h1]

lemma comparison {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l) (U : ℝ)
    (hu : 0 < U) (hc : (∃ i : ℤ, ((r:ℝ)+1)/2=i) ∨ 4*U+3 ≤ exp (π^2/b (r+1) l))
    (h : ((l:ℝ) ≤ r+1 ∧ U=16*((r:ℝ)+1)) ∨
      (4*(l:ℝ) ≤ 5*((r:ℝ)+1) ∧ U=64*((r:ℝ)+1))) :
    x (3*r+1) l 1 (r+1) < x (3*r+1) l 1 r := by
  let n := (r:ℝ)+1
  let t := (2*n-1)/n
  let q := √((l:ℝ)*(l-1:ℝ))
  have hL : 12 ≤ (l:ℝ) := by exact_mod_cast hl
  have hn : 8 ≤ n := by unfold n; linarith [show (40:ℝ) ≤ r by exact_mod_cast hr]
  have hn0 : 0 < n := by linarith
  have et : t*n=2*n-1 := div_mul_cancel₀ _ hn0.ne'
  have ee : t*n=1*(↑(3*r+1)-r:ℝ) := by rw [et]; unfold n; push_cast; ring
  have hh : t*n=(1+1)*n-(1+1)/2 := by linarith only [et]
  have hN := mid_prefix le_rfl (by omega : r<3*r+1) (by omega : 4 ≤ l) ee hh (Or.inl rfl)
  rw [if_pos rfl] at hN
  have hl0 : 0 < l := by omega
  have eq : q^2=(l:ℝ)*(l-1:ℝ) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have d := (tilt_sum r l hl0 eq).trans (dominate (r+1) l (2*q/n) hl0 hu (by
    rw [Nat.cast_succ]; exact hc))
  have ep : (2*q/n)^2/(4*b (r+1) l)=((l:ℝ)-1)*(n+1)/(2*n^2) := by
    unfold b; rw [Nat.cast_succ]
    have h0 : 0 < (l:ℝ) := by positivity
    rw [div_pow,mul_pow,eq]
    unfold n
    field_simp
    ring
  rw [ep] at d
  let E := exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U)
  have d' : 2^l*R r l 1 r ≤ E * R (r+1) l 1 (r+1) := by
    simpa only [R,B,one_pow,mul_one,W,E] using d
  apply compare_dn one_pos hN
  apply le_of_mul_le_mul_left _ (show 0 < E from exp_pos _)
  linarith only [mul_le_mul_of_nonneg_right (scale hn hl et h) (rp r l r one_pos).le,
    show 2^l*R r l 1 r ≤ exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U) * R (r+1) l 1 (r+1) from d']

lemma log_window {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) :
    2^(7*(r+2)) < (64*(r+1)+3)^l := by
  by_contra! h
  have hlr : l ≤ r+1 := by
    have ht := Nat.pow_le_pow_left (show 2^10 ≤ 64*(r+1)+3 by omega) l
    rw [←pow_mul] at ht
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ht.trans h)
    omega
  have hl' : (l:ℝ) ≤ r+1 := by exact_mod_cast hlr
  have hh := lattice (n:=r+1) (by omega : 0 < l) h
  rw [Nat.cast_succ] at hh
  exact (comparison hr hl _ (by positivity : (0:ℝ) < 16*((r:ℝ)+1))
    (Or.inr hh) (Or.inl ⟨hl',rfl⟩)).ne' tie

end GPTheta


namespace GPTheta
open GPPeak OMA.S_arxiv_2604_14639 Real Finset

-- Away from the Gaussian regime it suffices to retain three terms.
lemma high_odd_cap {k l : ℕ} (hk : 0 < k) (hl : 5*(k+1) ≤ 2*l) :
    R (2*k+1) l 1 (2*k+1) ≤ 2*(56/55)*B (2*k+1) 1 k^l := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have e : exp (2/((k:ℝ)+1)) ≤ ((k:ℝ)+2)/k := by
    have e := exp_step hk' (by linarith : (k:ℝ) ≤ k+2)
    rwa [show 2*((k:ℝ)+2-k)/(k+2+k) = 2/((k:ℝ)+1) by field_simp; ring] at e
  have h5 : 56 ≤ exp (5:ℝ) := by
    rw [show (5:ℝ) = ↑(5:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (56:ℝ) ≤ 2.7^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have he : (56:ℝ) ≤ (((k:ℝ)+2)/k)^l := by
    refine h5.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) e _))
    rw [←exp_nat_mul,exp_le_exp,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [show 5*((k:ℝ)+1) ≤ 2*l by exact_mod_cast hl]
  have aux : ((k:ℝ)/(k+2))^l ≤ 1/56 := by
    rw [←inv_div,inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 56) he
  have h := prefix_cap (by omega : k ≤ 2*k+1) (by positivity : (0:ℝ) ≤ k/(k+2:ℝ))
    (by push_cast; field_simp; linarith) aux
  have hh : R (2*k+1) l 1 (2*k+1) = 2*R (2*k+1) l 1 k := by
    rw [two_mul (R _ _ _ _)]
    unfold R
    rw [show 2*k+1+1=k+1+(k+1) by omega,sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [B, one_pow, mul_one]
    rw [show k+1+(k+1-1-i)=2*k+1-i by omega,Nat.choose_symm (by omega)]
  rw [hh]; linarith only [h]

lemma three_mid (k l : ℕ) :
    B (2*k+2) 1 (k+1)^l+2*B (2*k+2) 1 k^l ≤ R (2*k+2) l 1 (2*k+2) := by
  let s : Finset ℕ := {k,k+1,k+2}
  have hs : s ⊆ range (2*k+2+1) := by
    intro i hi; simp [s] at hi; rw [mem_range]; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => B (2*k+2) 1 i^l) hs
    (fun i _ _ => by unfold B; positivity))
  have e : B (2*k+2) 1 (k+2)=B (2*k+2) 1 k := by
    unfold B
    rw [← Nat.choose_symm (show k ≤ 2*k+2 by omega),show 2*k+2-k=k+2 by omega]
    simp
  simp [s,e]
  ring_nf
  linarith

lemma three_est {k l : ℕ} {t : ℝ} (hk : 0 < k)
    (ht : t*(2*(k:ℝ)+2) = 2*(2*k+2)-1) (ht0 : 0 < t) :
    (1+2*((t/2)^l)^4)*(2*B (2*k+1) 1 k)^l ≤ R (2*k+2) l 1 (2*k+2) := by
  have e : B (2*k+2) 1 (k+1) = 2*B (2*k+1) 1 k := by
    simp only [B, one_pow, mul_one]
    rw [Nat.choose_succ_succ',Nat.cast_add]
    rw [show (2*k+1).choose (k+1) = (2*k+1).choose k by
      rw [← Nat.choose_symm (by omega : k ≤ 2*k+1),show 2*k+1-k=k+1 by omega]]
    ring
  have e' : (t/2)^4 * (2*B (2*k+1) 1 k) ≤ B (2*k+2) 1 k := by
    have hc := center_ratio (2*k+1) k (by omega)
    push_cast at hc
    have gap : (t/2)^4*((k:ℝ)+2) ≤ k+1 := by
      rw [show t=(2*(2*(k:ℝ)+2)-1)/(2*k+2) from (eq_div_iff (by positivity)).mpr ht]
      field_simp
      nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^3 by positivity]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+2 by positivity)
    linarith only [hc,mul_le_mul_of_nonneg_right gap (bp one_pos (show k ≤ 2*k+1 by omega)).le]
  refine le_trans ?_ (three_mid k l)
  rw [e,add_mul,one_mul]
  have hx := pow_le_pow_left₀ (show 0 ≤ (t/2)^4 * (2*B (2*k+1) 1 k) by unfold B; positivity) e' l
  rw [mul_pow,←pow_mul,mul_comm 4 l,pow_mul] at hx
  linarith only [hx]

lemma high_gap {n t : ℝ} {l : ℕ} (hn : 0 < n) (ht : t*n=2*n-1) (ht0 : 0 < t)
    (hl : 5*n ≤ 4*l) :
    2*(56/55)^2*(t/2)^l < 1+2*((t/2)^l)^4 := by
  have h0 : 20/11 ≤ exp (5/8) := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (exp_pos _).le
    rw [←exp_nat_mul,show ↑(8:ℕ)*(5/8:ℝ)=↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (20/11:ℝ)^8 ≤ 2.7^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have h : (t/2)^l ≤ 11/20 := by
    have ht' : t/2 ≤ exp (-(1/(2*n))) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp; linarith only [ht]
    apply (pow_le_pow_left₀ (by positivity) ht' l).trans
    rw [←exp_nat_mul,mul_neg,exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    refine le_trans (by norm_num : (11/20:ℝ)⁻¹ ≤ 20/11) (le_trans h0 ?_)
    rw [exp_le_exp,←mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hl]
  let y := (t/2)^l
  linarith only [h,sq_nonneg (y^2-(11/20)^2),sq_nonneg (y-11/20)]

lemma high_odd {k l : ℕ} (hk : 0 < k) (hl : 5*(2*k+2) ≤ 4*l) (hl' : 8 ≤ l) :
    x (3*(2*k+1)+1) l 1 (2*k+2) < x (3*(2*k+1)+1) l 1 (2*k+1) := by
  let m := 3*(2*k+1)+1
  let n := 2*(k:ℝ)+2
  let t := (2*n-1)/n
  have hn : 0 < n := by unfold n; positivity
  have et : t*n=2*n-1 := div_mul_cancel₀ _ hn.ne'
  have ht : 0 < t := pos_of_mul_pos_left (by rw [et]; unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k] : 0 < t*n) hn.le
  have hg := high_gap hn et ht (show 5*n ≤ 4*l by unfold n; exact_mod_cast hl)
  have eq : t*B m 1 (2*k+1) = B m 1 (2*k+2) := by
    have hp := tail_ratio (2*k+1)
    push_cast at hp
    apply mul_right_cancel₀ hn.ne'
    rw [mul_comm t,mul_assoc,et]
    unfold n m
    linarith only [hp]
  have hnum : R m l 1 (2*k+2) ≤ 56/55 * (t*B m 1 (2*k+1))^l := by
    rw [eq]
    refine prefix_cap (by unfold m; omega) (by norm_num : (0:ℝ) ≤ 3/5) ?_ ?_
    · unfold m; push_cast; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl').trans (by norm_num)
  have hden := high_odd_cap hk (by omega : 5*(k+1) ≤ 2*l)
  have hodd := mul_le_mul hnum hden (rp _ _ _ one_pos).le (by unfold B; positivity)
  have hr : B m 1 (2*k+1)^l ≤ R m l 1 (2*k+1) :=
    single_le_sum (f:=fun i => B m 1 i ^ l) (fun i _ => by unfold B; positivity) (by simp)
  have heven := mul_le_mul hr (three_est hk et ht (l:=l)) (by unfold B; positivity) (rp _ _ _ one_pos).le
  change R m l 1 (2*k+2)/R (2*k+2) l 1 (2*k+2) <
    R m l 1 (2*k+1)/R (2*k+1) l 1 (2*k+1)
  rw [div_lt_div_iff₀ (rp _ _ _ one_pos) (rp _ _ _ one_pos)]
  refine lt_of_le_of_lt hodd (lt_of_lt_of_le ?_ heven)
  have f := mul_lt_mul_of_pos_right hg
    (show 0 < B m 1 (2*k+1)^l * (2*B (2*k+1) 1 k)^l from
      mul_pos (pow_pos (bp one_pos (by unfold m; omega)) _)
        (pow_pos (mul_pos two_pos (bp one_pos (by omega))) _))
  simp only [div_pow t, mul_pow] at f ⊢
  rw [show 2*(56/55:ℝ)^2*(t^l/2^l)*(B m 1 (2*k+1)^l*(2^l*B (2*k+1) 1 k^l)) =
        2*(56/55:ℝ)^2*t^l*B m 1 (2*k+1)^l*B (2*k+1) 1 k^l by field_simp] at f
  linarith only [f]

theorem r_even {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) : Even r := by
  by_contra he
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp he
  by_cases hc : 4*l ≤ 5*(r+1)
  · have g := comparison hr hl _ (by positivity : (0:ℝ) < 64*((r:ℝ)+1))
      (Or.inl ⟨↑(k+1),by push_cast; rw [hk]; push_cast; ring⟩)
      (Or.inr ⟨by exact_mod_cast hc,rfl⟩)
    exact g.ne' tie
  · subst r
    exact (high_odd (k:=k) (l:=l) (by omega) (by omega) (by omega)).ne' tie

end GPTheta


namespace GPUnit
-- The finite interval is verified by the kernel, in short blocks.
private abbrev run (k l : ℕ) :=
  let d := ((List.range (k+1)).map fun i => (k.choose i)^l).sum
  let e := ((List.range (k+2)).map fun i => ((k+1).choose i)^l).sum
  0 < (((3*k+1).choose (k+1))^l * d) % (e-d)
private abbrev rows (j : ℕ) := ∀ i ∈ List.range 4, ∀ l ∈ List.range 82,
  2 ≤ 4*j+i → 4 ≤ l → l < 2*(4*j+i+2) → run (4*j+i) l
private lemma ub0 : rows 0 := by decide +kernel
private lemma ub1 : rows 1 := by decide +kernel
private lemma ub2 : rows 2 := by decide +kernel
private lemma ub3 : rows 3 := by decide +kernel
private lemma ub4 : rows 4 := by decide +kernel
private lemma ub5 : rows 5 := by decide +kernel
private lemma ub6 : rows 6 := by decide +kernel
private lemma ub7 : rows 7 := by decide +kernel
private lemma ub8 : rows 8 := by decide +kernel
private lemma ub9 : rows 9 := by decide +kernel

lemma initial {k l : ℕ} (hk : 2 ≤ k) (hk' : k < 40) (hl : 4 ≤ l) (hl' : l < 2*(k+2)) :
    let d := ∑ i ∈ Finset.range (k+1), k.choose i ^ l
    let e := ∑ i ∈ Finset.range (k+2), (k+1).choose i ^ l
    0 < (((3*k+1).choose (k+1))^l * d) % (e-d) := by
  have h (j : ℕ) (hj : j < 10) : rows j := by
    interval_cases j
    · exact ub0
    · exact ub1
    · exact ub2
    · exact ub3
    · exact ub4
    · exact ub5
    · exact ub6
    · exact ub7
    · exact ub8
    · exact ub9
  have hf := h (k/4) (by omega) (k%4) (List.mem_range.mpr (by omega)) l
    (List.mem_range.mpr (by omega)) (by omega) hl (by omega)
  rw [show 4*(k/4)+k%4=k by omega] at hf
  unfold run at hf
  simpa only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] using hf

-- Only five even rows from 40 to 123 pass the first ternary test.
private abbrev testRow (r : ℕ) := r%2=0 →
    ((List.range (r+1)).map fun i => (3*r+1).choose i).sum ≡
      (3*r+1).choose (r+1) [MOD 3] →
    ∀ l ∈ List.range (2*(r+2)), 12 ≤ l → l%2=1 → run r l

private lemma late1 : ∀ r ∈ List.range 80, 40 ≤ r → testRow r := by decide +kernel
private lemma late2 : ∀ r ∈ List.range 124, 80 ≤ r → testRow r := by decide +kernel

lemma low_index {r l : ℕ} (hr : 40 ≤ r) (par : Even r) (hl12 : 12 ≤ l) (odd : Odd l)
    (hl : l < 2*(r+2))
    (h : (∑ i ∈ Finset.range (r+1), (3*r+1).choose i) ≡ (3*r+1).choose (r+1) [MOD 3])
    (dv : ((∑ i ∈ Finset.range (r+2), (r+1).choose i ^ l) -
      (∑ i ∈ Finset.range (r+1), r.choose i ^ l)) ∣
      ((3*r+1).choose (r+1))^l * (∑ i ∈ Finset.range (r+1), r.choose i ^ l)) : 124 ≤ r := by
  by_contra! hs
  have test : testRow r := by
    by_cases h80 : r < 80
    · exact late1 r (List.mem_range.mpr h80) hr
    exact late2 r (List.mem_range.mpr hs) (by omega)
  have g := test (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp par))
    (by simpa only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] using h)
    l (List.mem_range.mpr hl) hl12 (Nat.odd_iff.mp odd)
  unfold run at g
  simp only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at g
  exact (Nat.ne_of_gt g) (Nat.mod_eq_zero_of_dvd dv)

lemma low_exponent {r l : ℕ} (hr : 124 ≤ r)
    (h : 2^(7*(r+2)) < (64*(r+1)+3)^l) : 69 ≤ l := by
  have cap : (64*(r+1)+3)^68 ≤ 2^(7*(r+2)) := by
    clear h
    induction r,hr using Nat.le_induction with
    | base => decide +kernel
    | succ r hr ih =>
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^68 by positivity)
      calc
        _ = (100*(64*(r+1+1)+3))^68 := (mul_pow _ _ _).symm
        _ ≤ (101*(64*(r+1)+3))^68 := Nat.pow_le_pow_left (by omega) _
        _ = 101^68*(64*(r+1)+3)^68 := mul_pow _ _ _
        _ ≤ (100^68*2^7)*2^(7*(r+2)) := Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [mul_assoc,←pow_add,show 7+7*(r+2)=7*(r+1+2) by omega]
  by_contra! hh
  exact h.not_ge ((Nat.pow_le_pow_right (by omega : 0 < 64*(r+1)+3) (by omega : l ≤ 68)).trans cap)

end GPUnit


namespace GPBits
open Finset

-- Dyadic block argument after @MonMothma1ABY, note 3201198.
-- Vandermonde provides the two successive powers of 2 needed in the
-- mixed difference, without dividing any even binomial coefficient.

lemma bump {h t a i : ℕ} (ha : 2^h ∣ a) (hi : 0 < i) (hit : i < 2^t) :
    2^(h+1-t) ∣ a.choose i := by
  by_cases hn : a.choose i=0
  · rw [hn]; exact dvd_zero _
  have ai : i ≤ a := le_of_not_gt (fun e => hn (Nat.choose_eq_zero_of_lt e))
  have hd : 2^h ∣ a.choose i*i := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left ha _
  have h₁ := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (mul_ne_zero hn hi.ne')).mp hd
  rw [padicValNat.mul hn hi.ne'] at h₁
  have h₂ : padicValNat 2 i < t := by
    by_contra! e
    exact hit.not_ge (Nat.le_of_dvd hi ((Nat.pow_dvd_iff_le_padicValNat (by decide) hi.ne').mpr e))
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) hn).mpr (by omega)

lemma slide {a i w : ℕ} (hi : 0 < i) (h : ∀ j, 0 < j → j < i → w ∣ a.choose j) (z : ℕ) :
    (a+z).choose i ≡ a.choose i+z.choose i [MOD w] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => a.choose u * z.choose v),sum_range_succ,sum_range_succ']
  simp only [Nat.sub_self,Nat.choose_zero_right,one_mul,mul_one,Nat.sub_zero]
  rw [add_comm (a.choose _),add_assoc]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_left (h _ (by omega) (by have := mem_range.mp hj; omega)) _

lemma small {t a i : ℕ} (ha : 2^t ∣ a) (hi : i < 2^t) (z : ℕ) :
    (a+z).choose i ≡ z.choose i [MOD 2] := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · simp [Nat.ModEq]
  have g {j : ℕ} (h' : 0 < j) (l : j < 2^t) : 2 ∣ a.choose j := by
    simpa using bump ha h' l
  exact (slide h (fun _ hj j => g hj (j.trans hi)) z).trans
    (Nat.add_modEq_right_iff.mpr (g h hi))

lemma cut (m a i : ℕ) :
    m.choose (a+i)*(a+i).choose i=m.choose a*(m-a).choose i := by
  have h := Nat.choose_mul (n:=m) (Nat.le_add_right a i)
  rw [Nat.add_sub_cancel_left,← Nat.choose_symm (Nat.le_add_right a i),Nat.add_sub_cancel_left] at h
  exact h

lemma low {t x i : ℕ} (m : ℕ) (hx : 2^t ∣ x) (hi : i < 2^t) :
    m.choose (x+i) ≡ m.choose x*m.choose i [MOD 2] := by
  by_cases hm : x ≤ m
  · have f := (small hx hi i).mul_left (m.choose (x+i))
    rw [cut,Nat.choose_self,mul_one] at f
    have e := small hx hi (m-x)
    rw [Nat.add_sub_of_le hm] at e
    exact f.symm.trans (e.symm.mul_left _)
  rw [Nat.choose_eq_zero_of_lt (by omega : m < x+i),Nat.choose_eq_zero_of_lt (by omega : m < x)]
  simp [Nat.ModEq]

lemma mix_core {x y X Y a b c d M z : ℕ}
    (ef : X*a=x*b) (eg : Y*c=y*d)
    (ea : c ≡ z+a [MOD 2*M]) (eb : b ≡ z+d [MOD 2*M])
    (eh : M ∣ z) (eo : Odd (x*Y)) (eo' : Odd (x*y))
    (hw : (2*M).Coprime a) : x*Y ≡ y*X [MOD 2*M] := by
  have u : x*Y*(z+a) ≡ x*y*d [MOD 2*M] := calc
    _ ≡ x*Y*c [MOD 2*M] := ea.symm.mul_left _
    _ = _ := by rw [mul_assoc x,eg,mul_assoc]
  have v : y*X*a ≡ x*y*(z+d) [MOD 2*M] := calc
    _ = x*y*b := by rw [mul_assoc y,ef]; ring
    _ ≡ _ [MOD 2*M] := eb.mul_left _
  have w : 2*M ∣ (x*Y+x*y)*z := mul_dvd_mul ((even_iff_two_dvd.mp (eo.add_odd eo'))) eh
  rw [mul_add] at u v
  have e := u.trans (show x*y*d ≡ x*y*z+x*y*d+x*Y*z [MOD 2*M] by
    rw [show x*y*z+x*y*d+x*Y*z=x*y*d+(x*Y+x*y)*z by ring]
    exact Nat.left_modEq_add_iff.mpr w)
  apply Nat.ModEq.cancel_right_of_coprime hw
  rw [add_comm (x*Y*z)] at e
  exact Nat.ModEq.add_right_cancel' _ (e.trans (v.symm.add_right _))

lemma even_power {a b k l : ℕ} (h : a ≡ b [MOD 2^k]) (ha : Odd a) (hb : Odd b)
    (hl : Even l) : a^l ≡ b^l [MOD 2^(k+1)] := by
  obtain ⟨s,rfl⟩ := hl
  have h₂ : a^2 ≡ b^2 [MOD 2^(k+1)] := by
    have eq := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
    have ev : (2:ℤ) ∣ (b:ℤ)+a := by exact_mod_cast (even_iff_two_dvd.mp (hb.add_odd ha))
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
    rw [sq_sub_sq, mul_comm ((b:ℤ)+a)]
    rw [Nat.cast_pow] at eq
    exact mul_dvd_mul eq ev
  rw [←two_mul,pow_mul,pow_mul]
  exact h₂.pow _

lemma mixed {m l x t H : ℕ} (h : t < H) (hl : Even l) (hx : 2^(t+1) ∣ x)
    (h0 : Odd (m.choose x)) (h1 : Odd (m.choose (x+2^H)))
    (h2 : Odd (m.choose (x+2^H+2^t))) :
    (m.choose x)^l * (m.choose (x+2^H+2^t))^l ≡
      (m.choose (x+2^H))^l * (m.choose (x+2^t))^l [MOD 2^(H-t+2)] := by
  let T := 2^t
  let V := 2^H
  let M := 2^(H-t)
  have hV : 2^H ∣ V := dvd_refl _
  have ht : 0 < T := by unfold T; positivity
  have ht' : T < 2^(t+1) := by unfold T; rw [pow_succ]; omega
  have p : M ∣ V.choose T := by simpa [M] using bump hV ht ht'
  have step (k : ℕ) : (V+k).choose T ≡ V.choose T+k.choose T [MOD 2*M] := by
    refine slide ht (fun i hi hit => ?_) k
    rw [show 2*M=2^(H+1-t) by unfold M; rw [← pow_succ']; congr 1; omega]
    exact bump hV hi hit
  have hm : x+V ≤ m := le_of_not_gt (fun e => by rw [Nat.choose_eq_zero_of_lt e] at h1; simp at h1)
  have e := step (x+T)
  rw [show V+(x+T)=x+V+T by omega] at e
  have e' := step (m-(x+V))
  rw [show V+(m-(x+V))=m-x by omega] at e'
  have ho : Odd ((x+T).choose T) := by
    have g := small hx ht' T
    rw [Nat.choose_self] at g
    exact Nat.odd_iff.mpr g
  have hc : (2*M).Coprime ((x+T).choose T) := by
    rw [show 2*M=2^(H-t+1) by unfold M; rw [pow_succ']]
    exact (Nat.coprime_two_left.mpr ho).pow_left _
  have r := mix_core (cut m x T) (cut m (x+V) T) e e' p (h0.mul h2) (h0.mul h1) hc
  rw [show 2*M=2^(H-t+1) by unfold M; rw [pow_succ']] at r
  have o := r.of_dvd (dvd_pow_self 2 (by omega))
  have h3 := Nat.odd_iff.mpr (o.symm.trans (show _ ≡ 1 [MOD 2] from Nat.odd_iff.mp (h0.mul h2)))
  rw [←mul_pow,←mul_pow]
  exact even_power r (h0.mul h2) h3 hl

end GPBits


namespace GPBits
open Finset

private def row (m l x n : ℕ) := ∑ i ∈ range n, (m.choose (x+i))^l
private def d (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => d m t + (m.choose (2^t))%2

lemma dim (m t : ℕ) : d m t ≤ t := by
  induction t with
  | zero => simp [d]
  | succ t ih => rw [d]; omega

lemma split_row (m l x k n : ℕ) :
    row m l x (k+n) = row m l x k + row m l (x+k) n := by
  simp only [row,sum_range_add,add_assoc]

lemma bit {x t m : ℕ} (hx : 2^(t+1) ∣ x) (ho : Odd (m.choose x)) :
    m.choose (x+2^t)%2=m.choose (2^t)%2 := by
  have e : 2^t < (2:ℕ)^(t+1) := by rw [pow_succ]; omega
  have u := low m hx e
  exact u.trans (by simpa only [one_mul] using
    (show m.choose x ≡ 1 [MOD 2] from Nat.odd_iff.mp ho).mul_right (m.choose (2^t)))

lemma off {m t x l n : ℕ} (hx : 2^t ∣ x) (he : m.choose x%2=0) (hn : n ≤ 2^t) :
    row m l x n ≡ 0 [MOD 2^l] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  refine dvd_sum fun i hi => pow_dvd_pow_of_dvd ?_ l
  have e := low m hx ((mem_range.mp hi).trans_le hn)
  unfold Nat.ModEq at e
  exact Nat.dvd_of_mod_eq_zero (e.trans (by rw [Nat.mul_mod,he,zero_mul,Nat.zero_mod]))

lemma scaled {x y z u v : ℕ} (h : x ≡ y [MOD 2^u]) (hz : 2^v ∣ z) :
    x*z ≡ y*z [MOD 2^(u+v)] := by
  obtain ⟨k,rfl⟩ := hz
  rw [←mul_assoc,←mul_assoc,pow_add]
  exact (h.mul_right' _).mul_right _

lemma patch {F G f g X Y M u v : ℕ} (hm : M=u+v)
    (h : f*Y ≡ g*X [MOD 2^M]) (k : F*g ≡ G*f [MOD 2^u])
    (hx : 2^v ∣ X) (ho : Odd f) :
    F*Y ≡ G*X [MOD 2^M] := by
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left M)
  calc
    _ = F*(f*Y) := by ring
    _ ≡ F*(g*X) [MOD 2^M] := h.mul_left _
    _ ≡ G*f*X [MOD 2^M] := by rw [←mul_assoc,hm]; exact scaled k hx
    _ = _ := by ring

-- The high bit at H is compared uniformly on every aligned low block.
lemma across {m l H : ℕ} (hl : Even l) (hlH : H+2 ≤ l) (t : ℕ) (ht : t ≤ H)
    (hd : ∀ i < t, ∀ x : ℕ, 2^i ∣ x → Odd (m.choose x) → 2^(d m i) ∣ row m l x (2^i))
    {x : ℕ} (hx : 2^t ∣ x) (fx : Odd (m.choose x)) (fy : Odd (m.choose (x+2^H))) :
    (m.choose x)^l * row m l (x+2^H) (2^t) ≡
      (m.choose (x+2^H))^l * row m l x (2^t) [MOD 2^(H+2-t+d m t)] := by
  induction t generalizing x with
  | zero => simp [row,mul_comm,Nat.ModEq]
  | succ t ih =>
    have ih' {z : ℕ} := @ih (by omega) (fun i hi => hd i (by omega)) z
    have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
    have hy := dvd_add hx (pow_dvd_pow 2 ht)
    have hy' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hy
    have hX := dvd_add hx' (dvd_refl (2^t))
    have hY := dvd_add hy' (dvd_refl (2^t))
    have hm : H+2-(t+1)+d m (t+1) ≤ H+2-t+d m t := by rw [d]; omega
    have h1 := (ih' hx' fx fy).of_dvd (pow_dvd_pow 2 hm)
    have bx := bit hx fx
    have by' := bit hy fy
    rw [pow_succ 2 t,mul_two,split_row,split_row,mul_add,mul_add]
    refine h1.add ?_
    rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
    · have hM : H+2-(t+1)+d m (t+1) ≤ l := by have := dim m t; omega
      have u := (off (l:=l) hX (bx.trans b) le_rfl).of_dvd (pow_dvd_pow 2 hM)
      have v := (off (l:=l) hY (by'.trans b) le_rfl).of_dvd (pow_dvd_pow 2 hM)
      exact (v.mul_left _).trans (by simpa only [mul_zero] using (u.symm.mul_left ((m.choose (x+2^H))^l)))
    · have g := Nat.odd_iff.mpr (bx.trans b)
      have h := Nat.odd_iff.mpr (by'.trans b)
      have e := mixed ht hl hx fx fy h
      have k : x+2^H+2^t=x+2^t+2^H := by omega
      rw [k] at h
      have t' := (ih' hX g h).of_dvd (pow_dvd_pow 2 hm)
      rw [← k] at t'
      refine patch (v:=d m t) ?_ t' e (hd t (by omega) _ hX g) g.pow
      rw [d,b]; omega

lemma unit4 {x l : ℕ} (hx : Odd x) (hl : Even l) : x^l ≡ 1 [MOD 4] := by
  simpa using even_power (k:=1) (b:=1) (Nat.odd_iff.mp hx) hx (by decide) hl

lemma full {m l : ℕ} (hl : Even l) (t : ℕ) (ht : t+1 ≤ l)
    {x : ℕ} (hx : 2^t ∣ x) (ho : Odd (m.choose x)) :
    row m l x (2^t) ≡ 2^(d m t) [MOD 2^(d m t+1)] := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    cases t with
    | zero => simpa [row,d] using (unit4 ho hl).of_dvd (by decide : 2 ∣ 4)
    | succ t =>
      have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
      have h := ih t (by omega) (by omega) hx' ho
      have hd (i : ℕ) (hi : i ≤ t) (y : ℕ) (hy : 2^i ∣ y) (o : Odd (m.choose y)) :
          2^(d m i) ∣ row m l y (2^i) :=
        ((ih i (by omega) (by omega) hy o).dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
      have b := bit hx ho
      rw [pow_succ 2 t,mul_two,split_row,d]
      rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with u|u
      · rw [u,add_zero]
        have g := off (l:=l) (dvd_add hx' (dvd_refl (2^t))) (b.trans u) le_rfl
        simpa only [add_zero] using h.add (g.of_dvd (pow_dvd_pow 2 (by have := dim m t; omega)))
      · rw [u]
        have fy := Nat.odd_iff.mpr (b.trans u)
        have r := across hl ht t le_rfl (fun i hi => hd i hi.le) hx' ho fy
        rw [show t+2-t+d m t=d m t+1+1 by omega] at r
        have e := scaled (u:=2) ((unit4 fy hl).trans (unit4 ho hl).symm) (hd t le_rfl x hx' ho)
        rw [show 2+d m t=d m t+1+1 by omega] at e
        have z := Nat.ModEq.cancel_left_of_coprime
          ((Nat.coprime_two_left.mpr (ho.pow : Odd ((m.choose x)^l))).pow_left _) (r.trans e)
        have p := h.mul_left' 2
        rw [←pow_succ',←pow_succ',two_mul] at p
        exact ((Nat.ModEq.refl _).add z).trans p

end GPBits


namespace GPBits
open Finset

lemma exact_val {P a : ℕ} (h : P ≡ 2^a [MOD 2^(a+1)]) :
    ∃ u : ℕ, P=2^a*u ∧ Odd u := by
  have hp := (h.dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
  obtain ⟨u,hu⟩ := hp
  refine ⟨u,hu, Nat.odd_iff.mpr ?_⟩
  rw [hu,pow_succ] at h
  change u ≡ 1 [MOD 2]
  apply Nat.ModEq.mul_left_cancel' (by positivity : 2^a ≠ 0)
  simpa only [mul_one] using h

lemma not_next {P a : ℕ} (h : P ≡ 2^a [MOD 2^(a+1)]) : ¬ 2^(a+1) ∣ P := by
  intro he
  have d := (h.dvd_iff (dvd_refl _)).mp he
  have h' := Nat.le_of_dvd (by positivity) d
  rw [pow_succ] at h'
  have : 0 < (2:ℕ)^a := by positivity
  omega

lemma partial_block {m l : ℕ} (hl : Even l) (t : ℕ) (ht : t+1 ≤ l)
    {x n : ℕ} (hx : 2^t ∣ x) (ho : Odd (m.choose x)) (hn : 0 < n) (hm : n ≤ 2^t) :
    row m l x n ≡ row m l x (2^t) [MOD 2^l] ∨ ¬2^(d m t) ∣ row m l x n := by
  induction t generalizing x n with
  | zero => norm_num at hm; rw [show n=1 by omega]; left; rfl
  | succ t ih =>
    have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
    have hy := dvd_add hx' (dvd_refl (2^t))
    have h1 := full hl t (by omega) hx' ho
    have dimle := dim m t
    have bit' := bit hx ho
    rw [pow_succ 2 t,mul_two] at hm ⊢
    rw [split_row,d]
    by_cases h : n ≤ 2^t
    · rcases ih (by omega) hx' ho hn h with g|g
      · rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
        · left
          simpa only [add_zero] using g.add (off (l:=l) hy (bit'.trans b) le_rfl).symm
        · right
          rw [b]
          exact not_next ((g.of_dvd (pow_dvd_pow _ (by omega))).trans h1)
      · exact Or.inr (fun e => g ((pow_dvd_pow 2 (Nat.le_add_right _ _)).trans e))
    · have nk : n=2^t+(n-2^t) := by omega
      rw [nk,split_row]
      rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
      · left
        exact ((off hy (bit'.trans b) (by omega)).trans (off hy (bit'.trans b) le_rfl).symm).add_left _
      rcases ih (by omega) hy (Nat.odd_iff.mpr (bit'.trans b)) (by omega : 0 < n-2^t)
        (by omega) with g|g
      · exact Or.inl (g.add_left _)
      right
      have hd := (h1.dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
      exact fun e => g ((Nat.dvd_add_right hd).mp ((pow_dvd_pow 2 (Nat.le_add_right _ _)).trans e))

lemma nonzero {m l n : ℕ} (hl : Even l) (hlp : 0 < l) (hn : 0 < n) (hm : n ≤ 2^(l-1)) :
    ¬ 2^l ∣ ∑ i ∈ range n, (m.choose i)^l := by
  have ht : l-1+1 ≤ l := by omega
  have ho : Odd (m.choose 0) := by simp
  have hp := partial_block hl (l-1) ht (dvd_zero _) ho hn hm
  simp only [row,zero_add] at hp
  intro h
  have := dim m (l-1)
  rcases hp with hp|hp
  · have hh := full hl (l-1) ht (dvd_zero _) ho
    simp only [row,zero_add] at hh
    exact not_next hh ((pow_dvd_pow _ (by omega)).trans ((hp.dvd_iff (dvd_refl _)).mp h))
  · exact hp ((pow_dvd_pow _ (by omega)).trans h)

lemma Dval {m l : ℕ} (hl : Even l) (hlp : 0 < l) (hm : m < 2^(l-1)) :
    ∃ u : ℕ, ∑ i ∈ range (m+1), (m.choose i)^l=2^(d m (l-1))*u ∧ Odd u := by
  have h := full hl (l-1) (by omega) (dvd_zero _) (by simp : Odd (m.choose 0))
  have e : row m l 0 (2^(l-1)) = ∑ i ∈ range (m+1), (m.choose i)^l := by
    simp only [row,zero_add]
    symm
    refine sum_subset (range_mono hm) fun i hi hi' => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi';omega),zero_pow hlp.ne']
  rw [e] at h
  exact exact_val h

-- An even row and the following row differ in the bottom bit only.
lemma low2 (k i : ℕ) (b : ℕ) (hb : b < 2) (c : ℕ) (hc : c < 2) :
    (2*k+b).choose (2*i+c) ≡ b.choose c*k.choose i [MOD 2] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*k+b) (k:=2*i+c)
  rwa [show (2*k+b)%2=b by omega,show (2*k+b)/2=k by omega,
    show (2*i+c)%2=c by omega,show (2*i+c)/2=i by omega] at h

lemma dim_step (k t : ℕ) : d (2*k+1) (t+1) = d (2*k) (t+1)+1 := by
  induction t with
  | zero =>
    simp only [d,pow_zero,Nat.choose_one_right]
    omega
  | succ t ih =>
    have h : (2*k+1).choose (2^(t+1))%2=(2*k).choose (2^(t+1))%2 := by
      have h1 := low2 k (2^t) 1 (by decide) 0 (by decide)
      have h0 := low2 k (2^t) 0 (by decide) 0 (by decide)
      simp only [Nat.choose_zero_right,one_mul,add_zero] at h1 h0
      rw [pow_succ']
      exact h1.trans h0.symm
    change d (2*k+1) (t+1)+(2*k+1).choose (2^(t+1))%2 = d (2*k) (t+1)+(2*k).choose (2^(t+1))%2+1
    rw [ih,h]
    omega

end GPBits


namespace GPBits
open Finset OMA.S_arxiv_2604_14639

lemma pascal (n k : ℕ) :
    ∑ i ∈ range (k+1), (n+1).choose i ≡ n.choose k [MOD 2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [sum_range_succ, Nat.choose_succ_succ]
    exact (ih.add_right _).trans (by unfold Nat.ModEq; simp only [Nat.succ_eq_add_one]; omega)

lemma parity_sum (k : ℕ) (hk : 0 < k) (hb : (3*k).choose k%2=1) :
    ∑ i ∈ range k, (3*k).choose i ≡ 1 [MOD 2] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e := Nat.add_one_mul_choose_eq (3*k+2) k
  have f : 3*(3*k+2).choose k = (3*(k+1)).choose (k+1) := by
    apply Nat.mul_right_cancel (by omega : 0 < k+1)
    rw [show 3*(k+1)=3*k+2+1 by omega,←e]; ring
  rw [←f,Nat.mul_mod] at hb
  rw [show 3*(k+1)=3*k+2+1 by omega]
  exact (pascal _ _).trans (show (3*k+2).choose k ≡ 1 [MOD 2] by unfold Nat.ModEq; omega)

lemma twins {l : ℕ} (hl : Even l) (h2 : 2 ≤ l) (m k : ℕ) :
    (∑ i ∈ range (2*k), ((2*m+1).choose i)^l) ≡
      2*(∑ i ∈ range k, m.choose i) [MOD 4] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ _ i,mul_add,add_assoc]
    apply ih.add
    have h := low2 m i 1 (by decide) 0 (by decide)
    have g := low2 m i 1 (by decide) 1 (by decide)
    simp only [add_zero,Nat.choose_zero_right,Nat.choose_self,one_mul] at h g
    unfold Nat.ModEq at h g
    rcases (show m.choose i%2=0 ∨ m.choose i%2=1 by omega) with e|e
    · have u {z : ℕ} (hz : z ≡ m.choose i [MOD 2]) : z^l ≡ 0 [MOD 4] :=
        Nat.modEq_zero_iff_dvd.mpr (by
          unfold Nat.ModEq at hz
          exact (pow_dvd_pow 2 h2).trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero (hz.trans e)) _))
      exact ((u h).add (u g)).trans (by unfold Nat.ModEq; omega)
    · exact ((unit4 (Nat.odd_iff.mpr (h.trans e)) hl).add
        (unit4 (Nat.odd_iff.mpr (g.trans e)) hl)).trans (by unfold Nat.ModEq; omega)

lemma prefix3 {k l : ℕ} (hk : 0 < k) (hl : Even l) (h2 : 2 ≤ l)
    (hb : Odd ((3*(2*k)+1).choose (2*k+1))) :
    ∑ i ∈ range (2*k+1), ((3*(2*k)+1).choose i)^l ≡ 3 [MOD 4] := by
  have e := Nat.choose_succ_right_eq (3*(2*k)+1) (2*k)
  have ho := hb.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
  rw [e] at ho
  have h := (Nat.odd_mul.mp ho).1
  have g := low2 (3*k) k 1 (by decide) 0 (by decide)
  simp only [Nat.choose_zero_right,one_mul,add_zero,show 2*(3*k)=3*(2*k) by ring] at g
  unfold Nat.ModEq at g
  have p := parity_sum k hk (g.symm.trans (Nat.odd_iff.mp h))
  have t := twins hl h2 (3*k) k
  rw [show 2*(3*k)=3*(2*k) by ring] at t
  rw [sum_range_succ]
  exact (t.trans (p.mul_left' 2)).add (unit4 h hl)

lemma no_even {N b u v l : ℕ} (hl : Even l) (_hlp : 0 < l) (hu : Odd u) (hv : Odd v)
    (hp : 0 < N) (hne : ¬ 2^l ∣ N) (hn : Odd b → N ≡ 3 [MOD 4])
    (eq : N*(2*v)=(N+b^l)*u) : False := by
  rcases Nat.even_or_odd b with he|ho
  · have h : u ≤ 2*v := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [eq]; exact Nat.mul_le_mul_right _ (by omega)
    have h0 : Odd (2*v-u) := by
      rw [Nat.odd_iff] at hu ⊢; omega
    have h1 : N*(2*v-u) = b^l*u := by
      rw [Nat.mul_sub,eq,add_mul,Nat.add_sub_cancel_left]
    apply hne
    apply ((Nat.coprime_two_left.mpr h0).pow_left l).dvd_of_dvd_mul_right
    rw [h1]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp he) _) _
  have h2 : 2*v ≡ 2 [MOD 4] :=
    (show v ≡ 1 [MOD 2] from Nat.odd_iff.mp hv).mul_left' 2
  have g := (hn ho).mul h2
  rw [eq] at g
  have f := ((hn ho).add (unit4 ho hl)).mul_right u
  have h := g.symm.trans f
  unfold Nat.ModEq at h
  omega

lemma high_power (l : ℕ) (hl : 12 ≤ l) : 5*l*(l-1) < 14*2^(l-1) := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel,show 2^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    have e : k-1+1=k := by omega
    nlinarith [congrArg (fun i => k*i) e]

lemma only_odd {r l : ℕ} (hr : 40 ≤ r) (he : Even r) (hl : 12 ≤ l)
    (hn : 14*(r+1)<5*l*(l-1))
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) : Odd l := by
  by_contra hu
  have hev := Nat.not_odd_iff_even.mp hu
  have size : r+1 < 2^(l-1) := by have := high_power l hl; omega
  have h1 : 0 < l := by omega
  have kn : ∃ k, r=2*k := by obtain ⟨k,hk⟩ := he; exact ⟨k,by omega⟩
  obtain ⟨k,rfl⟩ := kn
  obtain ⟨u,eu,hu⟩ := Dval (m:=2*k) hev h1 (by omega)
  obtain ⟨v,ev,hv⟩ := Dval hev h1 size
  have e : d (2*k+1) (l-1) = d (2*k) (l-1)+1 := by
    rw [show l-1=l-2+1 by omega,dim_step]
  rw [e,pow_succ] at ev
  have eq := GPUnit.nat_of_x_eq _ _ _ tie
  rw [eu,ev,sum_range_succ _ (2*k+1)] at eq
  refine no_even hev h1 hu hv ?_ (nonzero (m:=3*(2*k)+1) hev h1 (by omega) size.le)
    (prefix3 (by omega) hev (by omega)) ?_
  · rw [sum_range_succ']; simp
  · apply Nat.mul_left_cancel (show 0 < (2:ℕ)^d (2*k) (l-1) by positivity)
    linear_combination eq

end GPBits


namespace GPArith

-- Lift the possible residues one digit at a time. The distance from
-- the rational threshold is already known at the very first digit.
private def keep (a l k r : ℕ) : Bool :=
  let d := Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))
  decide ((r+1)*d^2 < (1+a)^4*l^4 ∧ (2*r+1)%a ≠ 0 ∧
    (if k ≤ l then (r+1)^l ≡ r^l [MOD a^k] else
    (2*r)^l+a^l*(r*(r-1))^l ≡ (2*(r+1))^l+a^l*((r+1)*r)^l [MOD a^k]))

private def liftList (a l : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => ((liftList a l k).flatMap fun x =>
     (List.range a).map fun i => x+a^k*i).filter (keep a l (k+1))

lemma lift_mem {a r l : ℕ} (ha : 5 ≤ a)
    (hδ : 2 ≤ (r+1)%a) (hz : (2*r+1)%a ≠ 0)
    (hg : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4)
    (hd : a^l ∣ (r+1)^l-r^l)
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    (k : ℕ) (hk : k ≤ 2*l) : r%(a^k) ∈ liftList a l k := by
  have ha0 : 0 < a := by omega
  induction k with
  | zero => simp [liftList,Nat.mod_one]
  | succ k ih =>
    let x := r%a^(k+1)
    have h : x ≡ r [MOD a^(k+1)] := Nat.mod_modEq _ _
    have h' : x ≡ r [MOD a] := h.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))
    have e : (x+1)%a=(r+1)%a := h'.add_right 1
    have hx : 0 < x := by
      by_contra! hy
      have : (x+1)%a ≤ x+1 := Nat.mod_le _ _
      omega
    have xr : x ≤ r := Nat.mod_le _ _
    rw [liftList,List.mem_filter]
    constructor
    · have h0 := Nat.mod_lt r (pow_pos ha0 (k+1))
      rw [pow_succ] at h0
      have hX : x < a^k*a := by unfold x; rw [pow_succ]; exact h0
      refine List.mem_flatMap.mpr ⟨r%a^k,ih (by omega),List.mem_map.mpr
        ⟨x/a^k,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact hX)),?_⟩⟩
      change r%a^k+a^k*(x/a^k) = x
      rw [← Nat.mod_mod_of_dvd r (pow_dvd_pow a (Nat.le_succ k))]
      exact Nat.mod_add_div x _
    · change keep a l (k+1) x=true
      unfold keep
      apply decide_eq_true
      rw [e]
      refine ⟨(Nat.mul_le_mul_right _ (Nat.add_le_add_right xr 1)).trans_lt hg,?_,?_⟩
      · have h0 : (2*x+1)%a=(2*r+1)%a := (h'.mul_left 2).add_right 1
        rwa [h0]
      split
      · have g := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_succ r) l)).mpr hd
        exact ((h.add_right 1).pow l).trans
          ((g.symm.of_dvd (pow_dvd_pow a (by omega : k+1 ≤ l))).trans (h.symm.pow l))
      · have v := h2.of_dvd (show a^(k+1) ∣ (a^l)^2 by
          rw [←pow_mul]; exact pow_dvd_pow _ (by omega))
        have h1 := h.add_right 1
        have h0 := h.sub_right (by omega : 1 ≤ x) (by omega : 1 ≤ r)
        exact (((h.mul_left 2).pow l).add (((h.mul h0).pow l).mul_left _)).trans
          (v.trans (((h1.mul_left 2).pow l).add (((h1.mul h).pow l).mul_left _)).symm)

private def tested (a l : ℕ) := decide (l < 4) || (liftList a l (min 12 (2*l))).isEmpty
private abbrev clearWeight (a : ℕ) := (List.range (16*a)).all (tested a) = true

private lemma clear5 : clearWeight 5 := by decide +kernel
private lemma clear7 : clearWeight 7 := by decide +kernel
private lemma clear9 : clearWeight 9 := by decide +kernel
-- Small batches also bound the memory used by kernel reduction.
private abbrev check11 (j : ℕ) :=
  ((List.range 44).all fun i => tested 11 (44*j+i)) = true
private lemma block0 : check11 0 := by decide +kernel
private lemma block1 : check11 1 := by decide +kernel
private lemma block2 : check11 2 := by decide +kernel
private lemma block3x : check11 3 := by decide +kernel
private lemma clear11 : clearWeight 11 := by
  have b (j : ℕ) (hj : j < 4) : check11 j := by
    interval_cases j
    · exact block0
    · exact block1
    · exact block2
    · exact block3x
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  have g := List.all_eq_true.mp (b (i/44) (by omega)) (i%44) (List.mem_range.mpr (by omega))
  rwa [show 44*(i/44)+i%44=i by omega] at g

lemma weight_limit {a r l : ℕ} (ha : 5 ≤ a) (ho : Odd a) (hl : 4 ≤ l) (hl' : l < 16*a)
    (hδ : 2 ≤ (r+1)%a) (hz : (2*r+1)%a ≠ 0)
    (hg : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4)
    (hd : a^l ∣ (r+1)^l-r^l)
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    : 13 ≤ a := by
  by_contra! h
  have c : clearWeight a := by
    have := Nat.odd_iff.mp ho
    rcases (show a=5 ∨ a=7 ∨ a=9 ∨ a=11 by omega) with e|e|e|e
    · rw [e]; exact clear5
    · rw [e]; exact clear7
    · rw [e]; exact clear9
    · rw [e]; exact clear11
  have w := List.all_eq_true.mp c l (List.mem_range.mpr hl')
  have f := lift_mem ha hδ hz hg hd h2 (min 12 (2*l)) (by omega)
  have he : liftList a l (min 12 (2*l))=[] := by
    simpa [tested,show ¬l<4 by omega] using w
  rw [he] at f
  contradiction

end GPArith


namespace GPUnit
open Finset OMA.S_arxiv_2604_14639

-- At every odd prime with p-1 dividing l-1 the full rows reduce to 2^j.
-- Both the full row and its increment are units, fixing the entire
-- p-adic order of the truncated sum.
lemma fermat_filter {r l : ℕ} (hl : 0 < l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (he : p-1 ∣ l-1) :
    let b := (3*r+1).choose (r+1)
    (∑ i ∈ range (r+1), (3*r+1).choose i) ≡ b [MOD p] ∧
    ∀ k : ℕ, p^k ∣ (∑ i ∈ range (r+1), ((3*r+1).choose i)^l) ↔ p^k ∣ b^l := by
  let _ : Fact p.Prime := ⟨hp⟩
  have power (u : ZMod p) : u^l=u := by
    by_cases h : u=0
    · rw [h,zero_pow hl.ne']
    obtain ⟨j,hj⟩ := he
    rw [show l=(p-1)*j+1 by omega,pow_succ,pow_mul,
      ZMod.pow_card_sub_one_eq_one h,one_pow,one_mul]
  let D (j : ℕ) := ∑ i ∈ range (j+1), (j.choose i)^l
  let N := ∑ i ∈ range (r+1), ((3*r+1).choose i)^l
  let b := (3*r+1).choose (r+1)
  have row (j : ℕ) : (D j : ZMod p)=2^j := by
    unfold D
    simp only [Nat.cast_sum,Nat.cast_pow,power]
    simpa only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:ZMod p)) (Nat.sum_range_choose j)
  have h2 : (2:ZMod p)^r ≠ 0 := by
    apply pow_ne_zero
    have h : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have eq := nat_of_x_eq _ _ _ tie
  rw [sum_range_succ (fun i => ((3*r+1).choose i)^l) (r+1)] at eq
  change N*D (r+1)=(N+b^l)*D r at eq
  have hN : 0 < N := by unfold N; rw [sum_range_succ']; simp
  have hd : D r ≤ D (r+1) := by
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [eq]; exact Nat.mul_le_mul_right _ (by omega)
  have e : N*(D (r+1)-D r)=b^l*D r := by
    rw [Nat.mul_sub,eq,add_mul,Nat.add_sub_cancel_left]
  have ed : (↑(D (r+1)-D r) : ZMod p)=2^r := by
    rw [Nat.cast_sub hd,row,row,pow_succ]; ring
  constructor
  · have g := congrArg (fun x : ℕ => (x:ZMod p)) e
    change (↑(N*(D (r+1)-D r)) : ZMod p) = ↑(b^l*D r) at g
    rw [Nat.cast_mul,Nat.cast_mul,ed,row,Nat.cast_pow,power] at g
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [N,Nat.cast_sum,Nat.cast_pow,power] using mul_right_cancel₀ h2 g
  · intro k
    have cop (z : ℕ) (h : (z:ZMod p)=2^r) : Nat.Coprime (p^k) z :=
      (hp.coprime_iff_not_dvd.mpr fun d => h2 (h.symm.trans
        ((ZMod.natCast_eq_zero_iff z p).mpr d))).pow_left k
    constructor
    · intro d
      apply (cop _ (row r)).dvd_of_dvd_mul_right
      rw [←e]
      exact dvd_mul_of_dvd_left d _
    · intro d
      apply (cop _ ed).dvd_of_dvd_mul_right
      rw [e]
      exact dvd_mul_of_dvd_left d _

end GPUnit

namespace OMA.R_arxiv_2604_14639_R2

-- At unit weight a tie would have m=3r+1. The Gaussian estimate
-- confines r to a logarithmic window. The two inequalities use the
-- last two terms and a geometric bound for the rest of the prefix.
def H1 : Prop := ∀ r l : ℕ, 124 ≤ r → Even r → 69 ≤ l → Odd l → l < 2*(r+2) →
    2^(7*(r+2)) < (64*(r+1)+3)^l → 14*(r+1) < 5*l*(l-1) →
    let d := ∑ i ∈ Finset.range (r+1), (r.choose i)^l
    let e := ∑ i ∈ Finset.range (r+2), ((r+1).choose i)^l
    (2*r+1)^l*(2*r+2)^l*d ≤ (r+1)^l*(e-d)*(2*r+2)^l+(2*r+1)^l*r^l*d →
    ((2*r+2)^l+r^l)*(r+1)^l*(e-d) ≤ (2*r+2)^l*(2*r+1)^l*d →
    let b := (3*r+1).choose (r+1)
    (∀ p : ℕ, p.Prime → 3 ≤ p → p-1 ∣ l-1 →
      (∑ i ∈ Finset.range (r+1), (3*r+1).choose i) ≡ b [MOD p] ∧
      ∀ k : ℕ, p^k ∣ (∑ i ∈ Finset.range (r+1), ((3*r+1).choose i)^l) ↔ p^k ∣ b^l) →
    0 < (b^l*d) % (e-d)

-- H2 is a bounded calculation for each weight. The gap g controls the
-- row bound except at the exact rational threshold, where l divides 1+a.
def H2 : Prop := ∀ a r l v : ℕ, 13 ≤ a → Odd a → a ≤ r → 4 ≤ l → l ≤ r → l < 16*a →
    let n := r+1
    let δ := n%a
    let g := Nat.dist (2*l*δ) ((l-1)*(1+a))
    2 ≤ δ →
    ((2 ≤ g ∧ n*g^2 < (1+a)^4*l^4) ∨
      (2*l*δ=(l-1)*(1+a) ∧ l ∣ 1+a ∧ n < (1+a)^(2*l+2)*l^4)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 0 < (2*r+1)%p ∧ 3 ≤ Nat.gcd l (p-1)) →
    a^l ∣ n^l-r^l →
    (∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ a →
      0 < r%p ∧ 0 < n%p ∧ 2 ≤ Nat.gcd l (p-1) ∧
      (p ∣ 2*r+1 → p^(k*l) ∣ l*(2*r+1)) ∧
      p^(k*l) ∣ l*(n^Nat.gcd l (p-1)-r^Nat.gcd l (p-1))) →
    let m := 2*r+1+n/a
    let d := ∑ i ∈ Finset.range n, (r.choose i*a^i)^l
    let e := ∑ i ∈ Finset.range (n+1), (n.choose i*a^i)^l
    e = d+(a^l)^n*v → v ≡ (m.choose n)^l [MOD a^l] →
    0 < ((m.choose n)^l*d) % v

open OMA.S_arxiv_2604_14639 GPPeak GPArith GPUnit

lemma unit_strict (h : H1) {m l r : ℕ} (hl : 0 < l) (hr : 0 < r) (hrm : r < m)
    (tie : x m l 1 r=x m l 1 (r+1)) : False := by
  have hmm : m ≤ 3*r+1 := by
    by_contra! hn
    have hi := ascent l 1 m r hl one_pos (by omega)
    rw [Nat.cast_one] at hi
    exact hi.ne tie
  have hm : m=3*r+1 := by
    by_contra he
    by_cases h1 : l=1
    · subst l
      by_cases hk : m=3*r
      · subst m
        exact case_l1 r hr (by simpa only [pow_one] using nat_of_x_eq _ _ _ tie)
      exact (unit_one hr hrm (by omega)).ne' tie
    exact (unit_far (by omega) hr hrm (by omega)).ne' tie
  subst m
  have ht := nat_of_x_eq _ _ _ tie
  have h4 : 4 ≤ l := by
    by_contra! hlt
    rcases (show l=1 ∨ l=2 ∨ l=3 by omega) with rfl|rfl|rfl
    · exact no_tie_l1_mod1 r hr tie
    · exact tie_two r hr ht
    · exact no_cube r hr ht
  have h2 : 2 ≤ r := by
    by_contra! hg
    obtain rfl : r=1 := by omega
    exact unit_index l h4 ht
  obtain ⟨dv,lo,hi⟩ := constraints r l hr ht
  have htail := tail_bound h2 tie
  have h40 : 40 ≤ r := by
    by_contra! hs
    exact (Nat.ne_of_gt (initial h2 hs h4 htail)) (Nat.mod_eq_zero_of_dvd dv)
  have hl6 : 6 ≤ l := by
    by_contra! hg
    exact (unit_small h4 (Or.inl ⟨by omega,by omega⟩)).ne' tie
  have hn : 14*(r+1) < 5*l*(l-1) := by
    by_contra! hg
    exact (unit_small h4 (Or.inr ⟨hl6,hg⟩)).ne' tie
  have hl12 : 12 ≤ l := by
    by_contra! hlt
    have := Nat.mul_le_mul (show 5*l ≤ 55 by omega) (show l-1 ≤ 10 by omega)
    omega
  have par := GPTheta.r_even h40 hl12 tie
  have lim := GPTheta.log_window h40 hl12 tie
  have odd := GPBits.only_odd h40 par hl12 hn tie
  have tests := fermat_filter hl tie
  have h3 := (tests 3 (by decide) le_rfl (by have := Nat.odd_iff.mp odd; omega)).1
  have h124 := low_index h40 par hl12 odd htail h3 dv
  exact (Nat.ne_of_gt (h r l h124 par (low_exponent h124 lim) odd htail lim hn lo hi tests))
    (Nat.mod_eq_zero_of_dvd dv)

lemma shift_info {m l a r : ℕ} (ha : 3 ≤ a) (hl : 0 < l) (hr : 0 < r) (hrm : r < m)
    (hd : a^l ∣ (r+1)^l-r^l) (tie : x m l a r=x m l a (r+1)) :
    2 ≤ (r+1)%a ∧ m=2*r+1+(r+1)/a ∧ a*m+(r+1)%a=a*r+(1+a)*(r+1) := by
  have hs : a*m < (r+1)*(a+1)+a*r := by
    by_contra! h
    exact (ascent l a m r hl (by omega) h).ne tie
  have ht : (2*a+1)*(r+1) < a*(m+1)+(a+1) := by
    by_contra! h
    exact (weight_dn (by omega) hl hr hrm h (by intro; omega)).ne' tie
  have hu : 2*r+1 < m := by
    by_contra! hh
    exact (half_dn (by positivity : (0:ℝ) < a) hl hr hrm hh).ne' tie
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd _
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  let k := m-(2*r+1)
  have ek : m=2*r+1+k := by unfold k; omega
  rw [ek] at hs ht
  have lo : a*k < r+1 := by linarith only [hs]
  have hi : r+1 ≤ a*(k+1) := by linarith only [ht]
  have q : (r+1)/a=k := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact lo.le
    · rw [mul_comm]
      exact lt_of_le_of_ne hi (fun e => ne.2.1 (e.symm ▸ dvd_mul_of_dvd_left hpa _))
  have eb := Nat.mod_add_div (r+1) a
  rw [q] at eb ⊢
  refine ⟨?_,ek,?_⟩
  · have ne' : a*k ≠ r := fun e => ne.1 (e ▸ dvd_mul_of_dvd_left hpa _)
    omega
  · rw [ek]
    linarith only [eb]

lemma central_strict {a m l r : ℕ} (ha : 3 ≤ a) (ho : Odd a) (hl : 0 < l)
    (har : a ≤ r) (hrm : r < m) (hd : a^l ∣ (r+1)^l-r^l)
    (hδ : 2 ≤ (r+1)%a) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    (hz : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1)
    (tie : x m l a r=x m l a (r+1)) : False := by
  obtain ⟨hv,hc⟩ := central hl hd hz
  have hE := central_even ha hl hd hc
  have eh : 2*((r+1)%a) = 1+a := by
    obtain ⟨k,hk⟩ := hc
    have hr := Nat.mod_lt (r+1) (by omega : 0 < a)
    have eq := Nat.mod_add_div (r+1) a
    have hk1 : 2*((r+1)/a) < k := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      linarith only [hδ,eq,hk]
    have hk2 : k < 2*((r+1)/a)+2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      linarith only [hr,eq,hk]
    rw [show k=2*((r+1)/a)+1 by omega] at hk
    linarith only [eq,hk]
  have he : (a:ℝ)*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2 := by
    have k : (a:ℝ)*m+↑((r+1)%a)=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast hs
    have k' : 2*(↑((r+1)%a):ℝ)=1+(a:ℝ) := by exact_mod_cast eh
    linarith
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  by_cases h : l=2
  · subst l
    have hb : 4 ≤ a ∨ 10 ≤ r := by
      by_contra! h
      obtain rfl : a=3 := by omega
      obtain rfl : r=4 := by omega
      revert h2
      decide +kernel
    exact (mid_square ha' hrm he (by exact_mod_cast har) (by exact_mod_cast hb)).ne' tie
  have hl4 : 4 ≤ l := by obtain ⟨i,hi⟩ := hE; omega
  have size := central_size ha hl4 ho hE hv h2
  have hh := (Nat.cast_le (α:=ℝ)).mpr size
  push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at hh
  exact (mid_weight ha' hl4 hrm he hh).ne' tie

lemma weight_strict (h : H2) {a m l r : ℕ} (ha : 2 ≤ a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m) (tie : x m l a r=x m l a (r+1)) : False := by
  have ha0 : 0 < a := by omega
  obtain ⟨v,he,hv,hb⟩ := point ha0 tie
  have hd := first_digit ha0 hr he
  have ho := odd_weight hl hd
  have ha3 : 3 ≤ a := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨har,hlr⟩ := exponent_le_index ha3 ho hl hr hd
  obtain ⟨hδ,hm,hs⟩ := shift_info ha3 hl hr hrm hd tie
  have h2 := second_digit ha0 (by omega) he
  by_cases hz : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1
  · exact central_strict ha3 ho hl har hrm hd hδ hs h2 hz tie
  push Not at hz
  obtain ⟨p,hp,hpa,hpn⟩ := hz
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  have hg : 3 ≤ Nat.gcd l (p-1) := by
    have := ne.2.2.1
    by_contra! h'
    exact hpn (ne.2.2.2.1 (by omega))
  have hl3 := hg.trans (Nat.gcd_le_left (p-1) hl)
  have hp4 := hg.trans (Nat.gcd_le_right l (by have := hp.two_le; omega))
  have hpa' := Nat.le_of_dvd ha0 hpa
  have ha5 : 5 ≤ a := by have := Nat.odd_iff.mp ho; omega
  have hl4 : 4 ≤ l := by
    by_contra! hlt
    obtain rfl : l=3 := by omega
    exact no_weight_cube ha5 har hrm hd hs he tie
  have hp' := ne.2.2.2.2.2
  rw [one_mul] at hp'
  obtain ⟨hl16,hgt⟩ := restrict_indices ha5 (by omega) hpa' hrm hl3 hlr har hp' ho hs tie
  have modpos {b p : ℕ} (hn : ¬ p ∣ b) : 0 < b%p :=
    Nat.pos_of_ne_zero (fun e => hn (Nat.dvd_of_mod_eq_zero e))
  have hnz : (2*r+1)%a ≠ 0 := fun e => hpn (hpa.trans (Nat.dvd_of_mod_eq_zero e))
  have hlim : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4 := by
    rcases hgt with ⟨_,s⟩|⟨eq,_,_⟩
    · exact s
    · rw [eq]; simp [Nat.dist]; positivity
  have hbig := weight_limit ha5 ho hl4 hl16 hδ hnz hlim hd h2
  have H := h a r l v hbig ho har hl4 hlr hl16 hδ hgt ⟨p,hp,hpa,modpos hpn,hg⟩ hd
    (by
      intro q k hq hk hdq
      obtain ⟨n₁,n₂,gl,_,d,e⟩ := at_prime hq hk hdq hl hd
      exact ⟨modpos n₁,modpos n₂,gl,d,e⟩) he
  rw [← hm] at H
  exact (Nat.ne_of_gt (H hb)) (Nat.mod_eq_zero_of_dvd ⟨_,hv.symm.trans (Nat.mul_comm _ _)⟩)

lemma all_strict (h : H1) (g : H2) {a m l : ℕ} (ha : 0 < a) (hl : 0 < l)
    (hm : 2 ≤ m) (r : ℕ) (hrm : r < m) : x m l a r ≠ x m l a (r+1) := by
  intro tie
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (ascent l a m 0 hl ha (by nlinarith)).ne tie
  by_cases h1 : a=1
  · subst a
    rw [Nat.cast_one] at tie
    exact unit_strict h hl hr hrm tie
  exact weight_strict g (by omega) hl hr hrm tie

-- Strict adjacent comparisons turn a weak mode into a unique maximum.
lemma strict_of_mode {m j : ℕ} {f : ℕ → ℝ} (hj : j ≤ m)
    (hi : ∀ i < j, f i ≤ f (i+1)) (hd : ∀ i, j ≤ i → i < m → f (i+1) ≤ f i)
    (hs : ∀ i < m, f i ≠ f (i+1)) : ∀ s ≤ m, s ≠ j → f s < f j := by
  intro s hsm hne
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact strictMonoOn_of_lt_succ (s:=Set.Iic j) (f:=f) (Set.ordConnected_Iic)
      (fun i _ _ h => lt_of_le_of_ne (hi i h) (hs i (by
        change i+1 ≤ j at h; omega))) lt.le (Set.mem_Iic.mpr (le_refl j)) lt
  · exact strictAntiOn_of_succ_lt (s:=Set.Icc j m) (f:=f) (Set.ordConnected_Icc)
      (fun i _ h h' => lt_of_le_of_ne (hd i h.1 h'.2) (hs i h'.2).symm) ⟨le_rfl,hj⟩ ⟨gt.le,hsm⟩ gt

lemma mode_range {m l a j : ℕ} (ha : 0 < a) (hl : 0 < l) (hj : j ≤ m)
    (hs : ∀ s ≤ m, s ≠ j → x m l a s < x m l a j) :
    (a*m+a+2)/(2*a+1) ≤ j+1 ∧ j ≤ (a*m+a+2)/(2*a+1)+1 := by
  constructor
  · by_contra! hh
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < 2*a+1)).mp hh
    have h1 : (j+1)*(a+1)+a*j ≤ a*m := by linarith only [h,ha]
    have hm : j < m := by
      by_contra! hn
      nlinarith only [h1,Nat.mul_le_mul_left a hn,Nat.zero_le j,Nat.zero_le a,Nat.zero_le (a*j)]
    exact (ascent _ _ _ _ hl ha h1).not_ge (hs (j+1) hm (by omega)).le
  · by_contra! hh
    have hq : 1 < j := lt_of_le_of_lt (Nat.succ_pos _) hh
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hr : 0 < r := by omega
    have hx : (a*m+a+2)/(2*a+1) < r := by omega
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a+1)).mp hx
    have hp := (hs r (by omega) (by omega)).not_ge
    apply hp
    by_cases h1 : a=1
    · subst a
      rw [Nat.cast_one]
      by_cases h2 : l=1
      · subst l; exact (unit_one hr hj (by omega)).le
      · exact (unit_far (by omega) hr hj (by omega)).le
    exact (weight_dn (by omega) hl hr hj (by linarith only [h,ha])
      (by intro; linarith only [h,ha])).le

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_14639.main := by
  intro h g
  refine ⟨GPAlpha.unimodal, GPBeta.logConcave, ?_, OMA.Arxiv2604H4.max_asymptotic⟩
  intro l a m hl ha hm
  obtain ⟨j,hj,hi,hd⟩ := GPAlpha.unimodal m l (by omega) hl a (by positivity)
  have hs := strict_of_mode hj hi hd (all_strict h g ha hl hm)
  exact ⟨j,hj,hs,mode_range ha hl hj hs⟩

end OMA.R_arxiv_2604_14639_R2
