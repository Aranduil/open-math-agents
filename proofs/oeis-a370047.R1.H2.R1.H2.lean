import OMAReductions.R_oeis_a370047_R1_H2_R1
import Mathlib

/-!
# A370047 and a finite density theorem for three prime bands

Source https://oeis.org/A370047. The formal statement is by Sudharsan
Rajendiran, R1 by @perturbedmuffin and the step by @tibbar213.

For any dense set S of positive integers below X, one can find a fixed
cofactor t and a marked prime l so that the sums p+r with p*r*t in S
run through every residue modulo l. Here r is chosen from a lower band
of primes, p from an upper band, and l lies strictly between the two.
The bands and threshold depend only on the density and requested lower
cutoff. See PrimeBands.dense. In particular one can require l to divide
p+r+sopfr(t), with an optional cofactor-dependent offset.

Justin Dehorty's Number Rosette perspective keeps one common t across
all marks and across all choices of the lower prime r. At each marked
prime l the moving forbidden label meets zero for at most one r since
all those r lie below l. So at most one r loses half the reciprocal mass.
The remaining rows admit the shifted two-residue sieve. See
exception_unique, bound_tally, choose_offsets and dense.

The Alladi–Erdős function is already known to be equidistributed in
fixed residue classes, which implies the requested unshifted estimate.
See Paul Pollack and Akash Singha Roy, arXiv:2402.16266 (2024).
The proof here uses neither equidistribution nor any unproved assumption.
The positive density of edges of the greedy sequence in the companion
step H1 is a separate question.
-/

/-!
# Prime bands for shifted sums of prime factors

The grid and sieve lemmas in CommonOrder below are extracted from
Justin Dehorty's Number Rosette proof of MO 185683, step R1.H1.
https://github.com/lefttosolve2/open-math-agents/pull/391052
The original OpenAI credits and source link are preserved below.
-/
/-! Prime counts on a sparse geometric grid. Only Mathlib's elementary
Chebyshev inequalities are used here. -/

namespace CommonOrder
namespace Grid
open Filter Finset Real
noncomputable section

def B (j : ℕ) : ℕ := 256^j

lemma B_pos (j : ℕ) : 0 < B j := by unfold B;positivity

lemma B_succ (j : ℕ) : B (j+1) = B j * 256 := pow_succ _ _

lemma B_add (i j : ℕ) : B (i+j) = B i * B j := pow_add _ _ _

lemma B_mono : StrictMono B := pow_right_strictMono₀ (by norm_num : 1 < (256:ℕ))

lemma B_cast (j : ℕ) : (B j:ℝ) = (256:ℝ)^j := by simp [B]

lemma B_two (j : ℕ) : B j = 2^(8*j) := by
  rw [pow_mul];norm_num [B]

lemma log_B (j : ℕ) : Real.log (B j) = (8*(j:ℝ))*Real.log 2 := by
  rw [B_two,Nat.cast_pow,Real.log_pow];push_cast;rfl

lemma basic (j : ℕ) (hj : 1 ≤ j) : 2*(8*j+1) ≤ B j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [B]
  | succ j hj ih => rw [B_succ];omega

lemma count_low (j : ℕ) (hj : 1 ≤ j) :
    (B j:ℝ)/(16*j) ≤ (B j).primeCounting := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have eq : (0:ℝ) < B j := by exact_mod_cast B_pos j
  have h : Real.log ((B j:ℝ)+1) ≤ (1+8*(j:ℝ))*Real.log 2 := by
    have u : (1:ℝ) ≤ B j := by exact_mod_cast B_pos j
    have ln := Real.log_le_log (by positivity : 0 < (B j:ℝ)+1)
      (show (B j:ℝ)+1 ≤ 2*B j by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) eq.ne',log_B] at ln
    linarith only [ln]
  have hh : 2*(8*(j:ℝ)+1) ≤ B j := by exact_mod_cast basic j hj
  apply le_trans _ (Chebyshev.pi_ge (B j))
  rw [log_B]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have small : 2*Real.log ((B j:ℝ)+1) ≤ B j*Real.log 2 := by
    linarith only [h,mul_le_mul_of_nonneg_right hh h2.le]
  linarith only [mul_le_mul_of_nonneg_left small jpos.le]
end
end Grid
end CommonOrder

/-!
Adapted from OpenAI, openai/math (Apache 2.0), commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/EgyptianFractions
Changes for MO 185683: extract the cited finite sieve results, combine imports
rename ite_eq_left to if_pos for Lean 4.33 and omit unused sections. No external imports or analytic inputs.
-/

-- Source: SelbergOptimal.lean
namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

/-- Complementation turns a sum over multiples among divisors into a divisor sum. -/
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

/-- Inverse of the upper divisor-sum transform, expressed through ordinary
Möbius inversion after complementing divisors. -/
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

/-- The positive finite normalizing sum of the optimal Selberg weights. -/
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)

/-- The diagonal coordinates attaining the constrained minimum. -/
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

/-- Selberg weights obtained by upper Möbius inversion. -/
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, if_pos hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, if_pos (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

/-- The diagonalized main term at the optimal weights is exactly the
reciprocal of the finite Selberg normalizer. -/
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

/-- The Selberg upper-bound sieve with its main term optimized. -/
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

/-- No optimal weight lies above the chosen truncation. -/
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

/-- Upper Möbius inversion does not increase the crude full-divisor
absolute-mass bound. This estimate is independent of squarefreeness. -/
theorem abs_upperInverse_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    |upperInverse P y d| ≤ ∑ e ∈ P.divisors, |y e| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b))]
  calc
    _ ≤ ∑ e ∈ (P / d).divisors, |(μ ((P / d) / e) : ℝ) * y (P / e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P / d).divisors, |y (P / e)| := by
      apply Finset.sum_le_sum
      intro e he
      have hmu : |(μ ((P / d) / e) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P / d) / e)
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P / e)))
    _ ≤ ∑ e ∈ P.divisors, |y (P / e)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hd), hP⟩
      · intro e he hnot
        exact abs_nonneg _
    _ = _ := Nat.sum_div_divisors P (fun e => |y e|)

/-- The optimal diagonal coordinates have total absolute mass one. -/
theorem sum_abs_optimalDiagonal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalDiagonal s z d|) = 1 := by
  have hG := normalizer_pos s hz
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hg := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
      have hmu : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs
      · rw [abs_div, abs_mul, hmu, abs_of_pos hg, abs_of_pos hG, one_mul]
      · simp
    _ = 1 := div_self hG.ne'

/-- A coefficient bound adequate for polynomial-error applications of the sieve. -/
theorem abs_optimalWeight_le (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ (s.nu d)⁻¹ := by
  rw [optimalWeight, if_pos hd, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := abs_upperInverse_le s.prodPrimes d s.prodPrimes_ne_zero hd
    (optimalDiagonal s z)
  rw [sum_abs_optimalDiagonal s hz] at h
  simpa only [one_div] using div_le_div_of_nonneg_right h
    (s.nu_pos_of_dvd_prodPrimes hd).le

end Problem337.SelbergOptimal
end
end OAI


-- Source: SelbergErrorBound.lean
namespace OAI
/-!
# Remainder control for the Selberg square sieve

The estimates here retain the actual local remainder.  In particular no
prime distribution hypothesis is manufactured by passing to square weights.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Problem337.SelbergError

/-- A weighted version of the divisor expansion of the square sieve. -/
theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

/-- Absolute square weights are dominated by the square weights of absolute
values.  This inequality does not assume that the original weights are positive. -/
theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

/-- Exact local remainders can be bounded before any uniform estimate is made. -/
theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

/-- A factorizable local remainder envelope gives the usual weighted L1-square
bound for the square-sieve error. -/
theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

end Problem337.SelbergError

end

end OAI


-- Source: PrimePairSieveModel.lean
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.PrimePairSieve

/-- Pushing a finite set through a noninjective map retains the multiplicity
of each image value. In particular, the two ordered Goldbach pairs with
coordinates exchanged must not be identified by the polynomial map. -/
def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma fiberWeight_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

/-- A concrete `BoundingSieve` attached to any polynomial image, with exact
fiber weights rather than an unjustified injectivity assumption. -/
def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fiberWeight_nonneg A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => P.Coprime y)

end Problem337.PrimePairSieve
end
end OAI


-- Source: ResidueIntervalCount.lean
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

/-- The exact number of natural numbers below `N` in one residue class. -/
theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

/-- Exact quotient/remainder decomposition for any collection of residues. -/
theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

/-- The elementary progression-counting error is at most the number of
residue classes, uniformly in the interval length and modulus. -/
theorem abs_card_range_zmod_mem_sub {d : ℕ} [NeZero d]
    (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * S.card / d| ≤ (S.card : ℝ) := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N (NeZero.pos d)
  have hq : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (show N = (N / d) * d + N % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (S.filter (fun r => r.val < N % d)).card := Nat.cast_nonneg _
  have hts : ((S.filter (fun r => r.val < N % d)).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le S (fun r => r.val < N % d)
  have hfrac0 : (0 : ℝ) ≤ (N % d : ℕ) / d := by positivity
  have hfrac1 : ((N % d : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd).2 hr.le
  have hmain : (N : ℝ) * S.card / d =
      (N / d : ℕ) * (S.card : ℝ) + ((N % d : ℕ) : ℝ) / d * S.card := by
    rw [hq]
    field_simp
  rw [card_range_zmod_mem, Nat.cast_add, Nat.cast_mul, hmain]
  rw [abs_le]
  constructor <;> nlinarith

end Problem337

end

end OAI


-- Source: GoldbachSieveLocal.lean
namespace OAI
/-!
Finite local arithmetic for a possible binary Goldbach sieve.  These results
count roots of the polynomial `x * (u - x)` and provide its multiplicative local
density.  They do not assert any prime-pair bound or positive density of Goldbach
numbers.
-/

noncomputable section

open scoped BigOperators

namespace Problem337

/-- Residue classes removed by the binary Goldbach sieve. -/
def GoldbachSieveRoot (u d : ℕ) :=
  {x : ZMod d // x * ((u : ZMod d) - x) = 0}

/-- Local number of roots of `x * (u - x)` modulo `d`. -/
def goldbachSieveRootCount (u d : ℕ) : ℕ :=
  Nat.card (GoldbachSieveRoot u d)

/-- The Chinese remainder theorem separates the local root conditions. -/
def goldbachSieveRootEquiv (u a b : ℕ) (hab : a.Coprime b) :
    GoldbachSieveRoot u (a * b) ≃
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((u : ZMod (a * b)) - x) = 0 ↔
    (e x).1 * ((u : ZMod a) - (e x).1) = 0 ∧
      (e x).2 * ((u : ZMod b) - (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((u : ZMod (a * b)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

/-- Root counts are multiplicative at coprime moduli, with no distribution hypothesis. -/
theorem goldbachSieveRootCount_mul (u a b : ℕ) (hab : a.Coprime b) :
    goldbachSieveRootCount u (a * b) =
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [Nat.card_congr (goldbachSieveRootEquiv u a b hab), Nat.card_prod]

@[simp] theorem goldbachSieveRootCount_one (u : ℕ) :
    goldbachSieveRootCount u 1 = 1 := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  have e : {x : ZMod 1 // x * ((u : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

/-- At a prime, the only roots are zero and the target residue. -/
theorem goldbachSieveRootCount_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveRootCount u p = if p ∣ u then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter
      (fun x : ZMod p => x * ((u : ZMod p) - x) = 0)) = {0, (u : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]
  by_cases h : p ∣ u
  · simp [h, (ZMod.natCast_eq_zero_iff u p).mpr h]
  · have hne : (u : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff u p).not.mpr h
    simp [h, Ne.symm hne]

/-- A finite product of distinct primes gives the product of the local counts. -/
theorem goldbachSieveRootCount_prod_primes (u : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    goldbachSieveRootCount u (∏ p ∈ s, p) =
      ∏ p ∈ s, goldbachSieveRootCount u p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, goldbachSieveRootCount_mul u p _ hcop,
        ih hsp, Finset.prod_insert hp]

/-- Exact squarefree local factor for the binary Goldbach sieve. -/
theorem goldbachSieveRootCount_squarefree (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      ∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2 := by
  calc
    goldbachSieveRootCount u d =
        goldbachSieveRootCount u (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, goldbachSieveRootCount u p :=
      goldbachSieveRootCount_prod_primes u d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact goldbachSieveRootCount_prime u p (Nat.mem_primeFactors.mp hp).1

/-- The exact finite local root density, normalized as an arithmetic function. -/
def goldbachSieveDensity (u : ℕ) : ArithmeticFunction ℝ where
  toFun d := (goldbachSieveRootCount u d : ℝ) / (d : ℝ)
  map_zero' := by simp

@[simp] theorem goldbachSieveDensity_apply (u d : ℕ) :
    goldbachSieveDensity u d = (goldbachSieveRootCount u d : ℝ) / (d : ℝ) := rfl

/-- The finite local density has exactly the multiplicativity required by a sieve. -/
theorem goldbachSieveDensity_isMultiplicative (u : ℕ) :
    (goldbachSieveDensity u).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [goldbachSieveDensity_apply, goldbachSieveRootCount_mul u a b hab,
      Nat.cast_mul, mul_div_mul_comm]

/-- The local density at a prime is `1/p` or `2/p`. -/
theorem goldbachSieveDensity_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveDensity u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_prime u p hp]
  split_ifs <;> norm_num

/-- All prime local root densities are positive. -/
theorem goldbachSieveDensity_prime_pos (u p : ℕ) (hp : p.Prime) :
    0 < goldbachSieveDensity u p := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

/-- At odd primes the sieve is nondegenerate. At two, this requires an even target. -/
theorem goldbachSieveDensity_prime_lt_one (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : goldbachSieveDensity u p < 1 := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2

end Problem337

end

end OAI

/-! A harmonic lower bound for the Selberg normalizer by grouping multiples
of each marked prime according to their radical. No prime distribution input. -/
namespace CommonOrder.Sift
open Finset
open scoped Classical
noncomputable section

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def massTerm (d : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹

lemma term_nn (d : ℕ) : 0 ≤ massTerm d := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt : (1:ℝ) < p)).le)

lemma fiber (T : Finset ℕ) (d : ℕ)
    (ht : ∀ n ∈ T, n ≠ 0 ∧ rad n = d) :
    (∑ n ∈ T, (n:ℝ)⁻¹) ≤ massTerm d := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹,by simp⟩, by
    intro x y
    simp [mul_comm]⟩
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) hf d.primeFactors).2
  have eq : d.primeFactors.filter Nat.Prime = d.primeFactors :=
    filter_true_of_mem fun _ h => Nat.prime_of_mem_primeFactors h
  rw [eq] at hs
  have hv (n : ℕ) (hn : n ∈ T) : d * (n/d) = n := by
    rw [←(ht n hn).2]
    exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)
  let g : T → Nat.factoredNumbers d.primeFactors := fun n => ⟨n.val/d, by
    rw [Nat.mem_factoredNumbers']
    intro p pp h
    have hd : p ∣ n.val := (dvd_mul_of_dvd_right h d).trans (dvd_of_eq (hv n.val n.property))
    have he : d.primeFactors = n.val.primeFactors := by
      rw [←(ht n.val n.property).2,rad,Nat.primeFactors_prod_primeFactors]
    rw [he]
    exact Nat.mem_primeFactors.mpr ⟨pp,hd,(ht n.val n.property).1⟩⟩
  have inj : Function.Injective g := by
    intro a b e
    have e' : a.val/d = b.val/d := congrArg Subtype.val e
    exact Subtype.ext ((hv _ a.property).symm.trans ((congrArg (d * ·) e').trans (hv _ b.property)))
  let G : T ↪ Nat.factoredNumbers d.primeFactors := ⟨g,inj⟩
  have low := hs.summable.sum_le_tsum (T.attach.map G) (by
    intro m _
    change (0:ℝ) ≤ (m.val:ℝ)⁻¹
    positivity)
  rw [hs.tsum_eq, sum_map] at low
  unfold massTerm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [←sum_attach T (fun n => (n:ℝ)⁻¹),mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  change (n.val:ℝ)⁻¹ = (d:ℝ)⁻¹ * ((n.val/d:ℕ):ℝ)⁻¹
  rw [←mul_inv,←Nat.cast_mul,hv n.val n.property]

def universeD (z : ℕ) := (primorial z).divisors.filter (· ≤ z)

lemma rad_mem {n z : ℕ} (hn : 0 < n) (hz : n ≤ z) :
    rad n ∈ universeD z := by
  apply mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨?_,primorial_ne_zero _⟩,
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)).trans hz⟩
  apply (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr
  rw [primeFactors_primorial]
  intro p hp
  obtain ⟨pr,h,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn h).trans hz,pr⟩

lemma harmonic_slice {l J z : ℕ} (hl : l = 1 ∨ l.Prime) (hb : l*J ≤ z) :
    (l:ℝ)⁻¹ * (∑ n ∈ Icc 1 J, (n:ℝ)⁻¹) ≤
      ∑ d ∈ universeD z, if l ∣ d then massTerm d else 0 := by
  have lp : 0 < l := hl.elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos
  let T := (Icc 1 J).image (l * ·)
  have elems : ∀ n ∈ T, 0 < n ∧ n ≤ z ∧ l ∣ n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨u,v⟩ := mem_Icc.mp hi
    exact ⟨Nat.mul_pos lp u,(Nat.mul_le_mul_left l v).trans hb,dvd_mul_right _ _⟩
  have maps : ∀ n ∈ T, rad n ∈ universeD z := fun n hn =>
    rad_mem (elems n hn).1 (elems n hn).2.1
  calc
    _ = ∑ n ∈ T, (n:ℝ)⁻¹ := by
      unfold T
      rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_left lp he),mul_sum]
      simp only [Nat.cast_mul,mul_inv]
    _ ≤ _ := by
      rw [←sum_fiberwise_of_maps_to maps (fun n => (n:ℝ)⁻¹)]
      apply sum_le_sum
      intro d _
      split_ifs with hd
      · apply fiber
        intro n h
        obtain ⟨hn,h⟩ := mem_filter.mp h
        exact ⟨(elems n hn).1.ne',h⟩
      · apply le_of_eq
        apply sum_eq_zero
        intro n h
        obtain ⟨hn,rfl⟩ := mem_filter.mp h
        exfalso
        apply hd
        rcases hl with rfl | pl
        · exact one_dvd _
        exact dvd_prod_of_mem (fun b => b) (Nat.mem_primeFactors.mpr
          ⟨pl,(elems n hn).2.2,(elems n hn).1.ne'⟩)
end
end CommonOrder.Sift

/-! Sieve primes in the progression x = 1 + q n. The choice of u makes
x(u-x) vanish in one class at ordinary primes and two at the marked primes. -/
namespace CommonOrder.Sift
open OAI.Problem337 Finset
open scoped Classical
noncomputable section

def value (q n : ℕ) := q*n+1
def score (q u n : ℕ) := value q n * (u-value q n)

def sieve (q u z M : ℕ) (hu : 2 ∣ u) : BoundingSieve :=
  PrimePairSieve.imageSieve (range M) (score q u) (primorial z) (squarefree_primorial z)
    (goldbachSieveDensity u) (goldbachSieveDensity_isMultiplicative u)
    (fun p hp _ => goldbachSieveDensity_prime_pos u p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one u p hp (fun _ => hu))

variable {q u z M : ℕ} {I : Finset ℕ}

lemma rootcount (u d : ℕ) [NeZero d] :
    goldbachSieveRootCount u d =
      (univ.filter (fun x : ZMod d => x * ((u : ZMod d) - x) = 0)).card := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma rem_bound (hu : 2 ∣ u) (hbig : q*M+1 ≤ u) (hc : q.Coprime (primorial z))
    (d : ℕ) (hd : d ∣ primorial z) : |(sieve q u z M hu).rem d| ≤ (d:ℝ) := by
  let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hd⟩
  let e : Equiv.Perm (ZMod d) :=
    (Units.mulLeft (ZMod.unitOfCoprime q (hc.of_dvd_right hd))).trans (Equiv.addRight 1)
  let T := univ.filter (fun n : ZMod d => e n * ((u : ZMod d) - e n) = 0)
  have tc : T.card = goldbachSieveRootCount u d := by
    rw [rootcount]
    exact card_equiv e (fun i => by simp only [T,mem_filter,mem_univ,true_and])
  have hset : (range M).filter (fun n => d ∣ score q u n) =
      (range M).filter (fun n : ℕ => (n:ZMod d) ∈ T) := by
    apply filter_congr
    intro i hi
    have h : value q i ≤ u := (Nat.succ_le_succ
      (Nat.mul_le_mul_left q (mem_range.mp hi).le)).trans hbig
    have he : e (i:ZMod d) = ((value q i:ℕ):ZMod d) := by
      unfold value
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rfl
    simp only [T,mem_filter,mem_univ,true_and,he,score,← ZMod.natCast_eq_zero_iff _ d,
      Nat.cast_mul,Nat.cast_sub h]
  have hb := abs_card_range_zmod_mem_sub M T
  have td : (T.card:ℝ) ≤ d := by
    exact_mod_cast (card_le_univ T).trans_eq (ZMod.card d)
  unfold sieve BoundingSieve.rem
  rw [PrimePairSieve.imageSieve_multSum,hset]
  change |(_ : ℝ) - goldbachSieveDensity u d * ((range M).card:ℝ)| ≤ _
  rw [goldbachSieveDensity_apply,←tc,card_range,div_mul_eq_mul_div,mul_comm (T.card:ℝ)]
  exact hb.trans td

lemma density_bound (u d : ℕ) (hs : Squarefree d) :
    (goldbachSieveDensity u d)⁻¹ ≤ (d:ℝ) := by
  have h : (1:ℝ) ≤ goldbachSieveRootCount u d := by
    rw [goldbachSieveRootCount_squarefree u d hs]
    exact_mod_cast Finset.one_le_prod' (fun p (_ : p ∈ d.primeFactors) =>
      show 1 ≤ (if p ∣ u then (1:ℕ) else 2) by split <;> decide)
  rw [goldbachSieveDensity_apply,inv_div]
  exact div_le_self (by positivity) h

lemma finite_sieve (hu : 2 ∣ u) (hbig : q*M+1 ≤ u) (hc : q.Coprime (primorial z))
    (hz : 1 ≤ z) :
    (( (range M).filter (fun n => (primorial z).Coprime (score q u n))).card:ℝ) ≤
    (M:ℝ)/SelbergOptimal.normalizer (sieve q u z M hu) z + (z:ℝ)^6 := by
  let s := sieve q u z M hu
  let w := SelbergOptimal.optimalWeight s z
  have hr : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ (a:ℝ)*b := by
    intro a ha b hb
    have dv := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    exact (rem_bound hu hbig hc _ dv).trans (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
  have hw : ∑ a ∈ s.prodPrimes.divisors, |w a| * (a:ℝ) ≤ (z:ℝ)^3 := by
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    have hc' : D.card ≤ z := by
      have sub : D ⊆ Icc 1 z := by
        intro i hi
        obtain ⟨hd,hi⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hi⟩
      simpa using card_le_card sub
    calc
      _ = ∑ a ∈ D, |w a| * (a:ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro a ha hn
        have lt : z < a := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨ha,h⟩)
        rw [show w a = 0 from SelbergOptimal.optimalWeight_eq_zero_of_lt _ lt,abs_zero,zero_mul]
      _ ≤ ∑ _ ∈ D, (z:ℝ)^2 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hd,le⟩ := mem_filter.mp ha
        have h1 : |w a| ≤ (a:ℝ) := (SelbergOptimal.abs_optimalWeight_le s hz
          (Nat.dvd_of_mem_divisors hd)).trans (density_bound u a
            (s.squarefree_of_mem_divisors_prodPrimes hd))
        have h2 : (a:ℝ) ≤ z := by exact_mod_cast le
        rw [sq]
        exact mul_le_mul (h1.trans h2) h2 (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  have he := SelbergError.errSum_lambdaSquared_le_sq s w (fun n => (n:ℝ)) hr
  have hh := (SelbergOptimal.siftedSum_le s hz).trans (add_le_add le_rfl
    (he.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hw 2)))
  have hm : s.totalMass = (M:ℝ) := by simp [s,sieve,PrimePairSieve.imageSieve]
  rw [hm,←pow_mul] at hh
  have sv : s.siftedSum = (((range M).filter
      (fun n => (primorial z).Coprime (score q u n))).card:ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [sv] at hh
  exact hh

end
end CommonOrder.Sift

namespace CommonOrder.Sift
open OAI.Problem337 Finset
open scoped Classical
noncomputable section

def benefit (I : Finset ℕ) : ℝ := 1 + ∑ p ∈ I, (p:ℝ)⁻¹

lemma benefit_pos (I : Finset ℕ) : 0 < benefit I :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => by positivity)

variable {I : Finset ℕ} {z u J d : ℕ}

lemma root_lower (hs : Squarefree d) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u) :
    1 + (I.filter (· ∣ d)).card ≤ goldbachSieveRootCount u d := by
  let A := I.filter (· ∣ d)
  have sub : A ⊆ d.primeFactors := by
    intro p h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hi _ h).1,hp,hs.ne_zero⟩
  rw [goldbachSieveRootCount_squarefree _ _ hs]
  calc
    _ ≤ 2^A.card := by
      rw [add_comm]
      exact Nat.lt_two_pow_self
    _ = ∏ p ∈ A, if p ∣ u then (1:ℕ) else 2 := by
      rw [← Finset.prod_const]
      apply prod_congr rfl
      intro p hp
      rw [if_neg (hi _ (mem_filter.mp hp).1).2]
    _ ≤ _ := by
      rw [←prod_sdiff sub]
      exact Nat.le_mul_of_pos_left _ (prod_pos fun _ _ => by split <;> decide)

lemma term_lower (s : BoundingSieve) (hν : s.nu = goldbachSieveDensity u)
    (hs : Squarefree d) (hu : 2 ∣ u) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u) :
    massTerm d + (∑ l ∈ I, if l ∣ d then massTerm d else 0) ≤ s.selbergTerms d := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,←one_add_mul]
  rw [BoundingSieve.selbergTerms_apply,hν,goldbachSieveDensity_apply,div_eq_mul_inv]
  unfold massTerm
  rw [← mul_assoc]
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast root_lower hs hi
  · apply prod_le_prod
    · intro p hp
      have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      rw [←one_div (1 - (p:ℝ)⁻¹),←one_div (1 - goldbachSieveDensity u p)]
      apply one_div_le_one_div_of_le (sub_pos.mpr
        (goldbachSieveDensity_prime_lt_one u p pp (fun _ => hu)))
      apply sub_le_sub_left
      rw [goldbachSieveDensity_prime _ _ pp]
      split_ifs
      · simp
      · simpa [one_div] using (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) (Nat.cast_nonneg p))
  · apply prod_nonneg
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)
  · positivity

lemma denominator (s : BoundingSieve) (hP : s.prodPrimes = primorial z)
    (hν : s.nu = goldbachSieveDensity u)
    (hu : 2 ∣ u) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u)
    (hj : J ≤ z) (hm : ∀ l ∈ I, l*J ≤ z) :
    benefit I * (∑ n ∈ Icc 1 J, (n:ℝ)⁻¹) ≤ SelbergOptimal.normalizer s z := by
  unfold SelbergOptimal.normalizer
  rw [hP,←sum_filter]
  refine le_trans ?_ (sum_le_sum (s:=universeD z) fun d hd =>
    term_lower s hν ((squarefree_primorial z).squarefree_of_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) hu hi)
  rw [sum_add_distrib,sum_comm (s:=universeD z) (t:=I),benefit,add_mul,sum_mul]
  apply add_le_add
  · simpa using harmonic_slice (l:=1) (.inl rfl) (by simpa using hj : 1*J ≤ z)
  · exact sum_le_sum fun l hl => harmonic_slice (.inr (hi l hl).1) (hm l hl)
end
end CommonOrder.Sift

namespace CommonOrder.Grid
open Finset
noncomputable section

lemma harmonic_B (j : ℕ) : (j:ℝ) ≤ ∑ n ∈ Icc 1 (B j), (n:ℝ)⁻¹ := by
  have h := log_add_one_le_harmonic (B j)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Real.log_le_log (show (0:ℝ) < B j by exact_mod_cast B_pos j)
    (by exact_mod_cast Nat.le_succ (B j) : (B j:ℝ) ≤ ((B j+1:ℕ):ℝ)))
  rw [log_B]
  nlinarith [Real.log_two_gt_d9]

lemma scalar_budget {X q z J j M : ℕ} {s b H : ℝ}
    (hq : 0 < q) (hj : 1 ≤ j) (hjJ : j ≤ J) (hz : z = J^2)
    (budget : q * J^16 ≤ X) (hm : q*M ≤ 2*X)
    (hb : 0 < b) (hub : b ≤ (J:ℝ)^2) (hh : (j:ℝ) ≤ H)
    (count : s ≤ (z:ℝ)+((M:ℝ)/(b*H)+(z:ℝ)^6)) :
    s * ((q:ℝ)*b*j) ≤ 4*X := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have hp := jp.trans_le hh
  have jl : (j:ℝ) ≤ J := by exact_mod_cast hjJ
  have Jp : (1:ℝ) ≤ J := by exact_mod_cast hj.trans hjJ
  have bud : (q:ℝ)*J^16 ≤ X := by exact_mod_cast budget
  have hmass : (q:ℝ)*M ≤ 2*X := by exact_mod_cast hm
  have e1 : (z:ℝ)^6 * ((q:ℝ)*b*j) ≤ X := by
    rw [hz,Nat.cast_pow]
    calc
      _ ≤ ((J:ℝ)^2)^6 * ((q:ℝ)*(J:ℝ)^2*J) := by gcongr
      _ = (q:ℝ)*J^15 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Jp (by decide : 15 ≤ 16)) qp.le).trans bud
  have e0 : (z:ℝ) * ((q:ℝ)*b*j) ≤ X := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) e1
    simpa only [pow_one] using pow_le_pow_right₀ (by
      rw [hz,Nat.cast_pow];exact one_le_pow₀ Jp : 1 ≤ (z:ℝ)) (by decide : 1 ≤ 6)
  have e2 : (M:ℝ)/(b*H) * ((q:ℝ)*b*j) ≤ 2*X := by
    calc
      _ ≤ (M:ℝ)/(b*H)*((q:ℝ)*b*H) := by gcongr
      _ = (q:ℝ)*M := by field_simp
      _ ≤ _ := hmass
  linarith only [e0,e1,e2,mul_le_mul_of_nonneg_right count (show 0 ≤ (q:ℝ)*b*j by positivity)]

end
end CommonOrder.Grid

namespace CommonOrder.Grid
open Finset Sift
open scoped Classical
noncomputable section

variable {k X q j d : ℕ} {I : Finset ℕ}

lemma small_benefit (hj : 1 ≤ j) (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l ≤ B j) :
    benefit I ≤ (B j:ℝ)^2 := by
  have sub : I ⊆ Icc 1 (B j) := fun l h =>
    mem_Icc.mpr ⟨(hi _ h).1.one_le,(hi _ h).2.2⟩
  have hcard : I.card ≤ B j := by simpa using card_le_card sub
  have h : (2:ℝ) ≤ B j := by
    exact_mod_cast (show 2 ≤ B 1 by decide).trans (B_mono.monotone hj)
  unfold benefit
  calc
    _ ≤ 1 + ∑ _ ∈ I, (1:ℝ) := by
      apply add_le_add le_rfl
      exact sum_le_sum fun i u => (inv_lt_one_of_one_lt₀ (by exact_mod_cast
        (hi _ u).1.one_lt : (1:ℝ) < i)).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      nlinarith [show (I.card:ℝ) ≤ B j by exact_mod_cast hcard]

end
end CommonOrder.Grid

namespace PrimeBands

open Finset CommonOrder.Grid CommonOrder.Sift
open scoped Classical
noncomputable section

/-- A mark l excludes the label zero. A nonzero shift h adds a second
excluded label at −h. Marks dividing h have only one excluded label. -/
def active (I : Finset ℕ) (h : ℕ) := I.filter (fun l => ¬ l ∣ h)
def avoids (I : Finset ℕ) (h : ℕ) : Prop := ∀ l ∈ I, ¬ l ∣ h

def freePrimes (I : Finset ℕ) (h X : ℕ) :=
  (Nat.primesLE X).filter fun p => avoids I (p+h)

lemma choose_shift (I : Finset ℕ) (z A h : ℕ) :
    ∃ u ≥ A, ∀ r : ℕ, r.Prime → r ≤ z →
      (r ∈ I → r ∣ u+h) ∧ (r ∉ I → r ∣ u) := by
  have hp (p : ℕ) (h : p ∈ Nat.primesLE z) := (Nat.mem_primesLE.mp h).2
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset (fun r => if r ∈ I then 0 else h)
    id (Nat.primesLE z) (fun p hp' => (hp p hp').ne_zero)
    (fun p ph r rh ne => (Nat.coprime_primes (hp p ph) (hp r rh)).mpr ne)
  have big : A+h ≤ m+primorial z*(A+h) :=
    (Nat.le_mul_of_pos_left _ (primorial_pos _)).trans (Nat.le_add_left _ _)
  let u := m+primorial z*(A+h)-h
  have eq : u+h = m+primorial z*(A+h) := Nat.sub_add_cancel (by omega)
  refine ⟨u,by omega,?_⟩
  intro r pr le
  have hd := dvd_mul_of_dvd_left (pr.dvd_primorial_iff.mpr le) (A+h)
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_left m
  rw [add_zero,←eq] at he
  have hh := he.trans (hm r (Nat.mem_primesLE.mpr ⟨le,pr⟩))
  constructor
  · intro hi
    rw [if_pos hi] at hh
    exact Nat.modEq_zero_iff_dvd.mp hh
  · intro hi
    rw [if_neg hi] at hh
    exact Nat.add_modEq_right_iff.mp hh

lemma count_shift {I : Finset ℕ} {X h z J : ℕ}
    (hz : 2 ≤ z) (hj : J ≤ z) (hJ : 0 < J)
    (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l*J ≤ z) :
    ((freePrimes I h X).card : ℝ) ≤
      z + (((X:ℝ))/(benefit (active I h)*(∑ n ∈ Icc 1 J, (n:ℝ)⁻¹)) + (z:ℝ)^6) := by
  obtain ⟨u,hb,ht⟩ := choose_shift I z (X+1) h
  have hu : 2 ∣ u := (ht 2 Nat.prime_two hz).2 (fun e => (lt_irrefl 2) (hi 2 e).2.1)
  have hx : ∀ l ∈ active I h, Nat.Prime l ∧ ¬l ∣ u := by
    intro l hl
    obtain ⟨hl,hbad⟩ := mem_filter.mp hl
    obtain ⟨hp,_,hm⟩ := hi l hl
    have hlz := (Nat.le_mul_of_pos_right l hJ).trans hm
    exact ⟨hp, fun hdu => hbad ((Nat.dvd_add_iff_right hdu).mpr ((ht l hp hlz).1 hl))⟩
  let T := (range X).filter fun n => (primorial z).Coprime (score 1 u n)
  have sub : freePrimes I h X ⊆ Icc 1 z ∪ T.image (value 1) := by
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    obtain ⟨hxp,pr⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p z with small|large
    · exact mem_union_left _ (mem_Icc.mpr ⟨pr.one_le,small⟩)
    have he : value 1 (p-1) = p := by simp [value,Nat.sub_add_cancel pr.one_le]
    refine mem_union_right _ (mem_image.mpr ⟨p-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩)
    rw [score,he]
    apply Nat.coprime_of_dvd
    intro r hpr hd bad
    have hrz := hpr.dvd_primorial_iff.mp hd
    have hne : ¬ r ∣ p :=
      (hpr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hpr pr).mpr (by omega)))
    have hbp : p ≤ u := by omega
    have hu' := (Nat.modEq_iff_dvd' hbp).mpr ((hpr.dvd_mul.mp bad).resolve_left hne)
    by_cases hr : r ∈ I
    · exact hm r hr (Nat.modEq_zero_iff_dvd.mp
        ((hu'.add_right h).trans (Nat.modEq_zero_iff_dvd.mpr ((ht r hpr hrz).1 hr))))
    · exact hne (Nat.modEq_zero_iff_dvd.mp
        (hu'.trans (Nat.modEq_zero_iff_dvd.mpr ((ht r hpr hrz).2 hr))))
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 : (freePrimes I h X).card ≤ z+T.card := by
    simpa using h1.trans (Nat.add_le_add_left card_image_le _)
  have hp : 0 < ∑ n ∈ Icc 1 J, (n:ℝ)⁻¹ :=
    sum_pos (fun i hi' => inv_pos.mpr (by exact_mod_cast (mem_Icc.mp hi').1 : (0:ℝ) < i))
      ⟨1,mem_Icc.mpr ⟨le_rfl,hJ⟩⟩
  apply le_trans (b:= (z:ℝ)+(T.card:ℝ)) (by exact_mod_cast h2)
  refine add_le_add le_rfl ((finite_sieve (q:=1) (M:=X) (z:=z) hu
    (by simpa using hb) (Nat.coprime_one_left _) (by omega)).trans
      (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos (benefit_pos _) hp) ?_) le_rfl))
  exact denominator (sieve 1 u z X hu) rfl rfl hu hx hj
    (fun l hl => (hi l (mem_filter.mp hl).1).2.2)

def C : ℝ := (B 16:ℝ)*1024
theorem C_pos : 0 < C := mul_pos (by exact_mod_cast B_pos 16) (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The cutoff Y is independent of the shift and of which marks survive. -/
theorem uniform (I : Finset ℕ) (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ X ≥ Y, ∀ h : ℕ,
      ((freePrimes I h X).card:ℝ)*benefit (active I h) ≤ C * X.primeCounting := by
  let a := I.sup id + 1
  refine ⟨B (16*a), B_pos _, ?_⟩
  intro X hy h
  let j := Nat.log 256 X / 16
  have x0 := (B_pos _).trans_le hy
  have hlo : 16*a ≤ Nat.log 256 X := Nat.le_log_of_pow_le (by decide) hy
  have ha : a ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by omega)
  have hj : 1 ≤ j := le_trans (by unfold a; omega) ha
  have hJ : j ≤ B j := by have := basic j hj; omega
  have hJ2 : 2 ≤ B j := by have := basic j hj; omega
  have hv : ∀ l ∈ I, l ≤ B j := by
    intro l hl
    have h' : l ≤ I.sup id := Finset.le_sup (f:=id) hl
    exact h'.trans ((show I.sup id ≤ a by unfold a; omega).trans (ha.trans hJ))
  have hz : 2 ≤ (B j)^2 := by nlinarith
  have ht : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l * B j ≤ (B j)^2 :=
    fun l hl => ⟨(hi _ hl).1,(hi _ hl).2,by rw [sq];exact Nat.mul_le_mul_right _ (hv _ hl)⟩
  have up : B (16*j) ≤ X :=
    (B_mono.monotone (by unfold j; omega : 16*j ≤ Nat.log 256 X)).trans
      (Nat.pow_log_le_self _ x0.ne')
  have dn : X ≤ B (16*j)*B 16 := by
    rw [← B_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 256) X).le.trans
      (B_mono.monotone (by unfold j; omega))
  have room : 1 * B j ^ 16 ≤ X := by
    rw [one_mul, show B j ^ 16 = B (16*j) by unfold B;rw [mul_comm 16 j,pow_mul]]
    exact up
  have hb := small_benefit (I:=active I h) hj (by
    intro l hl
    have hl' := (mem_filter.mp hl).1
    exact ⟨(hi _ hl').1,(hi _ hl').2,hv _ hl'⟩)
  have hs := scalar_budget (M:=X) (by decide : 0 < 1) hj hJ rfl room (by omega)
    (benefit_pos _) hb (harmonic_B j)
    (count_shift (X:=X) (h:=h) hz (by nlinarith) (B_pos _) ht)
  rw [Nat.cast_one,one_mul,← mul_assoc] at hs
  have jpos : (0:ℝ) < j := by exact_mod_cast hj
  have hl := (div_le_iff₀ (by positivity : (0:ℝ) < 16*↑(16*j:ℕ))).mp
    (count_low (16*j) (by omega))
  push_cast at hl
  have hcnt : ((B (16*j)).primeCounting:ℝ) ≤ X.primeCounting :=
    by exact_mod_cast Nat.monotone_primeCounting up
  apply le_of_mul_le_mul_right _ jpos
  calc
    _ ≤ (4:ℝ)*X := hs
    _ ≤ 4*((B (16*j):ℝ)*B 16) := by exact_mod_cast Nat.mul_le_mul_left 4 dn
    _ ≤ 4*((X.primeCounting*(16*(16*(j:ℝ))))*B 16) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hl.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
    _ = _ := by unfold C;ring

end
end PrimeBands

namespace PrimeBands
open Finset
open scoped Classical
noncomputable section

def mass (P : Finset ℕ) := ∑ p ∈ P, (p:ℝ)⁻¹
def band (Y Z : ℕ) := (Nat.primesLE Z).filter fun p => Y < p

lemma mem_band {Y Z p : ℕ} : p ∈ band Y Z ↔ Nat.Prime p ∧ Y < p ∧ p ≤ Z := by
  simp only [band,mem_filter,Nat.mem_primesLE]
  tauto

lemma mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

lemma mass_mono {P Q : Finset ℕ} (h : P ⊆ Q) : mass P ≤ mass Q :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma mass_union {P Q : Finset ℕ} (h : Disjoint P Q) : mass (P ∪ Q) = mass P + mass Q :=
  sum_union h

lemma reach (Y k : ℕ) : ∃ Z ≥ Y, (k:ℝ)/2 ≤ mass (band Y Z) := by
  induction k with
  | zero => exact ⟨Y,le_rfl,by simpa using mass_nonneg (band Y Y)⟩
  | succ k ih =>
    obtain ⟨Z,hz,hm⟩ := ih
    let W : ℕ := 4 ^ ((Z+1).primesBelow.card + 1)
    have he : W.succ.primesBelow \ (Z+1).primesBelow = band Z W := by
      ext p
      simp only [mem_sdiff,Nat.mem_primesBelow,mem_band]
      constructor
      · rintro ⟨⟨h,pr⟩,hx⟩
        exact ⟨pr,by exact Nat.lt_of_not_ge (fun a => hx ⟨by omega,pr⟩),by omega⟩
      · rintro ⟨pr,hl,hr⟩
        exact ⟨⟨by omega,pr⟩,fun hx => (by have := hx.1;omega)⟩
    have hh := one_half_le_sum_primes_ge_one_div (Z+1)
    rw [show (4 ^ ((Z+1).primesBelow.card+1) : ℕ) = W from rfl, he] at hh
    simp only [one_div] at hh
    change (2:ℝ)⁻¹ ≤ mass (band Z W) at hh
    have sub : band Y Z ∪ band Z W ⊆ band Y (max Z W) := by
      intro p h
      simp only [mem_union,mem_band] at h ⊢
      rcases h with ⟨hp,ha,hb⟩|⟨hp,ha,hb⟩ <;> exact ⟨hp,by omega,by omega⟩
    have hd : Disjoint (band Y Z) (band Z W) := by
      rw [disjoint_left]
      intro p h₁ h₂
      exact (not_le_of_gt (mem_band.mp h₂).2.1) (mem_band.mp h₁).2.2
    refine ⟨max Z W, by omega, le_trans ?_ (mass_mono sub)⟩
    rw [mass_union hd]
    push_cast
    linarith

/-- Cut the prime band when its reciprocal mass first reaches L.
The overshoot is bounded independently of the starting point. -/
theorem choose_band (Y L : ℕ) (hl : 0 < L) :
    ∃ Z : ℕ, (L:ℝ) ≤ mass (band Y Z) ∧ mass (band Y Z) ≤ (L:ℝ)+1 := by
  obtain ⟨t,_,ht⟩ := reach Y (2*L)
  have hex : ∃ z, (L:ℝ) ≤ mass (band Y z) := by
    refine ⟨t, ?_⟩
    push_cast at ht
    linarith
  let z := Nat.find hex
  have hz : (L:ℝ) ≤ mass (band Y z) := Nat.find_spec hex
  have pos : 0 < z := by
    by_contra! hc
    have he : band Y z = ∅ := by
      ext p
      simp only [mem_band,notMem_empty,iff_false]
      rintro ⟨_,hy,hp⟩
      omega
    rw [he,mass,sum_empty] at hz
    have : (0:ℝ) < L := by exact_mod_cast hl
    linarith
  have less : mass (band Y (z-1)) < (L:ℝ) :=
    lt_of_not_ge (Nat.find_min hex (by change z-1 < z; omega))
  have sub : band Y z ⊆ insert z (band Y (z-1)) := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
    rcases eq_or_lt_of_le hi with h|h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_band.mpr ⟨pr,lo,by omega⟩))
  have hn : z ∉ band Y (z-1) := fun he => by have := (mem_band.mp he).2.2; omega
  refine ⟨z,hz,(mass_mono sub).trans ?_⟩
  unfold mass
  rw [sum_insert hn]
  have hi : (z:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pos)
  unfold mass at less
  linarith

/-- An elementary finite sieve for the integers missed by an entire prime band. -/
lemma totient_budget (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (1+mass P) * ((∏ p ∈ P, p).totient:ℝ) ≤ (∏ p ∈ P, p : ℕ) := by
  induction P using Finset.induction_on with
  | empty => simp [mass]
  | @insert p P hn ih =>
    have pr := hp p (mem_insert_self _ _)
    have hp' : ∀ q ∈ P, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ P,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q h
      exact (Nat.coprime_primes pr (hp' q h)).mpr (fun e => hn (e.symm ▸ h))
    have h₁ : (1:ℝ) ≤ p := by exact_mod_cast pr.one_le
    have he : mass (insert p P) = (p:ℝ)⁻¹+mass P := sum_insert hn
    rw [he,prod_insert hn,Nat.totient_mul hc,Nat.totient_prime pr,Nat.cast_mul,
        Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_one]
    have base : (1 + ((p:ℝ)⁻¹ + mass P)) * (p-1) ≤ p * (1+mass P) := by
      have h₂ : (p:ℝ)⁻¹*p = 1 := inv_mul_cancel₀ (by linarith)
      linarith only [h₂,mass_nonneg P,show 0 ≤ (p:ℝ)⁻¹ by positivity]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right base (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (ih hp') (Nat.cast_nonneg _))

def uncovered (P : Finset ℕ) (X : ℕ) :=
  (range X).filter fun n => (∏ p ∈ P,p).Coprime n

lemma uncovered_bound {L X : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : L ≤ mass P) (hx : (∏ p ∈ P,p) ≤ X) :
    (L:ℝ)*(uncovered P X).card ≤ 2*(X:ℝ) := by
  let v := ∏ p ∈ P,p
  have hv : 0 < v := prod_pos (fun p h => (hp p h).pos)
  have h := Nat.Ico_filter_coprime_le 0 X hv.ne'
  rw [Nat.zero_add,Nat.Ico_zero_eq_range] at h
  have ha : (uncovered P X).card ≤ v.totient*(X/v+1) := h
  have hb : (L:ℝ)*v.totient ≤ v :=
    (mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 1+mass P)
      (Nat.cast_nonneg _)).trans (totient_budget P hp)
  have hc : v*(X/v+1) ≤ 2*X := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le X v
    change v ≤ X at hx
    omega
  calc
    _ ≤ (L:ℝ)*(v.totient*(↑(X/v:ℕ)+1)) := by exact_mod_cast Nat.mul_le_mul_left L ha
    _ ≤ (v:ℝ)*(↑(X/v:ℕ)+1) := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ _ := by exact_mod_cast hc

lemma covered {n X : ℕ} {P : Finset ℕ} (hn : n < X) (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : n ∉ uncovered P X) : ∃ p ∈ P, p ∣ n := by
  by_contra! h
  exact hc (mem_filter.mpr ⟨mem_range.mpr hn, Nat.coprime_prod_left_iff.mpr
    (fun p hi => (hp _ hi).coprime_iff_not_dvd.mpr (h _ hi))⟩)

end
end PrimeBands

namespace PrimeBands

open Finset CommonOrder.Sift
open scoped Classical
noncomputable section

/-- For fixed cofactor t and fixed offset, at most one lower-band prime r
can make more than half of the marks coincide with zero. -/
def enough (I : Finset ℕ) (D h : ℕ) : Prop :=
  (D:ℝ)*C ≤ benefit (active I h)

def row (P I : Finset ℕ) (X r t h : ℕ) :=
  P.filter fun p => p*r*t ≤ X ∧ avoids I (p + (r+h))

def tally (P R I : Finset ℕ) (X : ℕ) (g : ℕ → ℕ) : ℝ :=
  ∑ t ∈ Icc 1 X, ∑ r ∈ R, ((row P I X r t (g t)).card:ℝ)

lemma exception_unique {R I : Finset ℕ} {D : ℕ}
    (sep : ∀ r ∈ R, ∀ l ∈ I, r < l)
    (many : 2*((D:ℝ)*C) ≤ mass I) (h : ℕ) :
    (R.filter fun r => ¬ enough I D (r+h)).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  obtain ⟨hr,er⟩ := mem_filter.mp hr
  obtain ⟨hs,es⟩ := mem_filter.mp hs
  by_contra hn
  have sub : I ⊆ active I (r+h) ∪ active I (s+h) := by
    intro l hl
    by_cases a : l ∣ r+h
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hl,?_⟩
      intro b
      have eq : r ≡ s [MOD l] :=
        Nat.ModEq.add_right_cancel (Nat.ModEq.refl h) ((Nat.modEq_zero_iff_dvd.mpr a).trans
          (Nat.modEq_zero_iff_dvd.mpr b).symm)
      exact hn (eq.eq_of_lt_of_lt (sep _ hr _ hl) (sep _ hs _ hl))
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,a⟩)
  have hle := (mass_mono sub).trans (show
      mass (active I (r+h) ∪ active I (s+h)) ≤ mass (active I (r+h))+mass (active I (s+h)) by
    have add : mass (active I (r+h) ∪ active I (s+h)) + mass (active I (r+h) ∩ active I (s+h)) =
        mass (active I (r+h)) + mass (active I (s+h)) := sum_union_inter
    have hn := mass_nonneg (active I (r+h) ∩ active I (s+h))
    unfold mass at *
    linarith only [add,hn])
  unfold enough benefit at er es
  unfold mass at hle many
  linarith only [hle,many,lt_of_not_ge er,lt_of_not_ge es]

/-- On a good row, apply the prime sieve at the actual endpoint. The
constant Y is charged only when the row could be nonempty. -/
def cost (X a t : ℕ) : ℝ := if a*t ≤ X then 1 else 0

lemma cost_nn (X a t : ℕ) : 0 ≤ cost X a t := by unfold cost;split <;> norm_num

lemma cost_sum {a : ℕ} (ha : 0 < a) (X : ℕ) :
    ∑ t ∈ Icc 1 X, cost X a t ≤ (X:ℝ) / a := by
  have sub : (Icc 1 X).filter (fun t => a*t ≤ X) ⊆ Icc 1 (X/a) := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])⟩
  unfold cost
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.cast_div_le)

def fee (P : Finset ℕ) (X r t : ℕ) := ∑ p ∈ P, cost X (p*r) t

lemma fee_card (P : Finset ℕ) (X r t : ℕ) :
    fee P X r t = ((P.filter (fun p => p*r*t ≤ X)).card:ℝ) := by
  simp [fee,cost]

lemma fee_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) {r : ℕ}
    (hr : 0 < r) (X : ℕ) :
    ∑ t ∈ Icc 1 X, fee P X r t ≤ mass P * (X / (r:ℝ)) := by
  unfold fee mass
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro p h
  have ph := (hp p h).pos
  refine (cost_sum (Nat.mul_pos ph hr) X).trans ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

def price (P : Finset ℕ) (X Y r t : ℕ) : ℝ :=
  Y * cost X (Y*r) t + fee P X r t

lemma price_nn (P : Finset ℕ) (X Y r t : ℕ) : 0 ≤ price P X Y r t :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cost_nn _ _ _))
    (sum_nonneg fun _ _ => cost_nn _ _ _)

lemma all_prices {P R : Finset ℕ} {Y : ℕ} (hy : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : ∀ r ∈ R, Nat.Prime r) (X : ℕ) :
    ∑ t ∈ Icc 1 X, ∑ r ∈ R, price P X Y r t ≤
      (1+mass P)*mass R*X := by
  rw [sum_comm]
  unfold mass
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro r h
  have pos := (hr r h).pos
  unfold price
  rw [sum_add_distrib,←mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (cost_sum (Nat.mul_pos hy pos) X) (Nat.cast_nonneg Y)) (fee_bound hp pos X)).trans ?_
  rw [Nat.cast_mul]
  unfold mass
  exact le_of_eq (by field_simp)

def SieveBound (I : Finset ℕ) (Y : ℕ) : Prop :=
  ∀ x ≥ Y, ∀ h : ℕ,
    ((freePrimes I h x).card : ℝ)*benefit (active I h) ≤ C * x.primeCounting

lemma on_good {I : Finset ℕ} {D X Y Z r t h : ℕ} (hs : SieveBound I Y)
    (hr : 0 < r) (ht : 0 < t) (hok : enough I D (r+h)) :
    (D:ℝ) * (row (band Y Z) I X r t h).card ≤ price (band Y Z) X Y r t := by
  let A := row (band Y Z) I X r t h
  by_cases hA : A.Nonempty
  · let x := min Z (X/(r*t))
    have key (p : ℕ) (hp : p ∈ A) : p ≤ x ∧ Y < p := by
      obtain ⟨hb,he,_⟩ := mem_filter.mp hp
      obtain ⟨_,lo,hi⟩ := mem_band.mp hb
      rw [mul_assoc] at he
      exact ⟨le_min hi ((Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)).mpr he),lo⟩
    obtain ⟨p,hp⟩ := hA
    have hx : Y ≤ x := (key p hp).2.le.trans (key p hp).1
    have sub : A ⊆ freePrimes I (r+h) x := by
      intro v hv
      obtain ⟨hb,_,hn⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(key _ hv).1,(mem_band.mp hb).1⟩,hn⟩
    have dh : (D:ℝ)*A.card ≤ x.primeCounting := by
      apply le_of_mul_le_mul_left _ C_pos
      calc
        _ = (A.card:ℝ)*(D*C) := by ring
        _ ≤ ((freePrimes I (r+h) x).card:ℝ)*benefit (active I (r+h)) :=
          mul_le_mul (by exact_mod_cast card_le_card sub) hok
            (mul_nonneg (Nat.cast_nonneg _) C_pos.le) (Nat.cast_nonneg _)
        _ ≤ _ := hs _ hx _
    have cheap (i : ℕ) (hi : i ≤ x) : i*r*t ≤ X := by
      rw [mul_assoc]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)).mp (le_trans hi (min_le_right _ _))
    have sub₂ : Nat.primesLE x ⊆ Icc 1 Y ∪ (band Y Z).filter (fun i => i*r*t ≤ X) := by
      intro i hi
      obtain ⟨hix,hip⟩ := Nat.mem_primesLE.mp hi
      rcases le_or_gt i Y with lo|lo
      · exact mem_union_left _ (mem_Icc.mpr ⟨hip.one_le,lo⟩)
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_band.mpr ⟨hip,lo,hix.trans (min_le_left _ _)⟩,cheap _ hix⟩)
    have h₁ := (card_le_card sub₂).trans (card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc,Nat.add_sub_cancel] at h₁
    apply dh.trans
    rw [price,fee_card,cost,if_pos (cheap Y hx),mul_one]
    exact_mod_cast h₁
  · have az : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hA)
    change (D:ℝ) * A.card ≤ _
    rw [az,Nat.cast_zero,mul_zero]
    exact price_nn _ _ _ _ _

end
end PrimeBands

namespace PrimeBands
open Finset CommonOrder.Sift
open scoped Classical
noncomputable section

/-- At most one exceptional choice of r needs the crude bound for any t.
For that choice, replace r by its lower bound A before summing over t. -/
theorem bound_tally {R I : Finset ℕ} {D Y Z A : ℕ}
    (hr : ∀ r ∈ R, Nat.Prime r) (ha : 0 < A) (low : ∀ r ∈ R, A ≤ r)
    (sep : ∀ r ∈ R, ∀ l ∈ I, r < l)
    (many : 2*((D:ℝ)*C) ≤ mass I)
    (hy : 0 < Y) (hs : SieveBound I Y)
    (X : ℕ) (g : ℕ → ℕ) :
    (D:ℝ)*tally (band Y Z) R I X g ≤
      (1+mass (band Y Z))*mass R*X + D*(mass (band Y Z)*(X/(A:ℝ))) := by
  let P := band Y Z
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_band.mp h).1
  have unit (t : ℕ) (ht : t ∈ Icc 1 X) :
      (D:ℝ)*(∑ r ∈ R, ((row P I X r t (g t)).card:ℝ)) ≤
        (∑ r ∈ R, price P X Y r t) + D*fee P X A t := by
    let E := R.filter fun r => ¬ enough I D (r+g t)
    have few : E.card ≤ 1 := exception_unique sep many (g t)
    have trivial (r : ℕ) (h : r ∈ R) :
        ((row P I X r t (g t)).card:ℝ) ≤ fee P X A t := by
      rw [fee_card]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p h'
      obtain ⟨hp',hm,_⟩ := mem_filter.mp h'
      exact mem_filter.mpr ⟨hp',le_trans (Nat.mul_le_mul_right t
        (Nat.mul_le_mul_left p (low r h))) hm⟩
    have nonneg : 0 ≤ fee P X A t := sum_nonneg fun _ _ => cost_nn _ _ _
    have allowance :
        (∑ r ∈ R, if ¬ enough I D (r+g t) then (D:ℝ)*fee P X A t else 0) ≤
          (D:ℝ)*fee P X A t := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      change (E.card:ℝ) * _ ≤ _
      exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) nonneg)
        (by exact_mod_cast few)
    rw [mul_sum]
    refine le_trans ?_ (add_le_add le_rfl allowance)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro r h
    by_cases he : enough I D (r+g t)
    · rw [if_neg (not_not.mpr he),add_zero]
      exact on_good hs (hr _ h).pos (mem_Icc.mp ht).1 he
    · rw [if_pos he]
      exact le_trans (mul_le_mul_of_nonneg_left (trivial r h) (Nat.cast_nonneg D))
        (le_add_of_nonneg_left (price_nn _ _ _ _ _))
  unfold tally
  rw [mul_sum]
  refine le_trans (sum_le_sum unit) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (all_prices hy hp hr X)
    (mul_le_mul_of_nonneg_left (fee_bound hp ha X) (Nat.cast_nonneg D))

/-- A number that has a factor in each outside band is represented
by some triple p,r,t. Counting all such representations is an upper bound. -/
theorem bound_pool {P R I : Finset ℕ}
    (hr : ∀ r ∈ R, Nat.Prime r) (hp : ∀ p ∈ P, Nat.Prime p)
    (diff : ∀ r ∈ R, ∀ p ∈ P, r < p)
    (X : ℕ) (S : Finset ℕ) (g : ℕ → ℕ)
    (hx : ∀ n ∈ S, 0 < n ∧ n < X)
    (hg : ∀ p ∈ P, ∀ r ∈ R, ∀ t : ℕ, 0 < t → p*r*t ∈ S →
      avoids I (p+(r+g t))) :
    (S.card:ℝ) ≤ (uncovered R X).card + (uncovered P X).card +
      tally P R I X g := by
  let M (t r : ℕ) := (row P I X r t (g t)).image fun p => p*r*t
  have sub : S ⊆ (uncovered R X ∪ uncovered P X) ∪
      (Icc 1 X).biUnion (fun t => R.biUnion (M t)) := by
    intro n hn
    obtain ⟨hnp,hnX⟩ := hx _ hn
    by_cases he : n ∈ uncovered R X ∪ uncovered P X
    · exact mem_union_left _ he
    obtain ⟨r,hR,dR⟩ := covered hnX hr (fun u => he (mem_union_left _ u))
    obtain ⟨p,hP,dP⟩ := covered hnX hp (fun u => he (mem_union_right _ u))
    have cop : p.Coprime r := (Nat.coprime_primes (hp _ hP) (hr _ hR)).mpr
      (ne_of_gt (diff r hR p hP))
    obtain ⟨t,ht⟩ := cop.mul_dvd_of_dvd_of_dvd dP dR
    have ht0 : 0 < t := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ht;omega)
    have htX : t ≤ X := (Nat.le_of_dvd hnp (show t ∣ n by
      rw [ht]; exact dvd_mul_left _ _)).trans hnX.le
    refine mem_union_right _ (mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht0,htX⟩,
      mem_biUnion.mpr ⟨r,hR,mem_image.mpr ⟨p,mem_filter.mpr ⟨hP,?_,?_⟩,ht.symm⟩⟩⟩)
    · exact ht ▸ hnX.le
    · exact hg p hP r hR t ht0 (ht ▸ hn)
  have hrows : ((Icc 1 X).biUnion (fun t => R.biUnion (M t))).card ≤
      ∑ t ∈ Icc 1 X, ∑ r ∈ R, (row P I X r t (g t)).card := by
    apply le_trans card_biUnion_le
    apply sum_le_sum
    intro t _
    exact le_trans card_biUnion_le (sum_le_sum (fun r _ => card_image_le))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hrows))
  unfold tally
  exact_mod_cast h

end
end PrimeBands

namespace PrimeBands
open Finset CommonOrder.Sift
open scoped Classical
noncomputable section

/-- The common multiplier t is fixed before looking at the labels.
The parameter b asks for the additive label −b modulo l. -/
def Full (P R S : Finset ℕ) (t l : ℕ) : Prop :=
  ∀ b : ℕ, ∃ p ∈ P, ∃ r ∈ R, p*r*t ∈ S ∧ l ∣ p+(r+b)

/-- Independent omitted labels at the different marks for each t can
be treated as a single shift, still depending arbitrarily on t. -/
theorem choose_offsets {P R I S : Finset ℕ}
    (hi : ∀ l ∈ I, Nat.Prime l)
    (hm : ¬ ∃ t : ℕ, 0 < t ∧ ∃ l ∈ I, Full P R S t l) :
    ∃ g : ℕ → ℕ, ∀ p ∈ P, ∀ r ∈ R, ∀ t : ℕ, 0 < t → p*r*t ∈ S →
      avoids I (p+(r+g t)) := by
  have one (t : ℕ) : ∃ h : ℕ, ∀ p ∈ P, ∀ r ∈ R, 0 < t → p*r*t ∈ S →
      avoids I (p+(r+h)) := by
    have missing (l : ℕ) : ∃ b : ℕ, l ∈ I → 0 < t →
        ∀ p ∈ P, ∀ r ∈ R, p*r*t ∈ S → ¬ l ∣ p+(r+b) := by
      by_cases hl : l ∈ I
      · by_cases ht : 0 < t
        · have h : ¬ Full P R S t l := fun hf => hm ⟨t,ht,l,hl,hf⟩
          unfold Full at h
          push Not at h
          obtain ⟨b,hb⟩ := h
          exact ⟨b,fun _ _ => hb⟩
        · exact ⟨0,fun _ e => (ht e).elim⟩
      · exact ⟨0,fun e => (hl e).elim⟩
    choose b hb using missing
    obtain ⟨h,hh⟩ := Nat.chineseRemainderOfFinset b id I (fun l hl => (hi l hl).ne_zero)
      (fun p ph r rh ne => (Nat.coprime_primes (hi p ph) (hi r rh)).mpr ne)
    refine ⟨h,?_⟩
    intro p hp r hr ht hx l hl
    have he : h ≡ b l [MOD l] := hh l hl
    exact fun hd => hb l hl ht p hp r hr hx (Nat.modEq_zero_iff_dvd.mp
      (((he.add_left r).add_left p).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  choose g hg using one
  exact ⟨g,fun p hp r hr t ht h => hg t p hp r hr ht h⟩

lemma scalar {F X U V T : ℝ} (hf : 0 < F) (hx : 0 ≤ X) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h₁ : 1+U ≤ F) (h₂ : V ≤ F)
    (h : F^3*T ≤ (1+U)*V*X + F^3*(U*(X/F^2))) :
    F*T ≤ 2*X := by
  have a : (1+U)*V*X ≤ F*F*X := by gcongr
  have b : F^3*(U*(X/F^2)) ≤ F^2*X := by
    calc
      _ ≤ F^3*(F*(X/F^2)) := by
        have : U ≤ F := by linarith
        gcongr
      _ = _ := by field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hf 2)
  calc
    _ = F^3*T := by ring
    _ ≤ _ := h
    _ ≤ _ := add_le_add a b
    _ = _ := by ring

/-- Uniform count for arbitrary sets missing at least one label at every
cofactor and every mark. -/
theorem sparse {L X Y Z : ℕ} {R I S : Finset ℕ}
    (hl : 0 < L) (hy : 0 < Y)
    (hr : ∀ r ∈ R, Nat.Prime r)
    (lo : ∀ r ∈ R, (L+2)^2 ≤ r)
    (mid : ∀ r ∈ R, ∀ l ∈ I, r < l)
    (hi : ∀ l ∈ I, Nat.Prime l)
    (high : ∀ r ∈ R, r ≤ Y)
    (many : 2*((((L+2)^3:ℕ):ℝ)*C) ≤ mass I)
    (hs : SieveBound I Y)
    (wr : (L:ℝ) ≤ mass R ∧ mass R ≤ (L:ℝ)+1)
    (wp : (L:ℝ) ≤ mass (band Y Z) ∧ mass (band Y Z) ≤ (L:ℝ)+1)
    (hx₁ : (∏ r ∈ R,r) ≤ X) (hx₂ : (∏ p ∈ band Y Z,p) ≤ X)
    (hx : ∀ n ∈ S, 0 < n ∧ n < X)
    (hm : ¬ ∃ t : ℕ, 0 < t ∧ ∃ l ∈ I, Full (band Y Z) R S t l) :
    L * S.card ≤ 6*X := by
  obtain ⟨g,hg⟩ := choose_offsets hi hm
  have pr : ∀ p ∈ band Y Z, Nat.Prime p := fun p h => (mem_band.mp h).1
  have pair : ∀ r ∈ R, ∀ p ∈ band Y Z, r < p :=
    fun r h p u => (high r h).trans_lt (mem_band.mp u).2.1
  have c := bound_pool hr pr pair X S g hx hg
  have t := bound_tally (Z:=Z) hr (by positivity : 0 < (L+2)^2) lo mid many hy hs X g
  push_cast at t
  have t' := scalar (by positivity : (0:ℝ) < L+2) (Nat.cast_nonneg X)
    (mass_nonneg (band Y Z)) (mass_nonneg R) (by linarith [wp.2]) (by linarith [wr.2]) t
  have tn : 0 ≤ tally (band Y Z) R I X g :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have cr := uncovered_bound hr wr.1 hx₁
  have cp := uncovered_bound pr wp.1 hx₂
  have result : (L:ℝ) * S.card ≤ 6*(X:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg L),t',tn,cr,cp]
  exact_mod_cast result

/-- A density theorem for arbitrary finite sets, with no arithmetic
function or sequence in its hypotheses. Three finite prime bands and a
threshold are chosen before X or S. At one cofactor the sums of the two
outside factors cover every label at one of the intermediate primes. -/
theorem dense (K A : ℕ) :
    ∃ P R I : Finset ℕ, ∃ M : ℕ,
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ r ∈ R, Nat.Prime r ∧ A < r) ∧
      (∀ l ∈ I, Nat.Prime l ∧ A < l) ∧
      (∀ r ∈ R, ∀ l ∈ I, r < l) ∧ (∀ l ∈ I, ∀ p ∈ P, l < p) ∧
      ∀ X ≥ M, ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n < X) → X ≤ K*S.card →
        ∃ t : ℕ, 0 < t ∧ ∃ l ∈ I, Full P R S t l := by
  let L := 6*K+1
  have hl : 0 < L := by unfold L;omega
  obtain ⟨V,wr⟩ := choose_band (A+(L+2)^2) L hl
  let R := band (A+(L+2)^2) V
  have hd : 0 < 2*((((L+2)^3:ℕ):ℝ)*C) := by have := C_pos;positivity
  obtain ⟨W,hw⟩ := exists_nat_ge (2*((((L+2)^3:ℕ):ℝ)*C))
  have hw0 : 0 < W := by exact_mod_cast hd.trans_le hw
  obtain ⟨U,wi⟩ := choose_band (V+A+2) W hw0
  let I := band (V+A+2) U
  have hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l := by
    intro l h
    obtain ⟨p,lt,_⟩ := mem_band.mp h
    exact ⟨p,by omega⟩
  obtain ⟨Y₀,hy₀,hs₀⟩ := uniform I hi
  let Y := Y₀+U+V
  have hy : 0 < Y := by unfold Y;omega
  have hs : SieveBound I Y := fun x hx => hs₀ x (by unfold Y at hx;omega)
  obtain ⟨Z,wp⟩ := choose_band Y L hl
  let P := band Y Z
  have hr : ∀ r ∈ R, Nat.Prime r := fun r h => (mem_band.mp h).1
  have mid : ∀ r ∈ R, ∀ l ∈ I, r < l := by
    intro r hr' l hl'
    have := (mem_band.mp hr').2.2
    have := (mem_band.mp hl').2.1
    omega
  let M := 1 + (∏ r ∈ R,r) + (∏ p ∈ P,p)
  refine ⟨P,R,I,M,fun p h => (mem_band.mp h).1,?_,?_,mid,?_,?_⟩
  · intro r h
    have := (mem_band.mp h).2.1
    exact ⟨hr r h,by omega⟩
  · intro l h
    have := (mem_band.mp h).2.1
    exact ⟨(hi l h).1,by omega⟩
  · intro l u p v
    have := (mem_band.mp u).2.2
    have lt : Y < p := (mem_band.mp v).2.1
    unfold Y at lt
    omega
  intro X hx S hin hden
  by_contra no
  have low : ∀ r ∈ R, (L+2)^2 ≤ r := by
    intro r h
    have := (mem_band.mp h).2.1
    omega
  have high : ∀ r ∈ R, r ≤ Y := by
    intro r h
    have := (mem_band.mp h).2.2
    unfold Y
    omega
  have h₁ : (∏ r ∈ R,r) ≤ X := by unfold M at hx;omega
  have h₂ : (∏ p ∈ P,p) ≤ X := by unfold M at hx;omega
  have ub := sparse hl hy hr low mid (fun l u => (hi l u).1) high (hw.trans wi.1)
    hs wr wp h₁ h₂ hin no
  unfold L at ub
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at ub
  have hxpos : 0 < X := by unfold M at hx;omega
  have hpos : 0 < S.card := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at hden;omega
  omega

end
end PrimeBands

namespace PrimeBands
open OMA.S_oeis_a370047 Finset
open scoped Classical

lemma sum_at_product {p r t : ℕ} (hp : p.Prime) (hr : r.Prime) (ht : 0 < t) :
    sopfr (p*r*t) = p + (r+sopfr t) := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hp.ne_zero hr.ne_zero) ht.ne').sum_eq,
      List.sum_append, (Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).sum_eq,
      List.sum_append,Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hr]
  simp [add_assoc]

/-- Uniform in every offset function unchanged by multiplying by one
prime from each of the two outside bands. A constant offset is one example. -/
theorem shifted (K A : ℕ) :
    ∃ P R I : Finset ℕ, ∃ M : ℕ,
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ r ∈ R, Nat.Prime r ∧ A < r) ∧
      (∀ l ∈ I, Nat.Prime l ∧ A < l) ∧
      (∀ r ∈ R, ∀ l ∈ I, r < l) ∧ (∀ l ∈ I, ∀ p ∈ P, l < p) ∧
      ∀ X ≥ M, ∀ f : ℕ → ℕ, (∀ p ∈ P, ∀ r ∈ R, ∀ t : ℕ, 0 < t →
        f (p*r*t) = f t) →
        K * ((range X).filter fun n => 0 < n ∧ avoids I (sopfr n + f n)).card < X := by
  obtain ⟨P,R,I,M,hp,hr,hi,h₁,h₂,h⟩ := dense K A
  refine ⟨P,R,I,M,hp,hr,hi,h₁,h₂,?_⟩
  intro X hx f hf
  let S := (range X).filter fun n => 0 < n ∧ avoids I (sopfr n + f n)
  have hs : ∀ n ∈ S, 0 < n ∧ n < X := by
    intro n hn
    exact ⟨(mem_filter.mp hn).2.1,mem_range.mp (mem_filter.mp hn).1⟩
  by_contra! hden
  obtain ⟨t,ht,l,hl,hit⟩ := h X hx S hs hden
  obtain ⟨p,hP,r,hR,hm,hd⟩ := hit (sopfr t + f t)
  have skip := (mem_filter.mp hm).2.2 l hl
  rw [sum_at_product (hp p hP) (hr r hR).1 ht, hf p hP r hR t ht,
    add_assoc,add_assoc] at skip
  exact skip hd

/-- The exact estimate even if all marked primes must exceed a prescribed
lower bound A. This includes shifts by an arbitrary constant. -/
theorem fixed_shifts (K A : ℕ) :
    ∃ I : Finset ℕ, ∃ M : ℕ, (∀ l ∈ I, Nat.Prime l ∧ A < l) ∧
      ∀ X ≥ M, ∀ b : ℕ,
        K * ((range X).filter fun n => 0 < n ∧ avoids I (sopfr n + b)).card < X := by
  obtain ⟨P,R,I,M,_,_,hi,_,_,h⟩ := shifted K A
  exact ⟨I,M,hi,fun X hx b => h X hx (fun _ => b) (by intros; rfl)⟩

end PrimeBands

open OMA.S_oeis_a370047 Finset in
theorem OMA.solution : OMA.R_oeis_a370047_R1_H2_R1.H2 := by
  classical
  intro K
  obtain ⟨I,M,hi,h⟩ := PrimeBands.fixed_shifts K 2
  let B := max 2 (I.sup id)
  refine ⟨B,M,?_⟩
  intro X hx
  apply lt_of_le_of_lt _ (h X hx 0)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hn,hl⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,?_,?_⟩
  · by_contra! he
    have h₀ : sopfr n = 0 := by simp [sopfr, Nat.eq_zero_of_le_zero he]
    rw [h₀,Nat.minFac_zero] at hl
    exact (not_le_of_gt hl) (le_max_left _ _)
  intro l hu hd
  rw [add_zero] at hd
  have hle : l ≤ B := (Finset.le_sup (f:=id) hu).trans (le_max_right _ _)
  exact (not_le_of_gt hl) ((Nat.minFac_le_of_dvd (hi l hu).1.two_le hd).trans hle)
