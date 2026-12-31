import OMAStatements.S_mo_474015
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Intervals
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/- Proof of the simultaneous lower bound for the three cube roots of 2.
Research and formalization by qtyan0721 with OpenAI Codex (GPT-6).

Problem posed by Jakub Konieczny. https://mathoverflow.net/questions/474015
Formal target OMA.S_mo_474015.main. https://github.com/lefttosolve2/open-math-agents/pull/30037

Prior formal work used here
* mwiederrecht, reduction and algebraic splitting criterion, with the Vieta observation
  credited to bepolabs. https://github.com/lefttosolve2/open-math-agents/pull/137138
* wqty123, lower density of split primes, upstream blob 18b51df3c3d1d6700bd75dd54811204991a33b6c.
  https://github.com/lefttosolve2/open-math-agents/pull/221785
  Adapted from irreg, https://github.com/lefttosolve2/open-math-agents/pull/188847
  The earlier analytic credits and notices are preserved in the body, including
  Alex Kontorovich, Terence Tao and contributors, PrimeNumberTheoremAnd, commit 55270df807.
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd

Analytic method and Lean dependencies
* Entin and ChatGPT 6.3 Astra, Hexagon 2612.04302v2, sections 4 to 8.
  https://hexagonmath.org/pdf/2612.04302v2
  The direction averaging, sieve and differencing are motivated by this work.
* Youngmin Lee, Explicit bounds for large prime factors of values of irreducible polynomials.
  https://arxiv.org/abs/2612.42998
  Section 3 motivates the use of differencing and cancellation over prime fields.
  The earlier local prototype used PrimeFactors-Lean. This proof instead gives
  its own two-shift argument and finite-field proof using half traces. No
  PrimeFactors-Lean source or compiled artifacts are imported or bundled.
* Classical background: Stepanov's method and the L-function proof of the
  rational additive character bound. See also Moreno and Moreno (1991),
  Exponential sums and Goppa codes, and Yuan and Ding (2006), Lemma 9.
  These estimates are proved in the required special case below.

Guide to the proof
1. Prior work supplies split-prime density. We bound the exceptional primes
   with a small cube root using a sieve on lines in varying directions.
2. Square factors and bad lines are counted separately. On progressions,
   two periodic factors disappear by a Gram matrix argument (PairShift.twice).
3. BoxFourier.FourBound records the exact complete sum needed. HalfTrace.four
   proves it below. Over a field of order D squared, trace splits into two
   halves. The auxiliary polynomial of HalfTrace.stepanov bounds every fibre.
4. The logarithmic derivative weight on monic polynomials gives a finite
   L-polynomial by translation (kill). Marking irreducible prime powers
   gives the recurrence. Frobenius orbits identify its power sums with
   the extension sums. The spectral argument only uses even extensions.
Released under Apache-2.0, with earlier credits retained.
-/
-- Module Fejer
section
/- A finite positive test for an interval. All nonconstant moments are one-sided.
   qtyan0721 with OpenAI Codex, 30 December 2026. -/
namespace CosWindow
open Finset Real
open scoped Classical
noncomputable section
variable {α : Type*}

set_option maxHeartbeats 2800000 in
def kernel (N : ℕ) (z : ℝ) :=
  ∑ j ∈ range N, ∑ k ∈ range N, cos (j*z-k*z)

set_option maxHeartbeats 2800000 in
theorem positiveKernel (N : ℕ) (z : ℝ) : 0 ≤ kernel N z := by
  have h : kernel N z = (∑ j ∈ range N, cos (j*z))^2 +
      (∑ j ∈ range N, sin (j*z))^2 := by
    unfold kernel
    simp only [cos_sub, sum_add_distrib, sq, sum_mul, mul_sum]
    simp only [mul_comm]
  rw [h]
  positivity

set_option maxHeartbeats 2800000 in
theorem high {M : ℕ} {z : ℝ} (hz : M*|z| ≤ 1) :
    ((M:ℝ)+1)^2 / 2 ≤ kernel (M+1) z := by
  have hb : (∑ _j ∈ range (M+1), ∑ _k ∈ range (M+1), (1:ℝ)/2) =
      ((M:ℝ)+1)^2/2 := by simp; ring
  rw [← hb]
  refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  have hj' : (j:ℝ) ≤ M := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj))
  have hk' : (k:ℝ) ≤ M := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))
  have hd : |(j:ℝ)-k| ≤ M := abs_le.mpr (by
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k])
  have hh : |j*z-k*z| ≤ 1 := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg z)).trans hz
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  linarith only [hs,one_sub_sq_div_two_le_cos (x:=j*z-k*z)]

set_option maxHeartbeats 2800000 in
def Upper (T : Finset α) (w f : α → ℝ) (K : ℕ) (A E : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ E ∧ (∀ x ∈ T, 0 ≤ w x) ∧ (∑ x ∈ T, w x) ≤ A ∧
  ∀ h : ℕ, 1 ≤ h → h ≤ K → ∑ x ∈ T, w x * cos (h*f x) ≤ E

variable {T : Finset α} {w f : α → ℝ} {K M : ℕ} {A E : ℝ}

set_option maxHeartbeats 2800000 in
theorem offDiag (hu : Upper T w f K A E) {j k : ℕ} (hj : j ≤ K) (hk : k ≤ K)
    (hn : j ≠ k) : ∑ x ∈ T, w x * cos (j*f x-k*f x) ≤ E := by
  rcases lt_or_gt_of_ne hn with h|h
  · refine le_trans ?_ (hu.2.2.2.2 (k-j) (by omega) (by omega))
    exact le_of_eq (sum_congr rfl fun x _ => by rw [Nat.cast_sub h.le,sub_mul,←neg_sub,cos_neg])
  · refine le_trans ?_ (hu.2.2.2.2 (j-k) (by omega) (by omega))
    exact le_of_eq (sum_congr rfl fun x _ => by rw [Nat.cast_sub h.le,sub_mul])

set_option maxHeartbeats 2800000 in
theorem total (hu : Upper T w f K A E) (hm : M ≤ K) :
    ∑ x ∈ T, w x * kernel (M+1) (f x) ≤ ((M:ℝ)+1)*A+((M:ℝ)+1)^2*E := by
  unfold kernel
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (M+1), (A+((M:ℝ)+1)*E) := by
      apply sum_le_sum
      intro j hj
      rw [sum_comm]
      calc
        _ ≤ ∑ k ∈ range (M+1), ((if j = k then A else 0) + E) := by
          refine sum_le_sum fun k hk => ?_
          by_cases h : j = k
          · subst k
            simp only [if_true,sub_self,cos_zero,mul_one]
            exact hu.2.2.2.1.trans (le_add_of_nonneg_right hu.2.1)
          · rw [if_neg h,zero_add]
            exact offDiag hu ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hm)
              ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hm) h
        _ = _ := by rw [sum_add_distrib]; simp [hj]
    _ = _ := by simp; ring

set_option maxHeartbeats 2800000 in
theorem count (hu : Upper T w f K A E) {δ : ℝ} (hd : 0 < δ) (hK : 1 ≤ K*δ)
    (p : α → Prop) [DecidablePred p] (hc : ∀ x ∈ T, p x → 1 ≤ w x ∧ |f x| ≤ 8*δ) :
    ((T.filter p).card : ℝ) ≤ 16*δ*A + 2*E := by
  let M := ⌊1/(8*δ)⌋₊
  have hm : (M:ℝ) ≤ 1/(8*δ) := Nat.floor_le (by positivity)
  have ht : M ≤ K := by
    have hs : 1/(8*δ) ≤ (K:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith only [hK])
    exact_mod_cast hm.trans hs
  have hd' : 1 ≤ ((M:ℝ)+1)*(8*δ) :=
    ((div_lt_iff₀ (show 0 < 8*δ by positivity)).mp (Nat.lt_floor_add_one (1/(8*δ)))).le
  have htot := total hu ht
  have hb : ((T.filter p).card : ℝ) * (((M:ℝ)+1)^2/2) ≤ ∑ x ∈ T, w x * kernel (M+1) (f x) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply (sum_le_sum (g:=fun x => w x * kernel (M+1) (f x)) ?_).trans
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset p T)
        (fun x hx _ => mul_nonneg (hu.2.2.1 x hx) (positiveKernel _ _))
    intro x hx
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := hc x hx hpx
    have h3 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)).trans
      ((le_div_iff₀ (by positivity : 0 < 8*δ)).mp hm)
    exact (high h3).trans (le_mul_of_one_le_left (positiveKernel _ _) h1)
  have ha := mul_le_mul_of_nonneg_right hd' (mul_nonneg
    (show 0 ≤ (M:ℝ)+1 by positivity) hu.1)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((M:ℝ)+1)^2/2)
  linarith only [hb,htot,ha]

end
end CosWindow
end


-- Module OMAReductions.R_mo_474015_R1
section
namespace OMA.R_mo_474015_R1

open Polynomial

/-!
# Reduction of `mo-474015` (Small Cube Roots of 2 Modulo Primes)

We prove a structural and analytic-density reduction (`H1 → H2 → main`) of MO 474015:
1. **Exact Splitting Criterion (`splits_X_cube_sub_two_iff`):** For every prime `p > 3`,
   `((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ↔ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2`,
   eliminating `Polynomial.Splits` completely from both subgoals.
2. **Exact Vieta Dichotomy & Upper Ceiling (`roots_sum_dichotomy`, `exists_root_lt_two_thirds_p`):**
   Formalizing the observation of `@bepolabs` (note #468653), for every prime `p > 3` where
   `X^3 - 2` splits, the three roots `r₁, r₂, r₃ : ZMod p` are pairwise distinct, nonzero, and
   satisfy `r₁.val + r₂.val + r₃.val ∈ {p, 2 * p}`, which unconditionally forces the smallest
   root to satisfy `a.val < (2 / 3) * p` (so no `ε ≥ 2 / 3` can work).
3. **Analytic-Density Reduction (`H1 → H2 → main`):**
   - `H1`: Classical Chebotarev density lower bound for the splitting field `ℚ(∛2, ζ_3)`
     (true density `1 / 6 > 1 / 12`), stating `Nat.primeCounting x ≤ 12 * |S(x)|` for all large `x`.
   - `H2`: Open small-root non-concentration core (expected density `≤ ε / 2`), stating that
     for some `ε > 0`, `13 * |B(ε, x)| ≤ Nat.primeCounting x` for arbitrarily large `x`.
-/

/-- The polynomial `X^3 - C 2` over a nontrivial ring is monic of degree `3`. -/
lemma X_cube_sub_two_monic_and_degree {R : Type*} [CommRing R] [Nontrivial R] :
    ((X : Polynomial R) ^ 3 - C 2).Monic ∧ ((X : Polynomial R) ^ 3 - C 2).natDegree = 3 := by
  have hdegC : ((C (2 : R)) : Polynomial R).degree < ((X : Polynomial R) ^ 3).degree := by
    calc
      ((C (2 : R)) : Polynomial R).degree ≤ 0 := degree_C_le
      _ < 3 := by decide
      _ = ((X : Polynomial R) ^ 3).degree := by simp [degree_X_pow]
  have hmon : ((X : Polynomial R) ^ 3 - C 2).Monic := by
    rw [sub_eq_add_neg, ← map_neg]
    have hdegneg : ((C (-(2 : R))) : Polynomial R).degree < ((X : Polynomial R) ^ 3).degree := by
      calc
        ((C (-(2 : R))) : Polynomial R).degree ≤ 0 := degree_C_le
        _ < 3 := by decide
        _ = ((X : Polynomial R) ^ 3).degree := by simp [degree_X_pow]
    exact (monic_X_pow 3).add_of_left hdegneg
  have hndeg : ((X : Polynomial R) ^ 3 - C 2).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  exact ⟨hmon, hndeg⟩

/-- Existence of a primitive cube root of unity in `ZMod p` when `p` is prime and `p % 3 = 1`. -/
lemma exists_primitive_cube_root {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt3 : 3 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hdvd : 3 ∣ p - 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by omega
  have hk_lt : k < orderOf g := by omega
  let u : (ZMod p)ˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    show (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm, ← hk, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hle : orderOf g ≤ k := orderOf_le_of_pow_eq_one hk_pos h1
    omega
  have hu3_val : (u : ZMod p) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu3
  refine ⟨(u : ZMod p), ?_, hu3_val, ?_⟩
  · intro h
    exact hu_ne (Units.ext h)
  · have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      calc
        ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1)
            = (u : ZMod p) ^ 3 - 1 := by ring
        _ = 0 := by rw [hu3_val, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) (fun h => hu_ne (Units.ext h))
    · exact h0

/-- Extracting the three roots and their algebraic relations when `X^3 - C 2` splits over `ZMod p`. -/
lemma splits_roots_structure {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ r₁ r₂ r₃ : ZMod p,
      r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₁ ≠ r₃ ∧
      r₁ ^ 3 = 2 ∧ r₂ ^ 3 = 2 ∧ r₃ ^ 3 = 2 ∧
      r₁ + r₂ + r₃ = 0 ∧
      ∀ a : ZMod p, a ^ 3 = 2 → a = r₁ ∨ a = r₂ ∨ a = r₃ := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := X ^ 3 - C 2
  obtain ⟨hmon, hdeg⟩ := X_cube_sub_two_monic_and_degree (R := ZMod p)
  have hcard : f.roots.card = 3 := by
    rw [← hs.natDegree_eq_card_roots, hdeg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ : ∃ r₁ r₂ r₃ : ZMod p, f.roots = {r₁, r₂, r₃} := by
    rcases Multiset.card_eq_three.mp hcard with ⟨r₁, r₂, r₃, h⟩
    exact ⟨r₁, r₂, r₃, h⟩
  have hfac : f = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have h := hs.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul, hroots] at h
    simpa [mul_assoc] using h
  have h_eval : ∀ r : ZMod p, r ^ 3 = 2 ↔ (r - r₁) * (r - r₂) * (r - r₃) = 0 := by
    intro r
    have hev : f.eval r = (r - r₁) * (r - r₂) * (r - r₃) := by
      rw [hfac]
      simp
    have hev2 : f.eval r = r ^ 3 - 2 := by simp [f]
    rw [← sub_eq_zero, ← hev2, hev]
  have hr1 : r₁ ^ 3 = 2 := (h_eval r₁).mpr (by simp)
  have hr2 : r₂ ^ 3 = 2 := (h_eval r₂).mpr (by simp)
  have hr3 : r₃ ^ 3 = 2 := (h_eval r₃).mpr (by simp)
  have hexpand : f = X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
      C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
    rw [hfac]
    simp only [map_add, map_mul]
    ring
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have hcoeff := congrArg (fun g => g.coeff 2) hexpand
    have hlhs : f.coeff 2 = 0 := by
      simp [f, coeff_X_pow]
    have hrhs : (X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      norm_num
    rw [hlhs, hrhs] at hcoeff
    exact neg_eq_zero.mp hcoeff.symm
  have hsym2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 0 := by
    have hcoeff := congrArg (fun g => g.coeff 1) hexpand
    have hlhs : f.coeff 1 = 0 := by
      simp [f, coeff_X_pow]
    have hrhs : (X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃)).coeff 1 =
        r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      norm_num
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff.symm
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hne_zero : ∀ r : ZMod p, r ^ 3 = 2 → r ≠ 0 := by
    intro r hr h0
    rw [h0] at hr
    simp at hr
    exact h2_ne hr.symm
  have hdistinct : ∀ a b c : ZMod p, a ^ 3 = 2 → a + b + c = 0 →
      a * b + b * c + c * a = 0 → a ≠ b := by
    intro a b c ha h1 h2 hab
    subst hab
    have hc : c = -(2 * a) := by
      have : 2 * a + c = 0 := by linear_combination h1
      exact eq_neg_of_add_eq_zero_right this
    have h3a2 : (3 : ZMod p) * a ^ 2 = 0 := by
      rw [hc] at h2
      linear_combination -h2
    rcases mul_eq_zero.mp h3a2 with h30 | ha20
    · exact h3_ne h30
    · exact hne_zero a ha (eq_zero_of_pow_eq_zero ha20)
  have h12 : r₁ ≠ r₂ := hdistinct r₁ r₂ r₃ hr1 hsum hsym2
  have h23 : r₂ ≠ r₃ := hdistinct r₂ r₃ r₁ hr2 (by linear_combination hsum) (by linear_combination hsym2)
  have h13 : r₁ ≠ r₃ := hdistinct r₁ r₃ r₂ hr1 (by linear_combination hsum) (by linear_combination hsym2)
  refine ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum, ?_⟩
  intro a ha
  have h0 := (h_eval a).mp ha
  rcases mul_eq_zero.mp h0 with h01 | h03
  · rcases mul_eq_zero.mp h01 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h03))

/-- Exact algebraic splitting criterion for `X^3 - 2` modulo primes `p > 3`. -/
lemma splits_X_cube_sub_two_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ↔ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hs
    obtain ⟨r₁, r₂, r₃, h12, _, _, hr1, hr2, _, _, _⟩ := splits_roots_structure hp hp3 hs
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr1_ne : r₁ ≠ 0 := by
      intro h0
      rw [h0] at hr1
      simp at hr1
      exact h2_ne hr1.symm
    have hr2_ne : r₂ ≠ 0 := by
      intro h0
      rw [h0] at hr2
      simp at hr2
      exact h2_ne hr2.symm
    let u : (ZMod p)ˣ := Units.mk0 (r₂ * r₁⁻¹) (mul_ne_zero hr2_ne (inv_ne_zero hr1_ne))
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [mul_pow, inv_pow, hr1, hr2, mul_inv_cancel₀ h2_ne]
    have hu_ne : u ≠ 1 := by
      intro h1
      have hval : r₂ * r₁⁻¹ = 1 := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
      have : r₂ = r₁ := by
        calc
          r₂ = r₂ * r₁⁻¹ * r₁ := by rw [mul_assoc, inv_mul_cancel₀ hr1_ne, mul_one]
          _ = 1 * r₁ := by rw [hval]
          _ = r₁ := one_mul r₁
      exact h12 this.symm
    have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu_ne
    have hdvd : 3 ∣ p - 1 := by
      rw [← hord, ← ZMod.card_units p]
      exact orderOf_dvd_card
    refine ⟨by omega, r₁, hr1⟩
  · rintro ⟨hpmod, a, ha⟩
    obtain ⟨ω, _, hω3, hω2⟩ := exists_primitive_cube_root hp hpmod
    have hfac : ((X : Polynomial (ZMod p)) ^ 3 - C 2) =
        (X - C a) * (X - C (ω * a)) * (X - C (ω ^ 2 * a)) := by
      have h1 : (X - C a) * (X - C (ω * a)) * (X - C (ω ^ 2 * a)) =
          X ^ 3 - C ((ω ^ 2 + ω + 1) * a) * X ^ 2 +
          C ((ω ^ 2 + ω + 1) * ω * a ^ 2) * X - C (ω ^ 3 * a ^ 3) := by
        simp only [map_add, map_mul, map_pow, map_one]
        ring
      rw [h1, hω2, hω3, ha]
      simp
    rw [hfac]
    exact ((Splits.X_sub_C a).mul (Splits.X_sub_C (ω * a))).mul (Splits.X_sub_C (ω ^ 2 * a))

/-- Exact Vieta sum dichotomy (formalizing `@bepolabs` note #468653): for any prime `p > 3`
splitting `X^3 - 2`, the three distinct roots in `{1, ..., p - 1}` sum to either `p` or `2 * p`. -/
lemma roots_sum_dichotomy {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ r₁ r₂ r₃ : ZMod p,
      r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₁ ≠ r₃ ∧
      r₁ ^ 3 = 2 ∧ r₂ ^ 3 = 2 ∧ r₃ ^ 3 = 2 ∧
      (r₁.val + r₂.val + r₃.val = p ∨ r₁.val + r₂.val + r₃.val = 2 * p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum, _⟩ := splits_roots_structure hp hp3 hs
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hr1_pos : 0 < r₁.val := by
    by_contra h0
    have hv : r₁.val = 0 := by omega
    have hr0 : r₁ = 0 := by
      rw [← ZMod.natCast_zmod_val r₁, hv, Nat.cast_zero]
    rw [hr0] at hr1
    simp at hr1
    exact h2_ne hr1.symm
  have hdvd : p ∣ r₁.val + r₂.val + r₃.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsum
  obtain ⟨k, hk⟩ := hdvd
  have hlt1 : r₁.val < p := r₁.val_lt
  have hlt2 : r₂.val < p := r₂.val_lt
  have hlt3 : r₃.val < p := r₃.val_lt
  have hk_cases : k = 1 ∨ k = 2 := by
    have hpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    have hlt : k < 3 := by
      by_contra hge
      have h3k : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    omega
  refine ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, ?_⟩
  rcases hk_cases with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Consequence of the Vieta sum dichotomy: for every prime `p > 3` splitting `X^3 - 2`,
at least one cube root satisfies `a.val < (2 / 3) * p` (ruling out any `ε ≥ 2 / 3`). -/
lemma exists_root_lt_two_thirds_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) < (2 / 3 : ℝ) * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum⟩ := roots_sum_dichotomy hp hp3 hs
  have hv12 : r₁.val ≠ r₂.val := fun h => h12 (ZMod.val_injective p h)
  have hv23 : r₂.val ≠ r₃.val := fun h => h23 (ZMod.val_injective p h)
  have hv13 : r₁.val ≠ r₃.val := fun h => h13 (ZMod.val_injective p h)
  by_contra hall
  push Not at hall
  have h1 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₁.val : ℝ) := hall r₁ hr1
  have h2 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₂.val : ℝ) := hall r₂ hr2
  have h3 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₃.val : ℝ) := hall r₃ hr3
  have hsum_le : (r₁.val : ℝ) + (r₂.val : ℝ) + (r₃.val : ℝ) ≤ 2 * (p : ℝ) := by
    rcases hsum with h | h <;> have h' : ((r₁.val + r₂.val + r₃.val : ℕ) : ℝ) = _ :=
      congrArg (Nat.cast (R := ℝ)) h <;> push_cast at h' <;> linarith
  have heq1 : (r₁.val : ℝ) = (2 / 3 : ℝ) * (p : ℝ) := by linarith
  have heq2 : (r₂.val : ℝ) = (2 / 3 : ℝ) * (p : ℝ) := by linarith
  have : (r₁.val : ℝ) = (r₂.val : ℝ) := heq1.trans heq2.symm
  exact hv12 (Nat.cast_injective this)

/-- Hypothesis `H1` (Classical Chebotarev Density Lower Bound for `ℚ(∛2, ζ_3)`):
primes splitting `X^3 - 2` (characterized unconditionally by `p % 3 = 1` and `∃ a, a^3 = 2`)
have lower density at least `1 / 12` among all primes (true Chebotarev density is `1 / 6`). -/
def H1 : Prop :=
  ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    Nat.primeCounting x ≤
      12 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2}.ncard

/-- Hypothesis `H2` (Open Small-Root Non-Concentration Core):
there exists `ε > 0` such that along arbitrarily large `x`, splitting primes `p ≤ x` having
a cube root `a.val ≤ ε * p` account for at most `1 / 13` of all primes up to `x`
(under cubic equidistribution, the density is at most `ε / 2`). -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    13 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}.ncard ≤
      Nat.primeCounting x

/-- Main reduction theorem: Chebotarev lower bound `H1` and small-root non-concentration `H2`
together imply `OMA.S_mo_474015.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_474015.main := by
  rintro ⟨x₀, h1⟩ ⟨ε, hε, h2⟩
  refine ⟨ε, hε, ?_⟩
  let G : Set ℕ :=
    {p : ℕ | p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ∧
      ∀ a : ZMod p, a ^ 3 = 2 → ε * (p : ℝ) < (a.val : ℝ)}
  by_contra hnotinf
  have hGfin : G.Finite := Set.not_infinite.mp hnotinf
  obtain ⟨M₀, hM₀⟩ := Nat.surjective_primeCounting (156 * G.ncard + 1)
  obtain ⟨x, hxM, hx2⟩ := h2 (max x₀ M₀)
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hxM
  have hxM0 : M₀ ≤ x := le_trans (le_max_right _ _) hxM
  have hx1 := h1 x hx0
  have hpi_lb : 156 * G.ncard + 1 ≤ Nat.primeCounting x := by
    rw [← hM₀]
    exact Nat.monotone_primeCounting hxM0
  let S : Set ℕ := {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2}
  let B : Set ℕ := {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
    ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  have hSfin : S.Finite := (Set.finite_le_nat x).subset (fun _ hp => hp.1)
  have hBS : B ⊆ S := fun _ ⟨hpx, hp, hp3, a, ha, _⟩ => ⟨hpx, hp, hp3, a, ha⟩
  have hdiff_sub : S \ B ⊆ G := by
    rintro p ⟨⟨hpx, hp, hp3, a, ha⟩, hpnotB⟩
    have hpgt3 : 3 < p := by
      have h2le : 2 ≤ p := hp.two_le
      omega
    have hsplits : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits :=
      (splits_X_cube_sub_two_iff hp hpgt3).mpr ⟨hp3, a, ha⟩
    refine ⟨hp, hsplits, ?_⟩
    intro b hb
    by_contra hle
    push Not at hle
    exact hpnotB ⟨hpx, hp, hp3, b, hb, hle⟩
  have hdiff_le : (S \ B).ncard ≤ G.ncard := Set.ncard_le_ncard hdiff_sub hGfin
  have hsplit_card : (S \ B).ncard + B.ncard = S.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (hSfin.subset Set.sdiff_subset) (hSfin.subset hBS),
      Set.sdiff_union_of_subset hBS]
  change Nat.primeCounting x ≤ 12 * S.ncard at hx1
  change 13 * B.ncard ≤ Nat.primeCounting x at hx2
  omega

end OMA.R_mo_474015_R1
end


-- Module PreviouslyProved
section
-- Local check of Left to Solve H1. Replaced imports and appended axiom query, Apache-2.0.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-474015.R1.H1.lean
-- Original blob 18b51df3c3d1d6700bd75dd54811204991a33b6c

-- Adapted from the Apache-2.0 open batch PR #188847 by irreg.

/-! Lower density of the primes splitting completely in Q(cbrt 2, zeta_3).

The primes p = 1 (mod 3) for which 2 is a cube modulo p are, by the supplement to cubic
reciprocity, those p = N(pi) with pi congruent to a unit modulo 6 in the Eisenstein integers.
The proof shows that their logarithmic weight up to N is N/6 + o(N) (Chebotarev density 1/6 for
this ring class field), via the Hecke L-function of the cubic ray class character modulo 6 of
Q(zeta_3) and the Wiener-Ikehara theorem, and then compares with Chebyshev's bound for pi(x).
Only the inclusion (pi congruent to a unit mod 6 implies 2 is a cube mod p) is needed; it is
proved with the Jacobi sum J(chi, chi) of a cubic character, which is congruent to -1 mod 3 and
to chi(2) mod 2 and has norm p.

The analytic machinery is reused from the merged proof
proofs/OeisA218585.conjecture_3.R1.H1.R1.H1.lean of open-math-agents (its contributors are recorded in that file's history on upstream main;
Wiener-Ikehara ported from the PrimeNumberTheoremAnd project, Apache-2.0).
The angular Grossencharacter there is replaced by a finite order character, whose continuation
uses periodicity modulo 6 instead of the index-seven coset trick, and the Euler product gains
a factor at the inert prime 2, where the character vanishes.
-/

namespace OeisA218585
set_option maxHeartbeats 2800000 in
/-- For a prime p = 1 (mod 3), the larger coordinate of the representation p = x^2+xy+y^2,
x > y > 0 (as in the OEIS A218585 formalization). -/
def xp (p : ℕ) : ℕ :=
  ((List.range p).find? fun x =>
    (List.range x).any fun y => 0 < y && x ^ 2 + x * y + y ^ 2 == p).getD 0
set_option maxHeartbeats 2800000 in
/-- The smaller coordinate of the same representation. -/
def yp (p : ℕ) : ℕ :=
  ((List.range p).find? fun y =>
    0 < y && (List.Ico (y + 1) p).any fun x => x ^ 2 + x * y + y ^ 2 == p).getD 0
end OeisA218585

section
/- Absolute convergence and locally uniform convergence for angular characters
on translates of the Eisenstein lattice. -/

open Complex Real Filter Finset Set
open scoped Topology
namespace OMA.AngularTail

set_option maxHeartbeats 2800000 in
noncomputable def z (u : ℤ × ℤ) : ℂ :=
  (u.1 : ℂ) + u.2 * ((1 + I * (Real.sqrt 3 : ℂ))/2)

set_option maxHeartbeats 2800000 in
noncomputable def g (m : ℕ) (s x : ℂ) : ℂ :=
  if x = 0 then 0 else (x/(‖x‖:ℂ))^m * (‖x‖:ℂ)^(-2*s)

set_option maxHeartbeats 2800000 in
theorem norm_g (m : ℕ) (s x : ℂ) (hx : x ≠ 0) :
    ‖g m s x‖ = ‖x‖^(-2*s.re) := by
  simp [g,hx,norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hx),
    Complex.mul_re, norm_ne_zero_iff.mpr hx]

set_option maxHeartbeats 2800000 in
theorem differentiable_g (m : ℕ) (x : ℂ) : Differentiable ℂ (fun s => g m s x) := by
  by_cases h : x=0
  · simp [g,h]
  · simp only [g,if_neg h]
    apply Differentiable.const_mul
    exact (differentiable_id.const_mul (-2:ℂ)).const_cpow
      (Or.inl (by exact_mod_cast norm_ne_zero_iff.mpr h))

set_option maxHeartbeats 2800000 in
theorem lattice_norm (u : ℤ × ℤ) : ‖u‖ ≤ 2*‖z u‖ := by
  have re : (z u).re = (u.1:ℝ) + u.2 / 2 := by
    simp [z,Complex.add_re,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]; ring
  have im : (z u).im = (u.2:ℝ)*Real.sqrt 3 / 2 := by
    simp [z,Complex.add_im,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]; ring
  have hr := Complex.abs_re_le_norm (z u)
  have hi := Complex.abs_im_le_norm (z u)
  rw [re] at hr
  rw [im,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hi
  norm_num at hi
  have hs : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  have hb : |(u.2:ℝ)| ≤ 2*‖z u‖ := by nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (u.2:ℝ))]
  change max ‖u.1‖ ‖u.2‖ ≤ _
  simp only [Int.norm_eq_abs, max_le_iff]
  refine ⟨?_,hb⟩
  rw [abs_le] at hr hb ⊢
  constructor <;> linarith [hr.1,hr.2,hb.1,hb.2]

set_option maxHeartbeats 2800000 in
theorem lattice_summable (w : ℂ) (hw : w ≠ 0) (b : ℝ) (hb : 2 < b) :
    Summable (fun u : ℤ × ℤ => ‖w*z u‖^(-b)) := by
  have base : Summable (fun u : ℤ×ℤ => ‖u‖^(-b)) := by
    let eqv := (finTwoArrowEquiv ℤ).symm
    have h := eqv.summable_iff.mpr (EisensteinSeries.summable_one_div_norm_rpow hb)
    apply h.congr
    intro u
    change ‖![u.1,u.2]‖^(-b) = ‖u‖^(-b)
    congr 1
    rw [EisensteinSeries.norm_eq_max_natAbs,Prod.norm_def]
    simp [Int.norm_eq_abs]
  apply (base.mul_left ((‖w‖/2)^(-b))).of_nonneg_of_le (fun u => Real.rpow_nonneg (norm_nonneg _) _)
  intro u
  by_cases hu : u=0
  · simp [hu,z,Real.zero_rpow (by linarith : -b≠0)]
  rw [←Real.mul_rpow (by positivity) (norm_nonneg u),norm_mul]
  apply Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (norm_pos_iff.mpr hu)) _ (by linarith)
  have h := mul_le_mul_of_nonneg_left (lattice_norm u) (norm_nonneg w)
  linarith

set_option maxHeartbeats 2800000 in
theorem original_scaled (m : ℕ) (w s : ℂ) (hw : w≠0) (hs : 1 < s.re) :
    Summable (fun u : ℤ×ℤ => ‖g m s (w*z u)‖) := by
  have h := lattice_summable w hw (2*s.re) (by linarith)
  apply h.congr
  intro u
  by_cases hz : w*z u=0
  · simp [hz,g,Real.zero_rpow (by linarith : -(2*s.re)≠0)]
  · rw [norm_g _ _ _ hz]; ring_nf

set_option maxHeartbeats 2800000 in
theorem original (m : ℕ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun u : ℤ×ℤ => ‖g m s (z u)‖) := by
  simpa only [one_mul] using original_scaled m 1 s one_ne_zero hs

set_option maxHeartbeats 2800000 in
private theorem powers (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) (m : ℕ) :
    ‖u^m-v^m‖ ≤ m*‖u-v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show u^(m+1)-v^(m+1) = (u^m-v^m)*u+v^m*(u-v) by ring]
    have h := norm_add_le ((u^m-v^m)*u) (v^m*(u-v))
    simp only [norm_mul,norm_pow,hu,hv,one_pow,mul_one,one_mul] at h
    push_cast
    linarith

set_option maxHeartbeats 2800000 in
private theorem dir_diff (x j : ℂ) (hx : x≠0) (hx' : x+j≠0) :
    ‖(x+j)/(‖x+j‖:ℂ)-x/(‖x‖:ℂ)‖*‖x‖ ≤ 2*‖j‖ := by
  let u := (x+j)/(‖x+j‖:ℂ)
  let v := x/(‖x‖:ℂ)
  have hu : ‖u‖=1 := by simp [u,norm_ne_zero_iff.mpr hx']
  have ua : u*(‖x+j‖:ℂ)=x+j := div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hx')
  have va : v*(‖x‖:ℂ)=x := div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hx)
  have eq : (u-v)*(‖x‖:ℂ)=j+u*((‖x‖:ℂ)-‖x+j‖) := by linear_combination ua - va
  have e := norm_add_le j (u*((‖x‖:ℂ)-‖x+j‖))
  rw [←eq,norm_mul,norm_mul,hu,one_mul,←Complex.ofReal_sub] at e
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at e
  have d := abs_norm_sub_norm_le x (x+j)
  simp only [sub_add_cancel_left,norm_neg] at d
  change ‖u-v‖*‖x‖ ≤ _
  linarith

set_option maxHeartbeats 2800000 in
/-- Uniform translation estimate on an open half-plane, with an absolute
majorant of order |x|^(-5/2) away from the origin. -/
theorem tail (m : ℕ) (s x j : ℂ) (hs : 3/4 ≤ s.re)
    (hr : 2 ≤ ‖x‖) (hj : 2*‖j‖ ≤ ‖x‖) :
    ‖g m s (x+j)-g m s x‖ ≤ (2*‖s‖+m)*‖j‖*(‖x‖/2)^(-(5/2:ℝ)) := by
  let R := ‖x‖/2
  let h := -2*s
  have R1 : 1 ≤ R := by dsimp [R]; linarith
  have Rp : 0 < R := by linarith
  have re : h.re = -2*s.re := by simp [h,Complex.mul_re]
  have hn : h≠0 := by intro e; rw [e] at re; simp at re; linarith
  have rx : R≤‖x‖ := by dsimp [R]; linarith
  have rj : R≤‖x+j‖ := by
    have hh := norm_sub_le (x+j) j
    rw [add_sub_cancel_right] at hh
    dsimp [R]; linarith
  have xpos : x≠0 := norm_pos_iff.mp (Rp.trans_le rx)
  have xjpos : x+j≠0 := norm_pos_iff.mp (Rp.trans_le rj)
  have nh : ‖h‖=2*‖s‖ := by simp [h]
  have derivAt (t : ℝ) (ht : t∈Ici R) := hasDerivAt_ofReal_cpow_const (Rp.trans_le ht).ne' hn
  have bound (t : ℝ) (ht : t∈Ici R) :
      ‖deriv (fun a : ℝ => (a:ℂ)^h) t‖ ≤ 2*‖s‖ * R^(-(5/2:ℝ)) := by
    rw [(derivAt t ht).deriv, norm_mul,nh,Complex.norm_cpow_eq_rpow_re_of_pos (Rp.trans_le ht)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (R1.trans ht) (by simp [re]; linarith : (h-1).re≤-(5/2:ℝ))).trans
      (Real.rpow_le_rpow_of_nonpos Rp ht (by norm_num))
  have radial := (convex_Ici R).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (derivAt t ht).differentiableAt) bound rx rj
  have distnorm := abs_norm_sub_norm_le (x+j) x
  simp only [add_sub_cancel_left] at distnorm
  rw [Real.norm_eq_abs] at radial
  have radial' := radial.trans (mul_le_mul_of_nonneg_left distnorm (by positivity))
  let u := (x+j)/(‖x+j‖:ℂ)
  let v := x/(‖x‖:ℂ)
  have hu : ‖u‖=1 := by simp [u,norm_ne_zero_iff.mpr xjpos]
  have hv : ‖v‖=1 := by simp [v,norm_ne_zero_iff.mpr xpos]
  have dw := dir_diff x j xpos xjpos
  change ‖u-v‖*‖x‖ ≤ _ at dw
  have rad0 : ‖(‖x‖:ℂ)^h‖ ≤ R^(-(5/2:ℝ))*R := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Rp.trans_le rx), ←Real.rpow_add_one Rp.ne',
      show -(5/2:ℝ)+1=-(3/2:ℝ) by norm_num]
    exact (Real.rpow_le_rpow_of_exponent_le (R1.trans rx) (by rw [re]; linarith)).trans
      (Real.rpow_le_rpow_of_nonpos Rp rx (by norm_num))
  have w := mul_le_mul_of_nonneg_right (powers u v hu hv m) (norm_nonneg ((‖x‖:ℂ)^h))
  have angle := w.trans (mul_le_mul_of_nonneg_left rad0 (by positivity))
  have ar : ‖u-v‖*R ≤ ‖j‖ := by dsimp [R]; linarith
  have ang : ‖u^m-v^m‖*‖(‖x‖:ℂ)^h‖ ≤ (m:ℝ)*‖j‖*R^(-(5/2:ℝ)) := by
    nlinarith only [angle,mul_le_mul_of_nonneg_right ar (by positivity : (0:ℝ) ≤ m*R^(-(5/2:ℝ)))]
  rw [g,if_neg xjpos,g,if_neg xpos]
  change ‖u^m*(‖x+j‖:ℂ)^h-v^m*(‖x‖:ℂ)^h‖ ≤ _
  rw [show u^m*(‖x+j‖:ℂ)^h-v^m*(‖x‖:ℂ)^h =
      u^m*((‖x+j‖:ℂ)^h-(‖x‖:ℂ)^h)+(u^m-v^m)*(‖x‖:ℂ)^h by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_pow,hu,one_pow,one_mul]
  change _ ≤ (2*‖s‖+m)*‖j‖*R^(-(5/2:ℝ))
  nlinarith only [radial',ang]

set_option maxHeartbeats 2800000 in
/-- A single summable majorant works for all complex arguments in the ball
of radius 1/8 about a point on or to the right of Re(s)=1. -/
theorem majorant (m : ℕ) (w j s : ℂ) (hw : w≠0) (hs : 1 ≤ s.re) :
    ∃ M : ℤ×ℤ → ℝ, Summable M ∧ ∀ u t, t∈Metric.ball s (1/8) →
      ‖g m t (w*z u+j)-g m t (w*z u)‖ ≤ M u := by
  classical
  let cut := max 2 (2*‖j‖)
  let G (u : ℤ×ℤ) := cut ≤ ‖w*z u‖
  let F (u : ℤ×ℤ) (t : ℂ) := g m t (w*z u+j)-g m t (w*z u)
  let B := (2*(‖s‖+1)+m)*‖j‖
  let Q (u : ℤ×ℤ) := B*(‖w*z u‖/2)^(-(5/2:ℝ))
  have summ : Summable Q := by
    have hh := (lattice_summable w hw (5/2) (by norm_num)).mul_right ((2:ℝ)^(-(5/2:ℝ)))⁻¹
    apply (hh.mul_left B).congr
    intro u
    change B*(_*_) = B*((‖w*z u‖/2)^(-(5/2:ℝ)))
    rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤2),div_eq_mul_inv (‖w*z u‖^_)]
  have ultimately : ∀ᶠ u : ℤ×ℤ in cofinite, G u := by
    have hn : Tendsto (fun u : ℤ×ℤ => ‖u‖) cofinite atTop :=
      tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Topology.IsClosedEmbedding.id
    filter_upwards [hn.eventually_ge_atTop (2*cut/‖w‖)] with u hu
    have h := (div_le_iff₀ (norm_pos_iff.mpr hw)).mp hu
    have h' := mul_le_mul_of_nonneg_right (lattice_norm u) (norm_nonneg w)
    change cut≤‖w*z u‖
    rw [norm_mul]; linarith
  have small (u : ℤ×ℤ) : ∃ c : ℝ, ∀ t ∈ Metric.closedBall s (1/8), ‖F u t‖≤c :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((differentiable_g m (w*z u+j)).sub (differentiable_g m (w*z u))).continuous.continuousOn)
  choose c hc using small
  refine ⟨fun u => if G u then Q u else c u,summ.congr_cofinite ?_,?_⟩
  · filter_upwards [ultimately] with u hu; simp [hu]
  intro u t ht
  change _ ≤ if G u then Q u else c u
  by_cases good : G u
  · rw [if_pos good]
    have dist := Metric.mem_ball.mp ht
    rw [dist_eq_norm] at dist
    have nr := norm_sub_le (t-s) (-s)
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at nr
    have hre := Complex.abs_re_le_norm (t-s)
    rw [Complex.sub_re,abs_le] at hre
    have h := tail m t (w*z u) j (by linarith [hre.1]) ((le_max_left ..).trans good)
      ((le_max_right ..).trans good)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg j)
    linarith
  · rw [if_neg good]
    exact hc u t (Metric.ball_subset_closedBall ht)

set_option maxHeartbeats 2800000 in
theorem translated_abs (m : ℕ) (w j s : ℂ) (hw : w≠0) (hs : 1 ≤ s.re) :
    Summable (fun u : ℤ×ℤ => ‖g m s (w*z u+j)-g m s (w*z u)‖) := by
  obtain ⟨M,hM,bound⟩ := majorant m w j s hw hs
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => bound u s (Metric.mem_ball_self (by norm_num)))

set_option maxHeartbeats 2800000 in
theorem translated (m : ℕ) (w j s : ℂ) (hw : w≠0) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun t => ∑' u : ℤ×ℤ, (g m t (w*z u+j)-g m t (w*z u))) s := by
  obtain ⟨M,hM,bound⟩ := majorant m w j s hw hs
  exact (Complex.differentiableOn_tsum_of_summable_norm hM (fun u =>
    ((differentiable_g m (w*z u+j)).sub (differentiable_g m (w*z u))).differentiableOn)
    Metric.isOpen_ball bound).analyticAt (Metric.ball_mem_nhds _ (by norm_num))

set_option maxHeartbeats 2800000 in
theorem shifted (m : ℕ) (w j s : ℂ) (hw : w≠0) (hs : 1 < s.re) :
    Summable (fun u : ℤ×ℤ => ‖g m s (w*z u+j)‖) :=
  ((translated_abs m w j s hw hs.le).add (original_scaled m w s hw hs)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun u => by
      simpa only [sub_add_cancel] using norm_add_le
        (g m s (w*z u+j)-g m s (w*z u)) (g m s (w*z u)))

end OMA.AngularTail
namespace OMA.AngularSeven
open Complex
set_option maxHeartbeats 2800000 in
noncomputable def eta : ℂ := (1+I*(Real.sqrt 3 : ℂ))/2

set_option maxHeartbeats 2800000 in
lemma eta_sq : eta^2 = eta-1 := by
  have h : (Real.sqrt 3 : ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold eta
  linear_combination (Real.sqrt 3 : ℂ)^2/4*Complex.I_sq - h/4
end OMA.AngularSeven
end

section
/- The Euler logarithm for an Eisenstein angular character. Split primes occur
in conjugate pairs, inert primes have norm p², and the ramified prime is omitted. -/
namespace OMA.AngularEuler
open Real Filter ArithmeticFunction LSeries
open scoped Topology

set_option maxHeartbeats 2800000 in
noncomputable def phase (angle : ℕ → ℝ) (n : ℕ) : ℝ :=
  let p := n.minFac
  let j := n.factorization p
  if p%3 = 1 then cos (j*angle p) else if p%3 = 2 ∧ p ≠ 2 ∧ Even j then 1 else 0

set_option maxHeartbeats 2800000 in
noncomputable def a (angle : ℕ → ℝ) (n : ℕ) : ℂ := ((Λ n * phase angle n : ℝ):ℂ)
set_option maxHeartbeats 2800000 in
noncomputable def b (angle : ℕ → ℝ) (n : ℕ) : ℂ := a angle n / (Real.log n : ℝ)
set_option maxHeartbeats 2800000 in
noncomputable def euler (angle : ℕ → ℝ) (s : ℂ) : ℂ := Complex.exp (2*LSeries (b angle) s)


end OMA.AngularEuler
end
section
/- Euler logarithms for bounded completely multiplicative coefficients.
The prime-power logarithm expansion adapts Mathlib's
`DirichletCharacter.eulerProduct_log_eq_LSeries`,
Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean, copyright (c) 2023
Michael Stoll, released under the Apache License 2.0. Here the coefficients
need not be periodic, and the two factors differ on inert primes. -/

namespace OMA.AngularLog
open Complex Nat Filter ArithmeticFunction EulerProduct
open scoped Topology

set_option maxHeartbeats 2800000 in
noncomputable def lift (v : ℕ→ℂ) : ℕ →*₀ ℂ where
  toFun n := if n=0 then 0 else n.factorization.prod (fun p e => (v p)^e)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a=0
    · simp [ha]
    by_cases hb : b=0
    · simp [hb]
    simp [ha,hb,Nat.factorization_mul,Finsupp.prod_add_index',pow_add]

set_option maxHeartbeats 2800000 in
@[simp] theorem lift_prime (v : ℕ→ℂ) {p : ℕ} (hp : p.Prime) : lift v p = v p := by
  simp [lift,hp.ne_zero,hp.factorization]

set_option maxHeartbeats 2800000 in
theorem lift_norm (v : ℕ→ℂ) (hv : ∀ p, ‖v p‖≤1) (n : ℕ) : ‖lift v n‖≤1 := by
  by_cases h : n=0
  · simp [h]
  simp only [lift,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,if_neg h,Finsupp.prod,norm_prod,norm_pow]
  exact Finset.prod_le_one (fun _ _ => by positivity) (fun p _ => pow_le_one₀ (norm_nonneg _) (hv p))

set_option maxHeartbeats 2800000 in
noncomputable def left (angle : ℕ→ℝ) (p : ℕ) : ℂ :=
  if p%3=1 then exp ((angle p:ℂ)*I) else if p%3=2 ∧ p ≠ 2 then 1 else 0

set_option maxHeartbeats 2800000 in
noncomputable def right (angle : ℕ→ℝ) (p : ℕ) : ℂ :=
  if p%3=1 then exp (-((angle p:ℂ)*I)) else if p%3=2 ∧ p ≠ 2 then -1 else 0

set_option maxHeartbeats 2800000 in
theorem left_norm (angle : ℕ→ℝ) (p : ℕ) : ‖left angle p‖≤1 := by
  unfold left; split_ifs <;> simp [Complex.norm_exp]

set_option maxHeartbeats 2800000 in
theorem right_norm (angle : ℕ→ℝ) (p : ℕ) : ‖right angle p‖≤1 := by
  unfold right; split_ifs <;> simp [Complex.norm_exp]

set_option maxHeartbeats 2800000 in
noncomputable def coeff (χ : ℕ →*₀ ℂ) (n : ℕ) : ℂ := χ n*Λ n/Real.log n

set_option maxHeartbeats 2800000 in
theorem coeff_norm (χ : ℕ →*₀ ℂ) (hc : ∀ n, ‖χ n‖≤1) (n : ℕ) : ‖coeff χ n‖≤1 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [coeff]
  have hn' := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  simp only [coeff,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt_nonneg (n:=n)),abs_of_pos hn',div_le_one hn']
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (hc n)).trans vonMangoldt_le_log

set_option maxHeartbeats 2800000 in
theorem exp_series (χ : ℕ →*₀ ℂ) (hc : ∀ n, ‖χ n‖≤1) {s : ℂ} (hs : 1 < s.re) :
    exp (LSeries (coeff χ) s) = LSeries (χ : ℕ→ℂ) s := by
  let f := χ * riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have val (n : ℕ) : f n = χ n*(n:ℂ)^(-s) := rfl
  have hf : Summable (fun n => ‖f n‖) := (summable_riemannZetaSummand hs).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => by
      rw [val,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc n))
  have eul := exp_tsum_primes_log_eq_tsum (f:=f) hf
  have logs : ∑' p : Primes, -log (1-f p) = LSeries (coeff χ) s := by
    have hlt (p : Primes) : ‖f p‖ < 1 := hf.of_norm.norm_lt_one (f:=f.toMonoidHom) p.prop.one_lt
    rw [tsum_congr (fun p => (hasSum_taylorSeries_neg_log' (hlt p)).tsum_eq.symm),
      LSeries_def₀ (by simp [coeff])]
    let A (n : ℕ) := coeff χ n * (n:ℂ)^(-s)
    have hA : Summable A := by
      apply (summable_riemannZetaSummand hs).of_norm_bounded
      intro n
      change ‖coeff χ n*(n:ℂ)^(-s)‖ ≤ ‖(n:ℂ)^(-s)‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (coeff_norm χ hc n)
    calc
      _ = ∑' (p : Primes) (k : ℕ), A (p^(k+1)) := by
        refine tsum_congr fun p => tsum_congr fun k => ?_
        have hlog : Complex.log p ≠ 0 := mod_cast p.prop.log_ne_zero
        simp [A,coeff,val,mul_pow,←cpow_nat_mul,←natCast_cpow_natCast_mul,
          vonMangoldt_apply_pow,vonMangoldt_apply_prime p.2,field]
        have he := congrArg Complex.ofReal (Real.log_pow (p:ℝ) (k+1))
        push_cast at he
        rw [Complex.ofReal_log (by positivity),Complex.ofReal_pow,Complex.ofReal_natCast] at he
        rw [he]
        field_simp [hlog]
      _ = ∑' n : {n : ℕ // IsPrimePow n}, A n :=
        tsum_primes_pow_eq (hA.subtype _)
      _ = _ := by
        simp only [div_eq_mul_inv _ (_ ^ _),←cpow_neg]
        apply tsum_subtype_eq_of_support_subset
        intro n hn
        contrapose! hn
        simp [A,coeff,vonMangoldt_eq_zero_iff.mpr hn]
  rw [←logs,eul,LSeries_def₀ (by simp)]
  exact tsum_congr fun n => by rw [val,cpow_neg,div_eq_mul_inv]

set_option maxHeartbeats 2800000 in
theorem trace_power (angle : ℕ→ℝ) (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j≠0) :
    (left angle p)^j+(right angle p)^j = 2*(AngularEuler.phase angle (p^j):ℂ) := by
  simp only [AngularEuler.phase,hp.pow_minFac hj,Nat.factorization_pow_self hp,left,right]
  by_cases s : p%3=1
  · simp only [if_pos s,←Complex.exp_nat_mul]
    have e : ((j:ℂ)*((angle p:ℂ)*I))=(((j:ℝ)*angle p:ℝ):ℂ)*I := by push_cast; ring
    have e' : ((j:ℂ)* -((angle p:ℂ)*I))=((-(j:ℝ)*angle p:ℝ):ℂ)*I := by push_cast; ring
    rw [e,e',Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
    simp [neg_mul,Real.cos_neg,Real.sin_neg]; ring
  · simp only [if_neg s]
    by_cases inert : p%3=2 ∧ p ≠ 2
    · by_cases ev : Even j <;> simp [inert,ev,neg_one_pow_eq_ite]; norm_num
    · have h' : ¬ (p%3=2 ∧ p ≠ 2 ∧ Even j) := fun h => inert ⟨h.1,h.2.1⟩
      simp only [if_neg inert, if_neg h', zero_pow hj]; simp

set_option maxHeartbeats 2800000 in
theorem coeffs (angle : ℕ→ℝ) :
    coeff (lift (left angle)) + coeff (lift (right angle)) = (2:ℂ) • AngularEuler.b angle := by
  funext n
  by_cases pp : IsPrimePow n
  · obtain ⟨p,j,prime,hj,rfl⟩ := (isPrimePow_def _).mp pp
    have hp := Nat.prime_iff.mpr prime
    have hh := trace_power angle p hp j hj.ne'
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff,map_pow,lift_prime _ hp,
      AngularEuler.b,AngularEuler.a,Complex.ofReal_mul,←add_div,←add_mul,hh]
    ring
  · simp [coeff,AngularEuler.b,AngularEuler.a,vonMangoldt_eq_zero_iff.mpr pp]

set_option maxHeartbeats 2800000 in
theorem product (angle : ℕ→ℝ) (s : ℂ) (hs : 1 < s.re) :
    LSeries (lift (left angle) : ℕ→ℂ) s * LSeries (lift (right angle) : ℕ→ℂ) s =
      AngularEuler.euler angle s := by
  have su (χ : ℕ →*₀ ℂ) (hc : ∀n, ‖χ n‖≤1) :
      LSeriesSummable (coeff χ) s := LSeriesSummable_of_bounded_of_one_lt_re
        (m:=1) (fun n _ => coeff_norm χ hc n) hs
  have hl := lift_norm _ (left_norm angle)
  have hr := lift_norm _ (right_norm angle)
  rw [←exp_series _ hl hs,←exp_series _ hr hs,←exp_add,←LSeries_add (su _ hl) (su _ hr),
    coeffs,LSeries_smul,AngularEuler.euler]

set_option maxHeartbeats 2800000 in
noncomputable def arithmetic (v : ℕ→ℂ) : ArithmeticFunction ℂ := ⟨lift v, map_zero _⟩

set_option maxHeartbeats 2800000 in
theorem convolution (angle : ℕ→ℝ) (s : ℂ) (hs : 1 < s.re) :
    LSeries ((arithmetic (left angle)*arithmetic (right angle) : ArithmeticFunction ℂ) : ℕ→ℂ) s =
      AngularEuler.euler angle s := by
  apply (ArithmeticFunction.LSeries_mul' ?_ ?_).trans (product angle s hs)
  · exact LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => lift_norm _ (left_norm angle) n) hs
  · exact LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => lift_norm _ (right_norm angle) n) hs

end OMA.AngularLog
end
section
/- The lattice-coordinate model of the Eisenstein integers. Balanced integer
division rounds both coordinates of x/y; its norm error is at most 3/4. -/
namespace OMA.AngularRing
abbrev R := QuadraticAlgebra ℤ (-1) 1
open QuadraticAlgebra

set_option maxHeartbeats 2800000 in
lemma norm_formula (x : R) : x.norm=x.re^2+x.re*x.im+x.im^2 := by
  rw [norm_def]; ring

set_option maxHeartbeats 2800000 in
lemma norm_nonneg (x : R) : 0≤x.norm := by rw [norm_formula]; nlinarith [sq_nonneg (x.re+x.im),sq_nonneg x.re,sq_nonneg x.im]

set_option maxHeartbeats 2800000 in
lemma norm_pos {x : R} (hx : x≠0) : 0<x.norm := by
  by_contra! hn
  rw [norm_formula] at hn
  have h := sq_nonneg (x.re+x.im)
  apply hx
  ext <;> simp <;> nlinarith [sq_nonneg x.re,sq_nonneg x.im]

set_option maxHeartbeats 2800000 in
def N (x : R) : ℕ := x.norm.toNat
set_option maxHeartbeats 2800000 in
lemma cast_N (x : R) : (N x:ℤ)=x.norm := Int.toNat_of_nonneg (norm_nonneg x)
set_option maxHeartbeats 2800000 in
lemma N_pos {x : R} (hx : x≠0) : 0<N x := by have := norm_pos hx; unfold N; omega
set_option maxHeartbeats 2800000 in
lemma N_mul (x y : R) : N (x*y)=N x*N y := by
  exact Int.ofNat_inj.mp (by simp [cast_N])

set_option maxHeartbeats 2800000 in
def quot (x y : R) : R :=
  let v := x*star y
  ⟨v.re.bdiv (N y), v.im.bdiv (N y)⟩

set_option maxHeartbeats 2800000 in
lemma balanced (t : ℤ) {d : ℕ} (hd : 0<d) : -(d:ℤ) ≤ 2*t.bmod d ∧ 2*t.bmod d ≤ d := by
  have lo := @Int.le_bmod t d hd
  have hi := @Int.bmod_lt t d hd
  omega

set_option maxHeartbeats 2800000 in
lemma norm_rem (x y : R) (hy : y≠0) : N (x-y*quot x y)<N y := by
  let d := N y
  let v := x*star y
  let a := v.re.bmod d
  let b := v.im.bmod d
  have hd : 0<d := N_pos hy
  obtain ⟨al,ah⟩ := balanced v.re hd
  obtain ⟨bl,bh⟩ := balanced v.im hd
  change -(d:ℤ) ≤ 2*a at al
  change 2*a ≤ (d:ℤ) at ah
  change -(d:ℤ) ≤ 2*b at bl
  change 2*b ≤ (d:ℤ) at bh
  have sm : a^2+a*b+b^2 < (d:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ah) (by linarith : 0≤(d:ℤ)+2*a),
      mul_nonneg (sub_nonneg.mpr bh) (by linarith : 0≤(d:ℤ)+2*b),
      sq_nonneg (a-b),sq_pos_of_pos (by exact_mod_cast hd : (0:ℤ)<d)]
  have he : (x-y*quot x y)*star y = (⟨a,b⟩ : R) := by
    rw [sub_mul,show y*quot x y*star y=(y*star y)*quot x y by ring,
      ←QuadraticAlgebra.algebraMap_norm_eq_mul_star,←cast_N]
    change v-algebraMap ℤ R (d:ℤ)*quot x y=_
    ext
    · simp [quot,v,d,a,Int.bmod_eq_self_sub_mul_bdiv]
    · simp [quot,v,d,b,Int.bmod_eq_self_sub_mul_bdiv]
  have hnr := congrArg QuadraticAlgebra.norm he
  rw [map_mul,QuadraticAlgebra.norm_star,norm_formula (⟨a,b⟩:R)] at hnr
  change (x-y*quot x y).norm*y.norm = a^2+a*b+b^2 at hnr
  have dn : (d:ℤ)=y.norm := cast_N y
  rw [dn,←hnr] at sm
  rw [pow_two] at sm
  have := lt_of_mul_lt_mul_right sm (norm_nonneg y)
  exact_mod_cast (show (N (x-y*quot x y):ℤ)<N y by simpa [cast_N] using this)

instance euclidean : EuclideanDomain R where
  quotient := quot
  remainder x y := x-y*quot x y
  quotient_zero x := by ext <;> simp [quot,N]
  quotient_mul_add_remainder_eq x y := by ring
  r x y := N x<N y
  r_wellFounded := (measure N).wf
  remainder_lt := fun x _ hy => norm_rem x _ hy
  mul_left_not_lt := fun x y hy => not_lt_of_ge (by
    change N x ≤ N (x*y); rw [N_mul]
    exact Nat.le_mul_of_pos_right _ (N_pos hy))

set_option maxHeartbeats 2800000 in
lemma unit_iff (x : R) : IsUnit x ↔ N x=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have h := N_mul (u:R) (↑(u⁻¹):R)
    simp [N] at h
    exact (mul_eq_one.mp h.symm).1
  · intro h
    apply isUnit_iff_dvd_one.mpr
    refine ⟨star x,?_⟩
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,←cast_N,h]
    simp

set_option maxHeartbeats 2800000 in
@[simp] theorem N_one : N 1=1 := rfl
set_option maxHeartbeats 2800000 in
@[simp] theorem N_zero : N 0=0 := rfl
set_option maxHeartbeats 2800000 in
@[simp] theorem N_star (x : R) : N (star x)=N x := by simp [N]

set_option maxHeartbeats 2800000 in
lemma N_nat (n : ℕ) : N (n : R)=n^2 := by
  apply Int.ofNat_inj.mp
  rw [cast_N,norm_formula]
  simp

set_option maxHeartbeats 2800000 in
lemma mul_conj (x : R) : x*star x=(N x:R) := by
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,←cast_N]
  simp

set_option maxHeartbeats 2800000 in
lemma norm_prime {x : R} (hp : (N x).Prime) : Prime x := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => hp.ne_one ((unit_iff x).mp hu),fun a b h => ?_⟩
  rw [unit_iff,unit_iff]
  rw [h,N_mul] at hp
  exact ((Nat.prime_mul_iff.mp hp).imp And.right And.right).symm

set_option maxHeartbeats 2800000 in
lemma N_mod_three (x : R) : N x % 3 ≠ 2 := by
  intro h
  have hh : ((N x : ℕ) : ZMod 3)=2 := by rw [←ZMod.natCast_mod,h]; decide
  have he := congrArg (fun z : ℤ => (z : ZMod 3)) (cast_N x)
  rw [norm_formula] at he
  push_cast at he
  rw [hh] at he
  exact (show ∀ a b : ZMod 3, a^2+a*b+b^2 ≠ 2 by decide) _ _ he.symm

set_option maxHeartbeats 2800000 in
lemma inert_prime (p : ℕ) (hp : p.Prime) (hi : p%3=2) : Prime (p:R) := by
  apply irreducible_iff_prime.mp
  refine ⟨?_,fun a b he => ?_⟩
  · rw [unit_iff,N_nat]
    exact ne_of_gt (one_lt_pow₀ hp.one_lt (by decide))
  · by_contra! hn
    have h := congrArg N he
    rw [N_nat,N_mul] at h
    have ab := (hp.mul_eq_prime_sq_iff (mt (unit_iff a).mpr hn.1)
      (mt (unit_iff b).mpr hn.2)).mp h.symm
    exact N_mod_three a (ab.1 ▸ hi)

abbrev ram : R := ⟨1,1⟩
set_option maxHeartbeats 2800000 in
lemma ram_norm : N ram=3 := by decide
set_option maxHeartbeats 2800000 in
lemma ram_prime : Prime ram := norm_prime (ram_norm ▸ (by decide : Nat.Prime 3))

set_option maxHeartbeats 2800000 in
/-- There are precisely six units, represented by the sixth roots of unity. -/
def units : Finset R := {⟨1,0⟩,⟨0,1⟩,⟨-1,1⟩,⟨-1,0⟩,⟨0,-1⟩,⟨1,-1⟩}
set_option maxHeartbeats 2800000 in
lemma card_units : units.card=6 := by decide

set_option maxHeartbeats 2800000 in
lemma mem_units (x : R) : x∈units ↔ IsUnit x := by
  rw [unit_iff]
  constructor
  · intro h
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro h
    obtain ⟨a,b⟩ := x
    have hn := cast_N (⟨a,b⟩ : R)
    rw [h,norm_formula] at hn
    change (1:ℤ)=a^2+a*b+b^2 at hn
    have ha : a^2≤1 := by nlinarith [sq_nonneg (a+2*b)]
    have hb : b^2≤1 := by nlinarith [sq_nonneg (2*a+b)]
    have ha' : -1≤a ∧ a≤1 := by constructor <;> nlinarith
    have hb' : -1≤b ∧ b≤1 := by constructor <;> nlinarith
    obtain ⟨ha₁,ha₂⟩ := ha'
    obtain ⟨hb₁,hb₂⟩ := hb'
    interval_cases a <;> interval_cases b <;> first | decide | norm_num at hn

set_option maxHeartbeats 2800000 in
lemma dvd_star_iff (x y : R) : x ∣ star y ↔ star x ∣ y := by
  constructor
  · rintro ⟨k,h⟩; exact ⟨star k,by simpa [mul_comm] using congrArg star h⟩
  · rintro ⟨k,h⟩; exact ⟨star k,by simpa [mul_comm] using congrArg star h⟩

set_option maxHeartbeats 2800000 in
lemma lift_norm_dvd {q : R} {p : ℕ} (hp : N q=p) {x : R} (h : p∣N x) :
    q∣x*star x := by
  rw [mul_conj]
  apply dvd_trans (b:=(p:R))
  · rw [←hp,←mul_conj]; exact dvd_mul_right _ _
  · obtain ⟨k,hk⟩ := h; exact ⟨(k:R),by simp [hk]⟩

set_option maxHeartbeats 2800000 in
lemma split_divides {q : R} {p : ℕ} (hp : p.Prime) (hq : N q=p) {x : R} (h : p∣N x) :
    q ∣ x ∨ star q ∣ x := by
  exact ((norm_prime (hq ▸ hp)).dvd_mul.mp (lift_norm_dvd hq h)).imp id (dvd_star_iff q x).mp

set_option maxHeartbeats 2800000 in
lemma inert_divides {p : ℕ} (hp : p.Prime) (hi : p%3=2) {x : R} (h : p ∣ N x) :
    (p : R) ∣ x := by
  have d : (p : R) ∣ x*star x := by
    rw [mul_conj]; obtain ⟨k,hk⟩ := h; exact ⟨(k:R),by simp [hk]⟩
  rcases (inert_prime p hp hi).dvd_mul.mp d with h|h
  · exact h
  · simpa using (dvd_star_iff _ _).mp h

set_option maxHeartbeats 2800000 in
lemma ram_divides {x : R} (h : 3 ∣ N x) : ram ∣ x := by
  obtain h|h := split_divides (by decide) ram_norm h
  · exact h
  · exact dvd_trans (b:=star ram) ⟨(⟨1,-1⟩:R),by decide⟩ h

set_option maxHeartbeats 2800000 in
lemma split_distinct {q : R} {p : ℕ} (hp : p.Prime) (hs : p%3=1) (hq : N q=p) :
    ¬ q ∣ star q := by
  intro hh
  have nq : q.norm=(p:ℤ) := by rw [←cast_N,hq]
  obtain ⟨u,hu⟩ := dvd_sub hh (dvd_refl q)
  have diff := congrArg QuadraticAlgebra.norm hu
  rw [map_mul,nq,norm_formula] at diff
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_star,QuadraticAlgebra.im_star] at diff
  let : Fact p.Prime := ⟨hp⟩
  have mod_d := congrArg (fun z : ℤ => (z:ZMod p)) diff
  have mod_q := congrArg (fun z : ℤ => (z:ZMod p)) nq
  rw [norm_formula] at mod_q
  push_cast at mod_q mod_d
  simp only [ZMod.natCast_self,zero_mul] at mod_q mod_d
  have h3 : (3:ZMod p) ≠ 0 := by
    change (↑(3:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    exact this.elim hp.ne_one (fun h => by omega)
  have hbi : (3:ZMod p)*(q.im:ZMod p)^2=0 := by linear_combination mod_d
  have hb : (q.im:ZMod p)=0 := by simpa using (mul_eq_zero.mp hbi).resolve_left h3
  have ha : (q.re:ZMod p)=0 := by simpa [hb] using mod_q
  obtain ⟨a,ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨b,hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have div : (p:R) ∣ q := ⟨⟨a,b⟩,by ext <;> simp [ha',hb']⟩
  obtain ⟨v,hv⟩ := div
  have d := congrArg N hv
  rw [hq,N_mul,N_nat,pow_two,mul_assoc] at d
  have u : 1=p*N v := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using d)
  exact hp.not_dvd_one ⟨_,u⟩

end OMA.AngularRing
end
section
/- Identification of the split factors with the problem's two finite searches.
Reducing the Eisenstein norm modulo a split prime makes the rational prime
reducible; its two nonunit factors must both have norm p. The six units then
give uniqueness of the representative in the ordered sector. -/
namespace OMA.AngularSplit
open AngularRing QuadraticAlgebra OeisA218585

set_option maxHeartbeats 2800000 in
lemma split_norm {p : ℕ} (hp : p.Prime) (hs : p%3=1) : ∃ q : R, N q=p := by
  let : Fact p.Prime := ⟨hp⟩
  have d : 3∣Fintype.card (ZMod p)ˣ := by
    simp [ZMod.card_units_eq_totient,Nat.totient_prime hp]; omega
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 d
  let a := (v : ZMod p).val
  have av : (a : ZMod p)=v := ZMod.natCast_zmod_val _
  have cube : (v:ZMod p)^3=1 := by
    exact congrArg Units.val (show v^3=1 by rw [←hv,pow_orderOf_eq_one])
  have nv : (v:ZMod p)≠1 := by
    intro he
    have he' : v=1 := Units.ext he
    simp [he'] at hv
  have F : (a:ZMod p)^2+a+1=0 := by
    rw [av]
    apply (mul_eq_zero.mp (show ((v:ZMod p)-1)*(v^2+v+1)=0 by linear_combination cube)).resolve_left
      (sub_ne_zero.mpr nv)
  let u : R := ⟨(a:ℤ),1⟩
  have div : (p:ℤ)∣u.norm := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [norm_formula,u] using F
  have np : ¬Prime (p:R) := by
    intro prime
    have h : (p:R)∣u*star u := by
      rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      obtain ⟨m,h⟩ := div
      exact ⟨(m:R),by simp [h]⟩
    have no (x : R) (hx : x.im=1 ∨ x.im= -1) : ¬(p:R)∣x := by
      rintro ⟨y,hy⟩
      have im := congrArg QuadraticAlgebra.im hy
      simp at im
      have hd : (p:ℤ)∣x.im := ⟨_,im⟩
      have no1 : ¬(p:ℤ)∣1 := by exact_mod_cast hp.not_dvd_one
      rcases hx with he|he <;> rw [he] at hd
      · exact no1 hd
      · exact no1 (Int.dvd_neg.mp hd)
    exact (prime.dvd_mul.mp h).elim (no _ (Or.inl rfl)) (no _ (Or.inr rfl))
  have notu : ¬IsUnit (p:R) := by
    rw [unit_iff,N_nat]; exact ne_of_gt (one_lt_pow₀ hp.one_lt (by decide))
  by_contra! nex
  apply np
  apply irreducible_iff_prime.mp
  refine ⟨notu,fun x y he => ?_⟩
  by_contra! nu
  have h := congrArg N he
  rw [N_nat,N_mul] at h
  exact nex _ ((hp.mul_eq_prime_sq_iff (mt (unit_iff _).mpr nu.1)
    (mt (unit_iff _).mpr nu.2)).mp h.symm).1

set_option maxHeartbeats 2800000 in
private lemma chamber (a b : ℤ) :
    ∃ u v : ℤ, 0 ≤ v ∧ v ≤ u ∧ u^2+u*v+v^2=a^2+a*b+b^2 := by
  have choice : (0≤b ∧ b≤a) ∨ (0≤a ∧ a≤b) ∨
      (0≤ -b ∧ -b≤ -a) ∨ (0≤ -a ∧ -a≤ -b) ∨
      (0≤ -a-b ∧ -a-b≤a) ∨ (0≤a ∧ a≤ -a-b) ∨
      (0≤ -a-b ∧ -a-b≤b) ∨ (0≤b ∧ b≤ -a-b) ∨
      (0≤a+b ∧ a+b≤ -a) ∨ (0≤ -a ∧ -a≤a+b) ∨
      (0≤a+b ∧ a+b≤ -b) ∨ (0≤ -b ∧ -b≤a+b) := by omega
  rcases choice with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals exact ⟨_,_,h.1,h.2,by ring⟩

set_option maxHeartbeats 2800000 in
lemma sector {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    ∃ a b : ℕ, 0<b ∧ b<a ∧ a<p ∧ a^2+a*b+b^2=p := by
  obtain ⟨q,hq⟩ := split_norm hp hs
  obtain ⟨u,v,hv,hu,h⟩ := chamber q.re q.im
  rw [←norm_formula,←cast_N,hq] at h
  have hu0 := hv.trans hu
  lift v to ℕ using hv
  lift u to ℕ using hu0
  have eq : u^2+u*v+v^2=p := by exact_mod_cast h
  have hl : v≤u := by exact_mod_cast hu
  have pos : 0<v := by
    by_contra! hz
    have h₀ : v=0 := by omega
    exact hp.prime.not_isSquare ⟨u,by simpa [h₀,pow_two] using eq.symm⟩
  have lt : v<u := by
    by_contra! hh
    have e : v=u := le_antisymm hl hh
    have h3 : 3∣p := ⟨u^2,by rw [←eq,e]; ring⟩
    omega
  refine ⟨u,v,pos,lt,?_,eq⟩
  nlinarith [Nat.le_self_pow (by decide : 2≠0) u,pow_pos pos 2]

set_option maxHeartbeats 2800000 in
lemma unique_sector {p : ℕ} (hp : p.Prime) (x y : R) (hx : N x=p) (hy : N y=p)
    (xp : 0<x.im) (xo : x.im<x.re) (yp : 0<y.im) (yo : y.im<y.re) : x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change 0<b at xp; change b<a at xo; change 0<d at yp; change d<c at yo
  have cases (z : R) (hz : N z=p) (div : z ∣ (⟨c,d⟩:R)) :
      ∃ v∈units, (⟨c,d⟩:R)=z*v := by
    obtain ⟨v,e⟩ := div
    have h := congrArg N e
    rw [hy,N_mul,hz] at h
    exact ⟨v,(mem_units _).mpr ((unit_iff _).mpr
      (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h.symm))),e⟩
  rcases split_divides hp hx (x:=(⟨c,d⟩:R)) (by rw [hy]) with div|div
  · obtain ⟨v,hv,e⟩ := cases _ hx div
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have A := congrArg QuadraticAlgebra.re e; have B := congrArg QuadraticAlgebra.im e
    all_goals simp at A B; ext <;> simp <;> omega
  · obtain ⟨v,hv,e⟩ := cases _ ((N_star _).trans hx) div
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have A := congrArg QuadraticAlgebra.re e; have B := congrArg QuadraticAlgebra.im e
    all_goals simp at A B; ext <;> simp <;> omega

set_option maxHeartbeats 2800000 in
def pair (a b : ℕ) : R := ⟨(a:ℤ),(b:ℤ)⟩

set_option maxHeartbeats 2800000 in
@[simp] lemma N_pair (a b : ℕ) : N (pair a b)=a^2+a*b+b^2 := by
  apply Int.ofNat_inj.mp
  rw [cast_N,norm_formula]; simp [pair]

set_option maxHeartbeats 2800000 in
lemma nat_unique {p a b u v : ℕ} (hp : p.Prime) (hb : 0<b) (ha : b<a)
    (hv : 0<v) (hu : v<u) (e : a^2+a*b+b^2=p) (d : u^2+u*v+v^2=p) :
    a=u ∧ b=v := by
  have h := unique_sector hp (pair a b) (pair u v) (by simpa using e) (by simpa using d)
    (by simpa [pair]) (by simpa [pair]) (by simpa [pair]) (by simpa [pair])
  exact ⟨Int.ofNat_inj.mp (congrArg QuadraticAlgebra.re h),
    Int.ofNat_inj.mp (congrArg QuadraticAlgebra.im h)⟩

set_option maxHeartbeats 2800000 in
private lemma find_unique (n c : ℕ) (hc : c<n) (f : ℕ→Bool) (fc : f c)
    (only : ∀ t, f t → t=c) : ((List.range n).find? f).getD 0=c := by
  have some := List.find?_isSome.mpr ⟨c,List.mem_range.mpr hc,fc⟩
  obtain ⟨t,et⟩ := Option.isSome_iff_exists.mp some
  rw [et]; exact only t (List.find?_some et)

set_option maxHeartbeats 2800000 in
theorem specified {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    N (pair (xp p) (yp p))=p := by
  obtain ⟨u,v,hv,hu,up,e⟩ := sector hp hs
  have X : xp p=u := by
    apply find_unique p u up
    · simp; exact ⟨v,hu,hv,e⟩
    · intro t ht; simp at ht
      obtain ⟨b,bt,bp,hb⟩ := ht
      exact (nat_unique hp bp bt hv hu hb e).1
  have Y : yp p=v := by
    apply find_unique p v (hu.trans up)
    · simp; exact ⟨hv,u,⟨hu,up⟩,e⟩
    · intro t ht; simp at ht
      obtain ⟨tp,a,⟨ta,_⟩,h⟩ := ht
      exact (nat_unique hp tp ta hv hu h e).2
  simpa [X,Y] using e

end OMA.AngularSplit
end
section
/- Finite shells of the Eisenstein lattice and the local counting rules.
All sums carry a multiplicative weight; conjugate split primes overlap precisely
on the shell of multiples of their product. -/
namespace OMA.AngularShell
open AngularRing

set_option maxHeartbeats 2800000 in
def coords : ℤ × ℤ ≃ R where
  toFun x := ⟨x.1,x.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 2800000 in
noncomputable def shell (n : ℕ) : Finset R :=
  (((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).map coords.toEmbedding).filter
    (fun x => N x=n)

set_option maxHeartbeats 2800000 in
@[simp] lemma mem_shell (x : R) (n : ℕ) : x∈shell n ↔ N x=n := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨(x.re,x.im),?_,rfl⟩,h⟩
  have e := cast_N x
  rw [h,norm_formula] at e
  have bound (a b : ℤ) (he : (n:ℤ)=a^2+a*b+b^2) : -(n:ℤ)≤a ∧ a≤n := by
    have w := sq_nonneg (2*b+a)
    by_cases hn : n=0
    · subst n
      constructor <;> nlinarith [sq_nonneg a]
    have pos : (1:ℤ) ≤ n := by omega
    constructor <;> by_contra! h
    · nlinarith [mul_nonneg (by omega : 0≤ -a-2) (by omega : 0≤ -a)]
    · nlinarith [mul_nonneg (by omega : 0≤a-2) (by omega : 0≤a)]
  have ha := bound x.re x.im e
  have hb := bound x.im x.re (by linarith)
  simpa using And.intro ha hb

set_option maxHeartbeats 2800000 in
def mult (u : R) (h : u≠0) : R ↪ R := ⟨(u*·),mul_right_injective₀ h⟩

set_option maxHeartbeats 2800000 in
lemma mem_mult (u : R) (h : u≠0) (n : ℕ) (x : R) :
    x ∈ (shell n).map (mult u h) ↔ u∣x ∧ N x=N u*n := by
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨⟨y,rfl⟩,by simpa [mult,N_mul] using congrArg (N u*·) ((mem_shell y n).mp hy)⟩
  · rintro ⟨⟨y,rfl⟩,hN⟩
    rw [N_mul] at hN
    exact Finset.mem_map.mpr ⟨y,(mem_shell _ _).mpr (Nat.eq_of_mul_eq_mul_left (N_pos h) hN),rfl⟩

set_option maxHeartbeats 2800000 in
noncomputable def S (w : R →*₀ ℂ) (n : ℕ) : ℂ := ∑ x ∈ shell n,w x

set_option maxHeartbeats 2800000 in
lemma map_sum (w : R →*₀ ℂ) (u : R) (h : u≠0) (n : ℕ) :
    ∑ x ∈ (shell n).map (mult u h), w x = w u*S w n := by
  simp [S,Finset.sum_map,mult,Finset.mul_sum]

set_option maxHeartbeats 2800000 in
lemma split_union {p : ℕ} (hp : p.Prime) {q : R} (hq : N q=p) (n : ℕ) :
    shell (p*n) = (shell n).map (mult q (norm_prime (hq ▸ hp)).ne_zero) ∪
      (shell n).map (mult (star q) (norm_prime ((N_star q).trans hq ▸ hp)).ne_zero) := by
  ext x
  simp only [Finset.mem_union,mem_mult,mem_shell,N_star,hq]
  constructor
  · intro hx
    exact ((split_divides hp hq (hx ▸ dvd_mul_right p n)).imp (⟨·,hx⟩) (⟨·,hx⟩))
  · exact fun h => h.elim And.right And.right

set_option maxHeartbeats 2800000 in
lemma split_empty {p : ℕ} (hp : p.Prime) (hs : p%3=1) {q : R} (hq : N q=p)
    (n : ℕ) (hn : ¬p∣n) :
    Disjoint ((shell n).map (mult q (norm_prime (hq ▸ hp)).ne_zero))
      ((shell n).map (mult (star q) (norm_prime ((N_star q).trans hq ▸ hp)).ne_zero)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  have hq' := (mem_mult _ _ _ _).mp hx
  have hd := ((norm_prime (hq ▸ hp)).dvd_mul.mp hq'.1).resolve_left (split_distinct hp hs hq)
  obtain ⟨z,rfl⟩ := hd
  have hn' := (mem_shell _ _).mp hv
  exact hn ⟨_,by rw [←hn',N_mul,hq]⟩

set_option maxHeartbeats 2800000 in
lemma split_inter {p : ℕ} (hp : p.Prime) (hs : p%3=1) {q : R} (hq : N q=p)
    (n : ℕ) :
    (shell (p*n)).map (mult q (norm_prime (hq ▸ hp)).ne_zero) ∩
      (shell (p*n)).map (mult (star q) (norm_prime ((N_star q).trans hq ▸ hp)).ne_zero) =
    (shell n).map (mult (q*star q) (mul_ne_zero (norm_prime (hq ▸ hp)).ne_zero
      (norm_prime ((N_star q).trans hq ▸ hp)).ne_zero)) := by
  ext x
  simp only [Finset.mem_inter,mem_mult,N_mul,N_star,hq,mul_assoc]
  constructor
  · rintro ⟨⟨hd,hN⟩,⟨⟨y,hy⟩,_⟩⟩
    rw [hy] at hd
    obtain ⟨v,rfl⟩ := ((norm_prime (hq ▸ hp)).dvd_mul.mp hd).resolve_left (split_distinct hp hs hq)
    exact ⟨⟨v,hy.trans (by ring)⟩,hN⟩
  · rintro ⟨h,hN⟩
    exact ⟨⟨dvd_trans (dvd_mul_right _ _) h,hN⟩,⟨dvd_trans (dvd_mul_left _ _) h,hN⟩⟩

set_option maxHeartbeats 2800000 in
lemma split_first (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hs : p%3=1) {q : R}
    (hq : N q=p) (n : ℕ) (hn : ¬p∣n) :
    S w (p*n)=(w q+w (star q))*S w n := by
  unfold S
  rw [split_union hp hq,Finset.sum_union (split_empty hp hs hq n hn),map_sum,map_sum]
  exact (add_mul ..).symm

set_option maxHeartbeats 2800000 in
lemma split_next (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hs : p%3=1) {q : R}
    (hq : N q=p) (n : ℕ) :
    S w (p*(p*n))+w q*w (star q)*S w n=(w q+w (star q))*S w (p*n) := by
  let l := (shell (p*n)).map (mult q (norm_prime (hq ▸ hp)).ne_zero)
  let r := (shell (p*n)).map (mult (star q) (norm_prime ((N_star q).trans hq ▸ hp)).ne_zero)
  have h := Finset.sum_union_inter (s₁:=l) (s₂:=r) (f:=fun x => w x)
  unfold l r at h
  rw [←split_union,split_inter hp hs hq,map_sum,map_sum,map_sum,map_mul] at h
  · exact h.trans (add_mul ..).symm
  all_goals assumption

set_option maxHeartbeats 2800000 in
lemma all_mult (u : R) (hu : u≠0) (n : ℕ) (D : ∀ x : R, N x=N u*n → u∣x) :
    shell (N u*n) = (shell n).map (mult u hu) := by
  ext x
  simp only [mem_shell,mem_mult]
  exact ⟨fun e => ⟨D _ e,e⟩,And.right⟩

set_option maxHeartbeats 2800000 in
lemma inert_first (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hi : p%3=2) (n : ℕ)
    (hn : ¬p∣n) : S w (p*n)=0 := by
  apply Finset.sum_eq_zero
  intro x hx
  have h := (mem_shell _ _).mp hx
  obtain ⟨y,hy⟩ := inert_divides hp hi (h ▸ dvd_mul_right p n)
  rw [hy,N_mul,N_nat,pow_two,mul_assoc] at h
  exact False.elim (hn ⟨_,(Nat.eq_of_mul_eq_mul_left hp.pos h).symm⟩)

set_option maxHeartbeats 2800000 in
lemma inert_next (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hi : p%3=2) (n : ℕ) :
    S w (p*(p*n))=w (p:R)*S w n := by
  have h := all_mult (p:R) (inert_prime p hp hi).ne_zero n fun x h =>
    inert_divides hp hi (by rw [h,N_nat,pow_two,mul_assoc]; exact dvd_mul_right _ _)
  rw [N_nat,pow_two,mul_assoc] at h
  unfold S; rw [h,map_sum]; rfl

set_option maxHeartbeats 2800000 in
lemma ram_step (w : R →*₀ ℂ) (n : ℕ) : S w (3*n)=w ram*S w n := by
  have h := all_mult ram ram_prime.ne_zero n fun x h =>
    ram_divides (by rw [h,ram_norm]; exact dvd_mul_right _ _)
  rw [ram_norm] at h
  unfold S; rw [h,map_sum]; rfl

set_option maxHeartbeats 2800000 in
def geom (x y : ℂ) (k : ℕ) : ℂ := ∑ j ∈ Finset.range (k+1), x^(k-j)*y^j

set_option maxHeartbeats 2800000 in
lemma geom_zero (x y : ℂ) : geom x y 0=1 := by simp [geom]

set_option maxHeartbeats 2800000 in
lemma geom_succ (x y : ℂ) (k : ℕ) : geom x y (k+1)=x*geom x y k+y^(k+1) := by
  unfold geom
  rw [Finset.sum_range_succ,Finset.mul_sum]
  simp only [Nat.sub_self,pow_zero,one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k+1-j=k-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
  ring

set_option maxHeartbeats 2800000 in
lemma geom_rec (x y : ℂ) (k : ℕ) :
    geom x y (k+2)+x*y*geom x y k=(x+y)*geom x y (k+1) := by
  rw [geom_succ x y (k+1),geom_succ x y k,pow_succ y (k+1)]
  ring

set_option maxHeartbeats 2800000 in
lemma arith_mult (v : ℕ→ℂ) : (AngularLog.arithmetic v).IsMultiplicative :=
  ⟨map_one (AngularLog.lift v),fun {_ _} _ => map_mul (AngularLog.lift v) ..⟩

set_option maxHeartbeats 2800000 in
lemma arith_power (a b : ℕ→ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (AngularLog.arithmetic a * AngularLog.arithmetic b) (p^k) = geom (a p) (b p) k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun u v =>
    AngularLog.arithmetic a u*AngularLog.arithmetic b v),Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have le : j ≤ k := by simpa using Finset.mem_range.mp hj
  have div : p^k/p^j=p^(k-j) := by
    conv_lhs => rw [←Nat.sub_add_cancel le,pow_add]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
  simp [div,AngularLog.arithmetic,AngularLog.lift_prime _ hp]

set_option maxHeartbeats 2800000 in
lemma split_pow (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hs : p%3=1) {q : R}
    (hq : N q=p) (n : ℕ) (hn : ¬p∣n) (k : ℕ) :
    S w (p^k*n)=geom (w q) (w (star q)) k*S w n := by
  induction k using Nat.twoStepInduction with
  | zero => simp [geom_zero]
  | one => simpa [geom_succ,geom_zero] using split_first w hp hs hq n hn
  | more k ha hb =>
    have h := split_next w hp hs hq (p^k*n)
    rw [show p*(p^k*n)=p^(k+1)*n by rw [pow_succ',mul_assoc],
      show p*(p^(k+1)*n)=p^(k+2)*n by rw [pow_succ' p (k+1),mul_assoc],ha,hb] at h
    linear_combination h - S w n*geom_rec (w q) (w (star q)) k

set_option maxHeartbeats 2800000 in
lemma inert_pow (w : R →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hi : p%3=2) (hw : w (p:R)=1)
    (n : ℕ) (hn : ¬p∣n) (k : ℕ) : S w (p^k*n)=geom 1 (-1) k*S w n := by
  induction k using Nat.twoStepInduction with
  | zero => simp [geom_zero]
  | one => simpa [geom_succ,geom_zero] using inert_first w hp hi n hn
  | more k ha hb =>
    have h := inert_next w hp hi (p^k*n)
    rw [show p*(p^k*n)=p^(k+1)*n by rw [pow_succ',mul_assoc],
      show p*(p^(k+1)*n)=p^(k+2)*n by rw [pow_succ' p (k+1),mul_assoc],ha,hw,one_mul] at h
    linear_combination h - S w n*geom_rec 1 (-1) k

set_option maxHeartbeats 2800000 in
lemma shell_coeff (w : R →*₀ ℂ) (a b : ℕ→ℂ) (hunit : ∀ u∈units, w u=1)
    (h3 : w ram=0 ∧ a 3=0 ∧ b 3=0) (h2 : w 2=0 ∧ a 2=0 ∧ b 2=0)
    (hs : ∀ p : ℕ, p.Prime → p%3=1 → ∃ q : R, N q=p ∧ a p=w q ∧ b p=w (star q))
    (hi : ∀ p : ℕ, p.Prime → p%3=2 → p ≠ 2 → w (p:R)=1 ∧ a p=1 ∧ b p= -1) (n : ℕ) :
    S w n=6*((AngularLog.arithmetic a*AngularLog.arithmetic b) n) := by
  let c := AngularLog.arithmetic a*AngularLog.arithmetic b
  have cm := (arith_mult a).mul (arith_mult b)
  induction n using Nat.recOnPrimePow with
  | zero =>
    rw [ArithmeticFunction.map_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro x hx
    have e := (mem_shell _ _).mp hx
    by_cases h : x=0
    · simp [h]
    · exact False.elim ((N_pos h).ne' e)
  | one =>
    have un : shell 1=units := by ext x; rw [mem_shell,mem_units,unit_iff]
    simp [S,un,Finset.sum_congr rfl hunit,card_units,cm.map_one]
  | prime_pow_mul n p k hp hn hk ih =>
    have cop : (p^k).Coprime n := (hp.coprime_iff_not_dvd.mpr hn).pow_left _
    rw [cm.map_mul_of_coprime cop,arith_power a b hp]
    suffices H : S w (p^k*n)=geom (a p) (b p) k*S w n by rw [H,ih]; ring
    rcases show p=3 ∨ p%3=1 ∨ p%3=2 by
      by_cases h : p%3=0
      · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
      · omega with h|h|h
    · subst p
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [pow_succ',mul_assoc,ram_step,h3.1,h3.2.1,h3.2.2,geom_succ]
    · obtain ⟨q,hq,ha,hb⟩ := hs p hp h
      rw [ha,hb]; exact split_pow w hp h hq n hn k
    · by_cases h2' : p = 2
      · subst p
        rw [h2.2.1, h2.2.2]
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [geom_succ]
        simp only [zero_mul, zero_add, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow]
        apply Finset.sum_eq_zero
        intro x hx
        have e := (mem_shell _ _).mp hx
        have d : 2 ∣ N x := by rw [e, pow_succ, mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right 2 n) _
        obtain ⟨y,rfl⟩ := inert_divides Nat.prime_two (by decide) d
        rw [map_mul, Nat.cast_ofNat, h2.1, zero_mul]
      · obtain ⟨hw,ha,hb⟩ := hi p hp h h2'
        rw [ha,hb]; exact inert_pow w hp h hw n hn k

end OMA.AngularShell
end
section
/- The angular character on the lattice, its values at units and the ramified
prime, and the character with its ramified factor deleted. -/
namespace OMA.AngularWeight
open AngularRing AngularShell Complex
open scoped ComplexConjugate

set_option maxHeartbeats 2800000 in
noncomputable def place : R →+* ℂ :=
  (QuadraticAlgebra.lift ⟨AngularSeven.eta,by
    simp only [neg_one_zsmul,one_zsmul]; linear_combination AngularSeven.eta_sq⟩).toRingHom

set_option maxHeartbeats 2800000 in
lemma place_def (x : R) : place x=(x.re:ℂ)+x.im*AngularSeven.eta := by
  change x.re • (1:ℂ) + x.im • AngularSeven.eta=_
  simp

set_option maxHeartbeats 2800000 in
lemma place_star (x : R) : place (star x)=conj (place x) := by
  have e : conj AngularSeven.eta=1-AngularSeven.eta := by
    unfold AngularSeven.eta
    simp only [map_div₀,map_add,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal,
      show conj (2:ℂ)=2 from map_ofNat _ _]
    ring
  simp [place_def,e]; ring

set_option maxHeartbeats 2800000 in
lemma norm_place (x : R) : ‖place x‖^2=(N x:ℝ) := by
  have h := congrArg place (mul_conj x)
  rw [map_mul,place_star,Complex.mul_conj,map_natCast] at h
  rw [←Complex.normSq_eq_norm_sq]
  exact_mod_cast (show (Complex.normSq (place x):ℂ)=(N x:ℂ) from h)

set_option maxHeartbeats 2800000 in
noncomputable def W (m : ℕ) (hm : m≠0) : R →*₀ ℂ where
  toFun x := (place x / (‖place x‖:ℂ))^m
  map_zero' := by simp [hm]
  map_one' := by simp
  map_mul' x y := by simp [mul_div_mul_comm,mul_pow]

set_option maxHeartbeats 2800000 in
lemma W_posNat (m : ℕ) (hm : m≠0) (n : ℕ) (hn : n≠0) : W m hm (n:R)=1 := by
  simp [W,hn]

set_option maxHeartbeats 2800000 in
lemma W_units (k : ℕ) (hk : k≠0) {u : R} (hu : u∈units) :
    W (6*k) (by positivity) u=1 := by
  have hn := (unit_iff _).mp ((mem_units _).mp hu)
  have norm : ‖place u‖=1 := by nlinarith [norm_place u,norm_nonneg (place u),show (N u:ℝ)=1 by simp [hn]]
  have power : u^6=1 := by
    simp only [units,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp [W,norm,pow_mul,←map_pow,power]

set_option maxHeartbeats 2800000 in
lemma W_ram (k : ℕ) (hk : k≠0) : W (6*k) (by positivity) ram=(-1:ℂ)^k := by
  have r6 : ram^6=(-27:R) := by decide
  have n3 : ((‖place ram‖:ℝ):ℂ)^2=3 := by exact_mod_cast (by simpa [ram_norm] using norm_place ram : ‖place ram‖^2=3)
  have n27 : ((‖place ram‖:ℝ):ℂ)^6=27 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,n3]; norm_num
  change (place ram / (‖place ram‖:ℂ))^(6*k)=_
  rw [pow_mul,div_pow,←map_pow,r6,n27]
  rw [map_neg,show place (27:R)=27 from map_ofNat _ _]; norm_num

set_option maxHeartbeats 2800000 in
noncomputable def unram (w : R →*₀ ℂ) : R →*₀ ℂ where
  toFun x := if 3∣N x then 0 else w x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    simp only [N_mul,Nat.prime_three.dvd_mul,map_mul]
    split_ifs <;> simp_all

set_option maxHeartbeats 2800000 in
lemma W_arg (m : ℕ) (hm : m≠0) (x : R) (hx : place x ≠ 0) :
    W m hm x=exp (((m:ℂ)*(place x).arg)*I) := by
  have hn : (‖place x‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have h : place x/(‖place x‖:ℂ)=exp ((place x).arg*I) :=
    (div_eq_iff hn).mpr (by rw [mul_comm,norm_mul_exp_arg_mul_I])
  simp only [W,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,h,←Complex.exp_nat_mul,mul_assoc]

set_option maxHeartbeats 2800000 in
lemma W_star (m : ℕ) (hm : m≠0) (x : R) : W m hm (star x)=conj (W m hm x) := by
  simp [W,place_star]

end OMA.AngularWeight
end
section
/- Regroup the absolutely convergent lattice series by norm, remove the
ramified prime, and identify the resulting Euler factors. -/
namespace OMA.AngularArithmetic
open Complex AngularRing AngularShell AngularWeight OeisA218585
open scoped ComplexConjugate

set_option maxHeartbeats 2800000 in
noncomputable def E (w : R →*₀ ℂ) (s : ℂ) (x : R) := w x * (N x:ℂ)^(-s)

set_option maxHeartbeats 2800000 in
lemma E_mul (w : R →*₀ ℂ) (s : ℂ) (x y : R) : E w s (x*y)=E w s x*E w s y := by
  simp [E,N_mul,Complex.natCast_mul_natCast_cpow]; ring

set_option maxHeartbeats 2800000 in
lemma place_coords (u : ℤ×ℤ) : place (coords u)=AngularTail.z u := by rw [place_def]; rfl

set_option maxHeartbeats 2800000 in
lemma E_eq_g (m : ℕ) (hm : m≠0) (s : ℂ) (x : R) :
    E (W m hm) s x=AngularTail.g m s (place x) := by
  by_cases h : place x=0
  · simp [E,W,AngularTail.g,h,hm]
  simp only [E,W,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,AngularTail.g,if_neg h]
  congr 1
  have n : (N x:ℂ)=(‖place x‖:ℂ)^2 := by exact_mod_cast (norm_place x).symm
  rw [n,show -2*s=(2:ℕ)*(-s) by push_cast; ring]
  symm
  apply Complex.cpow_nat_mul'
  all_goals simp [Complex.arg_ofReal_of_nonneg (norm_nonneg _),Real.pi_pos.le,Real.pi_pos]

set_option maxHeartbeats 2800000 in
lemma E_summable (m : ℕ) (hm : m≠0) {s : ℂ} (hs : 1<s.re) :
    Summable (E (W m hm) s) := by
  apply coords.summable_iff.mp
  simpa only [Function.comp_def,E_eq_g,place_coords] using (AngularTail.original m s hs).of_norm

set_option maxHeartbeats 2800000 in
lemma E_unram (w : R →*₀ ℂ) (s : ℂ) (x : R) :
    E (unram w) s x=(if 3∣N x then 0 else E w s x) := by
  by_cases h : 3∣N x <;> simp [unram,h,E]

set_option maxHeartbeats 2800000 in
lemma unram_sum (w : R →*₀ ℂ) (s : ℂ) (su : Summable (E w s)) :
    (∑' x, E (unram w) s x)=(1-E w s ram)*(∑' x, E w s x) := by
  let bad : Set R := {x | 3∣N x}
  have rs : Summable (bad.indicator (E w s)) := su.indicator _
  have difference : ∀ x, E (unram w) s x = E w s x - bad.indicator (E w s) x := by
    intro x; rw [E_unram]; by_cases h : 3∣N x <;> simp [bad,h,Set.indicator]
  have support : Function.support (bad.indicator (E w s)) ⊆ Set.range (ram*·) := by
    intro x hx
    have h : x∈bad := Set.support_indicator_subset hx
    obtain ⟨v,e⟩ := ram_divides h
    exact ⟨v,e.symm⟩
  have eq := (mul_right_injective₀ ram_prime.ne_zero).tsum_eq support
  have scale (x : R) : bad.indicator (E w s) (ram*x)=E w s ram*E w s x := by
    rw [Set.indicator_of_mem (by simp [bad,N_mul,ram_norm] : ram*x∈bad),E_mul]
  rw [tsum_congr difference,su.tsum_sub rs,←eq,tsum_congr scale,tsum_mul_left]
  ring

set_option maxHeartbeats 2800000 in
lemma by_shell (w : R →*₀ ℂ) (s : ℂ) (su : Summable (E w s)) :
    ∑' x, E w s x = ∑' n : ℕ, S w n*(n:ℂ)^(-s) := by
  rw [←(su.hasSum.tsum_fiberwise N).tsum_eq]
  refine tsum_congr fun n => ?_
  have seteq : N ⁻¹' ({n}:Set ℕ)=(shell n : Set R) := by ext x; simp
  rw [seteq,Finset.tsum_subtype']
  unfold S
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [E,(mem_shell _ _).mp hx]

set_option maxHeartbeats 2800000 in
noncomputable def fac (p : ℕ) := AngularSplit.pair (xp p) (yp p)
set_option maxHeartbeats 2800000 in
lemma place_fac (p : ℕ) : place (fac p)=
    (⟨(xp p:ℝ)+(yp p:ℝ)/2,Real.sqrt 3*(yp p:ℝ)/2⟩:ℂ) := by
  apply Complex.ext <;> simp [place_def,fac,AngularSplit.pair,AngularSeven.eta,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

end OMA.AngularArithmetic
end

section
/- The cubic ray class character of the Eisenstein integers modulo 6. Its kernel
consists of the elements congruent to a unit modulo 6; it vanishes on the elements
whose norm is divisible by 2 or 3. The values are cube roots of unity. -/
namespace OMA.CubicChar
open AngularRing AngularShell AngularWeight AngularArithmetic Complex Real
open scoped ComplexConjugate

abbrev Res := ZMod 6 × ZMod 6

set_option maxHeartbeats 2800000 in
def red (x : R) : Res := ((x.re : ZMod 6), (x.im : ZMod 6))

set_option maxHeartbeats 2800000 in
def rmul (a b : Res) : Res := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1 + a.2*b.2)

set_option maxHeartbeats 2800000 in
def rconj (a : Res) : Res := (a.1 + a.2, -a.2)

set_option maxHeartbeats 2800000 in
def n6 (a : Res) : ZMod 6 := a.1^2 + a.1*a.2 + a.2^2

set_option maxHeartbeats 2800000 in
lemma red_mul (x y : R) : red (x*y) = rmul (red x) (red y) := by
  simp only [red, rmul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  push_cast
  refine Prod.ext ?_ ?_ <;> ring

set_option maxHeartbeats 2800000 in
lemma red_star (x : R) : red (star x) = rconj (red x) := by
  simp only [red, rconj, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  push_cast
  refine Prod.ext ?_ ?_ <;> ring

set_option maxHeartbeats 2800000 in
lemma red_N (x : R) : ((N x : ℕ) : ZMod 6) = n6 (red x) := by
  have h := cast_N x
  rw [norm_formula] at h
  have h' : ((N x : ℤ) : ZMod 6) = ((x.re^2+x.re*x.im+x.im^2 : ℤ) : ZMod 6) := by rw [h]
  push_cast at h'
  simpa [n6, red] using h'

set_option maxHeartbeats 2800000 in
def tab (r : Res) : Option (ZMod 3) :=
  if r ∈ ([(0,1),(0,5),(1,0),(1,5),(5,0),(5,1)] : List Res) then some 0
  else if r ∈ ([(1,2),(2,3),(3,1),(3,5),(4,3),(5,4)] : List Res) then some 1
  else if r ∈ ([(1,3),(2,1),(3,2),(3,4),(4,5),(5,3)] : List Res) then some 2
  else none

set_option maxHeartbeats 2800000 in
lemma tab_mul : ∀ r s : Res, tab (rmul r s) =
    (tab r).bind (fun i => (tab s).map (fun j => i + j)) := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma tab_conj : ∀ r : Res, tab (rconj r) = (tab r).map (fun i => -i) := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma tab_none : ∀ r : Res, tab r = none ↔ (2 ∣ (n6 r).val ∨ 3 ∣ (n6 r).val) := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma tab_inv : ∀ r : Res, rmul (3,4) (rmul (1,2) r) = r := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma tab_inv' : ∀ r : Res, rmul (1,2) (rmul (3,4) r) = r := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma tab_gen : tab (1,2) = some 1 := by decide

set_option maxHeartbeats 2800000 in
noncomputable def om : ℂ := Complex.exp (((2*π/3 : ℝ) : ℂ) * I)

set_option maxHeartbeats 2800000 in
lemma om_pow (n : ℕ) : om^n = Complex.exp ((((n:ℝ)*(2*π/3) : ℝ) : ℂ) * I) := by
  rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

set_option maxHeartbeats 2800000 in
lemma om_cube : om^3 = 1 := by
  rw [om_pow]
  have : (((3:ℕ):ℝ)*(2*π/3) : ℝ) = 2*π := by push_cast; ring
  rw [this]
  simpa using Complex.exp_two_pi_mul_I

set_option maxHeartbeats 2800000 in
lemma om_pow_mod (n : ℕ) : om^n = om^(n%3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, om_cube, one_pow, one_mul]

set_option maxHeartbeats 2800000 in
lemma norm_om_pow (n : ℕ) : ‖om^n‖ = 1 := by
  rw [om_pow, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 2800000 in
lemma norm_om : ‖om‖ = 1 := by simpa using norm_om_pow 1

set_option maxHeartbeats 2800000 in
lemma om_pow_ne_one (n : ℕ) (hn : n%3 ≠ 0) : om^n ≠ 1 := by
  rw [om_pow_mod, om_pow]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hm' := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, add_zero, sub_zero, Complex.mul_re] at hm'
  have hpi := Real.pi_pos
  have key : ((n%3 : ℕ):ℝ) = 3*m := by nlinarith
  have hlt : (n%3 : ℕ) < 3 := Nat.mod_lt _ (by norm_num)
  have hpos : 0 < (n%3 : ℕ) := Nat.pos_of_ne_zero hn
  have h1 : (0:ℝ) < 3*m := by rw [← key]; exact_mod_cast hpos
  have h2 : (3*m : ℝ) < 3 := by rw [← key]; exact_mod_cast hlt
  have hm1 : (0:ℤ) < m := by exact_mod_cast (by linarith : (0:ℝ) < m)
  have hm2 : m < (1:ℤ) := by exact_mod_cast (by linarith : (m:ℝ) < 1)
  omega

set_option maxHeartbeats 2800000 in
lemma om_congr (k a b : ℕ) (h : a%3 = b%3) : om^(k*a) = om^(k*b) := by
  rw [om_pow_mod (k*a), om_pow_mod (k*b), Nat.mul_mod, h, ← Nat.mul_mod]

set_option maxHeartbeats 2800000 in
lemma om_ne_zero : om ≠ 0 := Complex.exp_ne_zero _

set_option maxHeartbeats 2800000 in
lemma conj_om : conj om = om^2 := by
  have h1 : om * conj om = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have := norm_om_pow 1
    rw [pow_one] at this
    rw [this]; norm_num
  have h2 : om * om^2 = 1 := by rw [← pow_succ', om_cube]
  exact mul_left_cancel₀ om_ne_zero (h1.trans h2.symm)

set_option maxHeartbeats 2800000 in
/-- The character values on residues. -/
noncomputable def ctab (k : ℕ) (r : Res) : ℂ :=
  match tab r with
  | none => 0
  | some i => om^(k*i.val)

set_option maxHeartbeats 2800000 in
lemma ctab_mul (k : ℕ) (r s : Res) : ctab k (rmul r s) = ctab k r * ctab k s := by
  unfold ctab
  rw [tab_mul]
  cases hr : tab r <;> cases hs : tab s <;> simp only [Option.bind, Option.map, zero_mul, mul_zero]
  rename_i i j
  rw [← pow_add, ← mul_add]
  apply om_congr
  rw [ZMod.val_add, Nat.mod_mod]

set_option maxHeartbeats 2800000 in
lemma norm_ctab_le (k : ℕ) (r : Res) : ‖ctab k r‖ ≤ 1 := by
  unfold ctab
  cases tab r <;> simp [norm_om]

set_option maxHeartbeats 2800000 in
lemma ctab_conj (k : ℕ) (r : Res) : ctab k (rconj r) = conj (ctab k r) := by
  unfold ctab
  rw [tab_conj]
  cases hr : tab r <;> simp only [Option.map, map_zero]
  rename_i i
  rw [map_pow, conj_om, ← pow_mul, show 2*(k*i.val) = k*(2*i.val) by ring]
  apply om_congr
  fin_cases i <;> rfl

set_option maxHeartbeats 2800000 in
lemma sum_ctab (k : ℕ) (hk : k%3 ≠ 0) : ∑ r : Res, ctab k r = 0 := by
  let e : Res ≃ Res := ⟨rmul (1,2), rmul (3,4), tab_inv, tab_inv'⟩
  have h := Equiv.sum_comp e (ctab k)
  have hg : ctab k (1,2) = om^k := by
    simp only [ctab, tab_gen]; rw [show (ZMod.val (1:ZMod 3)) = 1 from rfl, mul_one]
  simp only [e, Equiv.coe_fn_mk, ctab_mul, hg, ← Finset.mul_sum] at h
  have hne := om_pow_ne_one k hk
  have : (om^k - 1) * ∑ r : Res, ctab k r = 0 := by rw [sub_mul, h]; ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0

set_option maxHeartbeats 2800000 in
/-- The cubic character, as a multiplicative function on the Eisenstein integers. -/
noncomputable def chi (k : ℕ) : R →*₀ ℂ where
  toFun x := ctab k (red x)
  map_zero' := by
    have h0 : tab (0,0) = none := by decide
    have : red 0 = (0,0) := by simp [red]
    simp only [this, ctab, h0]
  map_one' := by
    have h1 : tab (1,0) = some 0 := by decide
    have : red 1 = (1,0) := by simp [red, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp only [this, ctab, h1]
    simp
  map_mul' x y := by simp only [red_mul, ctab_mul]

set_option maxHeartbeats 2800000 in
lemma chi_apply (k : ℕ) (x : R) : chi k x = ctab k (red x) := rfl

end OMA.CubicChar
end
section
/- Continuation of the lattice series of the cubic character: the lattice splits into
the 36 cosets of six times itself, the character is constant on each coset, and the
character values sum to zero, so only the absolutely convergent translation
differences of `AngularTail` remain. The Euler factorization follows the shell
counting of `AngularShell`. -/
namespace OMA.CubicChar
open AngularRing AngularShell AngularWeight AngularArithmetic Complex Real ArithmeticFunction
open scoped ComplexConjugate

set_option maxHeartbeats 2800000 in
lemma place_eq_zero {x : R} (h : place x = 0) : x = 0 := by
  have hn := norm_place x
  rw [h, norm_zero] at hn
  have h0 : N x = 0 := by
    have : (N x : ℝ) = 0 := by rw [← hn]; norm_num
    exact_mod_cast this
  by_contra hx
  exact (N_pos hx).ne' h0

set_option maxHeartbeats 2800000 in
lemma E_chi (k : ℕ) (s : ℂ) (x : R) :
    E (chi k) s x = chi k x * AngularTail.g 0 s (place x) := by
  by_cases h : place x = 0
  · simp [E, place_eq_zero h, AngularTail.g]
  simp only [E, AngularTail.g, if_neg h, pow_zero, one_mul]
  congr 1
  have n : (N x:ℂ)=(‖place x‖:ℂ)^2 := by exact_mod_cast (norm_place x).symm
  rw [n,show -2*s=(2:ℕ)*(-s) by push_cast; ring]
  symm
  apply Complex.cpow_nat_mul'
  all_goals simp [Complex.arg_ofReal_of_nonneg (norm_nonneg _),Real.pi_pos.le,Real.pi_pos]

set_option maxHeartbeats 2800000 in
def split6 : Res × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun q := (6*q.2.1 + (q.1.1.val : ℤ), 6*q.2.2 + (q.1.2.val : ℤ))
  invFun u := (((u.1 : ZMod 6), (u.2 : ZMod 6)), (u.1/6, u.2/6))
  left_inv := by
    rintro ⟨⟨i,j⟩,a,b⟩
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    have h6 : ((6:ℤ) : ZMod 6) = 0 := by decide
    simp only [Int.cast_add, Int.cast_mul, h6, zero_mul, zero_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Prod.mk.injEq, true_and]
    constructor <;> omega
  right_inv := by
    rintro ⟨x,y⟩
    have hx := ZMod.val_intCast (n := 6) x
    have hy := ZMod.val_intCast (n := 6) y
    simp only [Prod.mk.injEq]
    constructor <;> omega

set_option maxHeartbeats 2800000 in
lemma red_split (q : Res × (ℤ × ℤ)) : red (AngularShell.coords (split6 q)) = q.1 := by
  obtain ⟨⟨i,j⟩,a,b⟩ := q
  have h6 : (6 : ZMod 6) = 0 := by decide
  simp [red, split6, AngularShell.coords, h6]

set_option maxHeartbeats 2800000 in
noncomputable def zr (r : Res) : ℂ := AngularTail.z ((r.1.val:ℤ),(r.2.val:ℤ))

set_option maxHeartbeats 2800000 in
lemma z_split (q : Res × (ℤ × ℤ)) :
    AngularTail.z (split6 q) = 6*AngularTail.z q.2 + zr q.1 := by
  obtain ⟨⟨i,j⟩,a,b⟩ := q
  simp only [AngularTail.z, zr, split6, Equiv.coe_fn_mk]
  push_cast
  ring

set_option maxHeartbeats 2800000 in
noncomputable def cont (k : ℕ) (s : ℂ) : ℂ :=
  ∑ r : Res, ctab k r * ∑' v : ℤ×ℤ,
    (AngularTail.g 0 s (6*AngularTail.z v + zr r) - AngularTail.g 0 s (6*AngularTail.z v))

set_option maxHeartbeats 2800000 in
lemma cont_analytic (k : ℕ) (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (cont k) s := by
  show AnalyticAt ℂ (fun t => ∑ r : Res, ctab k r * ∑' v : ℤ×ℤ,
    (AngularTail.g 0 t (6*AngularTail.z v + zr r) - AngularTail.g 0 t (6*AngularTail.z v))) s
  apply Finset.analyticAt_fun_sum
  intro r _
  exact analyticAt_const.mul (AngularTail.translated 0 6 (zr r) s (by norm_num) hs)

set_option maxHeartbeats 2800000 in
lemma lattice_summable (k : ℕ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun u : ℤ×ℤ => E (chi k) s (AngularShell.coords u)) := by
  apply Summable.of_norm_bounded (AngularTail.original 0 s hs)
  intro u
  rw [E_chi, place_coords, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_ctab_le k _)

set_option maxHeartbeats 2800000 in
lemma cont_eq (k : ℕ) (hk : k%3 ≠ 0) (s : ℂ) (hs : 1 < s.re) :
    cont k s = ∑' u : ℤ×ℤ, E (chi k) s (AngularShell.coords u) := by
  have hE (u : ℤ×ℤ) : E (chi k) s (AngularShell.coords u) =
      ctab k (red (AngularShell.coords u)) * AngularTail.g 0 s (AngularTail.z u) := by
    rw [E_chi, chi_apply, place_coords]
  have sumF := lattice_summable k s hs
  simp_rw [hE] at sumF
  have hsplit (q : Res × (ℤ×ℤ)) :
      ctab k (red (AngularShell.coords (split6 q))) * AngularTail.g 0 s (AngularTail.z (split6 q)) =
      ctab k q.1 * AngularTail.g 0 s (6*AngularTail.z q.2 + zr q.1) := by
    rw [red_split, z_split]
  have sumQ : Summable (fun q : Res × (ℤ×ℤ) =>
      ctab k q.1 * AngularTail.g 0 s (6*AngularTail.z q.2 + zr q.1)) := by
    have h := (split6.summable_iff).mpr sumF
    exact h.congr hsplit
  have shifted (r : Res) : Summable (fun v : ℤ×ℤ => AngularTail.g 0 s (6*AngularTail.z v + zr r)) :=
    (AngularTail.shifted 0 6 (zr r) s (by norm_num) hs).of_norm
  have base : Summable (fun v : ℤ×ℤ => AngularTail.g 0 s (6*AngularTail.z v)) :=
    (AngularTail.original_scaled 0 6 s (by norm_num) hs).of_norm
  have tot : ∑' u : ℤ×ℤ, ctab k (red (AngularShell.coords u)) * AngularTail.g 0 s (AngularTail.z u) =
      ∑ r : Res, ∑' v : ℤ×ℤ, ctab k r * AngularTail.g 0 s (6*AngularTail.z v + zr r) := by
    rw [← split6.tsum_eq, tsum_congr hsplit]
    have h1 : ∀ r : Res, Summable (fun v : ℤ×ℤ =>
        ctab k r * AngularTail.g 0 s (6*AngularTail.z v + zr r)) :=
      fun r => (shifted r).mul_left (ctab k r)
    rw [Summable.tsum_prod' sumQ h1, tsum_fintype]
  have each (r : Res) : ∑' v : ℤ×ℤ, ctab k r * AngularTail.g 0 s (6*AngularTail.z v + zr r) =
      ctab k r * ∑' v : ℤ×ℤ, (AngularTail.g 0 s (6*AngularTail.z v + zr r) -
        AngularTail.g 0 s (6*AngularTail.z v)) +
      ctab k r * ∑' v : ℤ×ℤ, AngularTail.g 0 s (6*AngularTail.z v) := by
    rw [tsum_mul_left, (shifted r).tsum_sub base]; ring
  rw [tsum_congr hE, tot, Finset.sum_congr rfl (fun r _ => each r), Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_ctab k hk, zero_mul, add_zero]
  rfl

/-! ### Values at units, ramified and inert primes, and split primes -/

set_option maxHeartbeats 2800000 in
lemma units_tab : ∀ v ∈ units, tab (red v) = some 0 := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma chi_units (k : ℕ) (u : R) (hu : u ∈ units) : chi k u = 1 := by
  rw [chi_apply, ctab, units_tab u hu]; simp

set_option maxHeartbeats 2800000 in
lemma chi_ram (k : ℕ) : chi k ram = 0 := by
  have : tab (red ram) = none := by decide +kernel
  rw [chi_apply, ctab, this]

set_option maxHeartbeats 2800000 in
lemma chi_two (k : ℕ) : chi k 2 = 0 := by
  have : tab (red (2:R)) = none := by decide +kernel
  rw [chi_apply, ctab, this]

set_option maxHeartbeats 2800000 in
lemma chi_star (k : ℕ) (x : R) : chi k (star x) = conj (chi k x) := by
  rw [chi_apply, chi_apply, red_star, ctab_conj]

set_option maxHeartbeats 2800000 in
lemma tab_some_of_N {x : R} (h2 : ¬ 2 ∣ N x) (h3 : ¬ 3 ∣ N x) : ∃ i, tab (red x) = some i := by
  cases ht : tab (red x) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    exfalso
    have hv := (tab_none (red x)).mp ht
    rw [← red_N, ZMod.val_natCast] at hv
    omega

set_option maxHeartbeats 2800000 in
lemma chi_inert (k : ℕ) {p : ℕ} (hp : p.Prime) (hi : p%3=2) (h2 : p ≠ 2) : chi k (p:R) = 1 := by
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have h5 : p % 6 = 5 := by omega
  have hr : red (p:R) = (5,0) := by
    simp only [red, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, Int.cast_natCast,
      Int.cast_zero]
    rw [← ZMod.natCast_mod, h5]; rfl
  have ht : tab (5,0) = some 0 := by decide
  rw [chi_apply, hr, ctab, ht]; simp

set_option maxHeartbeats 2800000 in
noncomputable def ang (k p : ℕ) : ℝ :=
  (k:ℝ) * (((tab (red (fac p))).getD 0).val * (2*π/3))

set_option maxHeartbeats 2800000 in
lemma ang_two_mul (k p : ℕ) : ang (2*k) p = 2 * ang k p := by
  unfold ang; push_cast; ring

set_option maxHeartbeats 2800000 in
lemma chi_fac (k : ℕ) {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    chi k (fac p) = Complex.exp ((ang k p : ℂ) * I) := by
  have hN : N (fac p) = p := AngularSplit.specified hp hs
  have h2 : ¬ 2 ∣ N (fac p) := by
    rw [hN]; intro d
    rcases hp.eq_one_or_self_of_dvd 2 d with h | h <;> omega
  have h3 : ¬ 3 ∣ N (fac p) := by rw [hN]; omega
  obtain ⟨i, hi⟩ := tab_some_of_N h2 h3
  simp only [chi_apply, ctab, hi]
  rw [om_pow]
  unfold ang
  rw [hi]
  congr 2
  simp only [Option.getD_some]
  push_cast
  ring

set_option maxHeartbeats 2800000 in
lemma specified_coeff (k : ℕ) (n : ℕ) :
    S (chi k) n =
      6*((AngularLog.arithmetic (AngularLog.left (ang k)) *
        AngularLog.arithmetic (AngularLog.right (ang k))) n) := by
  apply shell_coeff
  · intro u hu
    exact chi_units k u hu
  · refine ⟨chi_ram k, ?_, ?_⟩ <;> norm_num [AngularLog.left, AngularLog.right]
  · refine ⟨chi_two k, ?_, ?_⟩ <;> norm_num [AngularLog.left, AngularLog.right]
  · intro p hp hs
    refine ⟨fac p, AngularSplit.specified hp hs, ?_, ?_⟩
    · simp [AngularLog.left, hs, chi_fac k hp hs]
    · simp [AngularLog.right, hs, chi_star, chi_fac k hp hs, ← Complex.exp_conj]
  · intro p hp hi h2
    refine ⟨chi_inert k hp hi h2, ?_, ?_⟩ <;> simp [AngularLog.left, AngularLog.right, hi, h2]

set_option maxHeartbeats 2800000 in
theorem factorization (k : ℕ) (s : ℂ) (hs : 1<s.re) :
    (∑' u : ℤ×ℤ, E (chi k) s (AngularShell.coords u))/6 = AngularEuler.euler (ang k) s := by
  let c := AngularLog.arithmetic (AngularLog.left (ang k))*AngularLog.arithmetic (AngularLog.right (ang k))
  have su : Summable (E (chi k) s) := AngularShell.coords.summable_iff.mp (lattice_summable k s hs)
  have lattice : ∑' x, E (chi k) s x = ∑' u : ℤ×ℤ, E (chi k) s (AngularShell.coords u) :=
    (AngularShell.coords.tsum_eq (E (chi k) s)).symm
  have sum := by_shell (chi k) s su
  have coeff : ∀ n, S (chi k) n=6*c n := specified_coeff k
  simp_rw [coeff,mul_assoc] at sum
  rw [tsum_mul_left] at sum
  have Eul : (∑' n : ℕ, c n*(n:ℂ)^(-s))=AngularEuler.euler (ang k) s := by
    rw [←AngularLog.convolution _ _ hs,LSeries_def₀ (show c 0=0 by simp)]
    exact tsum_congr fun n => by simp only [cpow_neg,div_eq_mul_inv]
  rw [Eul, lattice] at sum
  rw [sum]; ring

set_option maxHeartbeats 2800000 in
/-- Analyticity of the incomplete Hecke L-function of the cubic character on the closed
half-plane, its nonvanishing in the open half-plane, and its logarithmic Euler expansion. -/
theorem hecke (k : ℕ) (hk : k%3 ≠ 0) : ∃ (L : ℂ → ℂ) (a : ℕ → ℂ),
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ n, ‖a n‖ ≤ Λ n) ∧ (∀ p : ℕ, p.Prime → a p =
      ((Λ p*(if p%3 = 1 then Real.cos (ang k p) else 0):ℝ):ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv L s/(2*L s) := by
  let a (n : ℕ) : ℂ := AngularEuler.a (ang k) n
  let b (n : ℕ) : ℂ := AngularEuler.b (ang k) n
  let L (s : ℂ) := cont k s / 6
  let Ef (s : ℂ) := Complex.exp (2*LSeries b s)
  have cnt (s : ℂ) (hs : 1<s.re) : L s=Ef s := by
    dsimp only [L,Ef]; rw [cont_eq k hk s hs]; exact factorization k s hs
  have ba (n : ℕ) : ‖a n‖ ≤ Λ n := by
    have h : |AngularEuler.phase (ang k) n| ≤ 1 := by
      dsimp [AngularEuler.phase]; split_ifs <;> simp [abs_cos_le_one]
    simpa [a,AngularEuler.a,abs_mul,abs_of_nonneg vonMangoldt_nonneg] using
      mul_le_mul_of_nonneg_left h (vonMangoldt_nonneg (n:=n))
  have bb (n : ℕ) : ‖b n‖ ≤ 1 := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [b,AngularEuler.b,AngularEuler.a]
    · have pos := Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)
      change ‖a n / ((Real.log n : ℝ) : ℂ)‖ ≤ 1
      have nlog : ‖((Real.log n:ℝ):ℂ)‖ = Real.log n := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
      rw [norm_div,nlog,div_le_one pos]
      exact (ba n).trans vonMangoldt_le_log
  have logb : LSeries.logMul b=a := by
    funext n
    by_cases hn : n≤1
    · interval_cases n <;> simp [LSeries.logMul,b,a,AngularEuler.b,AngularEuler.a]
    · have pos := Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)
      have nz : ((Real.log n:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
      simp only [LSeries.logMul,b,AngularEuler.b,←Complex.natCast_log]
      field_simp
      rfl
  refine ⟨L,a,?_,fun s hs => (cnt s hs) ▸ Complex.exp_ne_zero _,ba,?_,?_⟩
  · intro s hs
    exact (cont_analytic k s hs).div_const
  · intro p hp; simp [a,AngularEuler.a,AngularEuler.phase,hp.minFac_eq,hp.factorization_self]
  · intro s hs
    have ac : LSeries.abscissaOfAbsConv b ≤ (1:ℝ) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
        LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => bb n) (by simpa using hy)
    have hd := @LSeries_hasDerivAt b s (ac.trans_lt (by exact_mod_cast hs))
    rw [logb] at hd
    have d := ((hd.const_mul (2:ℂ)).cexp).deriv
    have e : L =ᶠ[nhds s] Ef := by
      filter_upwards [(isOpen_lt (continuous_const (X:=ℂ)) Complex.continuous_re).mem_nhds hs] with z hz
      exact cnt z hz
    rw [e.deriv_eq,cnt s hs]
    dsimp only [Ef]
    rw [d]; field_simp [Complex.exp_ne_zero]

end OMA.CubicChar
end
section
/- Integrated source: reductions/OeisA218585.conjecture_4.R1.H2.R1.H1.R1 -/
/- We separate the boundary behavior of the angular Dirichlet series
from the real Tauberian theorem and the ordinary prime number theorem in
the progression one modulo three. Subtracting the two nonnegative
coefficient sequences gives the signed angular series. -/
namespace OMA.CubicStep.Top
open Finset OeisA218585 Filter Real ArithmeticFunction
open scoped Topology

set_option maxHeartbeats 2800000 in
/-- Hecke's boundary theorem for the two nonnegative shifts of each angular mode. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 ≠ 0 → ∀ e : ℝ, |e| = 1 →
    let w (n : ℕ) := if n.Prime ∧ n%3=1 then cos (OMA.CubicChar.ang k n) else 0
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      Set.EqOn G (fun s => LSeries (fun n => ((Λ n * (1+e*w n) : ℝ) : ℂ)) s -
        1/(s-1)) {s | 1 < s.re}

set_option maxHeartbeats 2800000 in
/-- A dominated form of the Wiener–Ikehara theorem for a pole with residue one. -/
def H2 : Prop := ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ 2*Λ n) →
  (∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
    Set.EqOn G (fun s => LSeries (fun n => (f n : ℂ)) s - 1/(s-1)) {s | 1 < s.re}) →
  Tendsto (fun N : ℕ => (∑ n ∈ range N, f n)/N) atTop (𝓝 1)

set_option maxHeartbeats 2800000 in
/-- The ordinary prime number theorem and its theta form, with the same strict cutoff. -/
def H3 : Prop :=
  let P (N : ℕ) := (range N).filter fun p => p.Prime ∧ p%3=1
  Tendsto (fun N : ℕ => ((P N).card:ℝ)*Real.log N/N) atTop (𝓝 (1/2:ℝ)) ∧
  Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p)/N) atTop (𝓝 (1/2:ℝ))

end OMA.CubicStep.Top
end
section
/- Integrated source: reductions/OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1 -/
/- For the incomplete Eisenstein Hecke L-function, the two conjugate
prime ideals above a split prime give twice the angular cosine. The
remaining prime-power terms converge uniformly on the closed half-plane. -/
namespace OMA.CubicStep.Boundary

open OeisA218585 Real ArithmeticFunction
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- Analyticity and nonvanishing of the incomplete Hecke L-function of
nonzero angular type, together with its logarithmic Euler expansion.
The factor at the ramified prime three is omitted. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 ≠ 0 → ∃ (L : ℂ → ℂ) (a : ℕ → ℂ),
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0) ∧
    (∀ n, ‖a n‖ ≤ Λ n) ∧
    (∀ p : ℕ, p.Prime → a p = ((Λ p * (if p%3=1 then cos (OMA.CubicChar.ang k p)
      else 0) : ℝ) : ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv L s / (2*L s)

set_option maxHeartbeats 2800000 in
/-- Absolute convergence on the closed boundary for the higher prime powers. -/
def H2 : Prop := ∀ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p=0) → (∀ n, ‖b n‖ ≤ Λ n) →
  ContinuousOn (LSeries b) {s : ℂ | 1 ≤ s.re}

set_option maxHeartbeats 2800000 in
lemma dominated_series {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable a s := by
  apply Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  intro n
  apply LSeries.norm_term_le
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg] using ha n

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.CubicStep.Top.H1 := by
  intro hecke power k hk e _he
  obtain ⟨L,a,hL,ha,hp,logder⟩ := hecke k hk
  let w (n : ℕ) := if n.Prime ∧ n%3=1 then cos (OMA.CubicChar.ang k n) else 0
  let b (n : ℕ) : ℂ := if n.Prime then 0 else a n
  let v (n : ℕ) : ℂ := (Λ n : ℝ)
  have hb n : ‖b n‖ ≤ Λ n := by dsimp [b]; split <;> simp_all only [norm_zero,vonMangoldt_nonneg]
  have H := power b (fun p h => by simp [b,h]) hb
  let F := vonMangoldt.LFunctionResidueClassAux (q:=1) 1
  have fC : ContinuousOn F {s : ℂ | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have lC : ContinuousOn L {s : ℂ | 1 ≤ s.re} := fun s hs => (hL s hs).1.continuousAt.continuousWithinAt
  have dC : ContinuousOn (deriv L) {s : ℂ | 1 ≤ s.re} := fun s hs =>
    (hL s hs).1.deriv.continuousAt.continuousWithinAt
  refine ⟨fun s => F s + (e:ℂ)*(-deriv L s/(2*L s)-LSeries b s), ?_, ?_⟩
  · exact fC.add (continuousOn_const.mul (((dC.neg.div (continuousOn_const.mul lC)
      (fun s hs => mul_ne_zero (by norm_num) (hL s hs).2))).sub H))
  intro s hs
  have hs' : 1<s.re := hs
  have fId : F s = LSeries v s - 1/(s-1) := by
    have old := vonMangoldt.eqOn_LFunctionResidueClassAux (q:=1) isUnit_one hs'
    rw [show F s = _ from old]
    simp only [Nat.totient_one,Nat.cast_one,inv_one,sub_left_inj]
    apply LSeries_congr
    intro n _
    simp [v,vonMangoldt.residueClass,Subsingleton.elim (n:ZMod 1) (1:ZMod 1)]
  have vSumm : LSeriesSummable v s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have aSumm := dominated_series ha hs'
  have bSumm := dominated_series hb hs'
  have recombine : (fun n => ((Λ n*(1+e*w n):ℝ):ℂ)) = v + (e:ℂ) • (a-b) := by
    funext n
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,v,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
    by_cases hn : n.Prime
    · rw [hp n hn]
      by_cases hm : n%3=1 <;> simp [w,b,hn,hm]
      ring
    · simp [w,b,hn]
  change F s + (e:ℂ)*(-deriv L s/(2*L s)-LSeries b s) =
    LSeries (fun n => ((Λ n*(1+e*w n):ℝ):ℂ)) s - 1/(s-1)
  rw [recombine,LSeries_add vSumm ((aSumm.sub bSumm).smul _),LSeries_smul,
    LSeries_sub aSumm bSumm,fId,logder s hs']
  ring

end OMA.CubicStep.Boundary
end
section
/- Integrated source: reductions/OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1 -/
/- The de la Vallée Poussin argument for Eisenstein angular characters.
The two angular frequencies k and 2k leave sufficient positivity to
exclude a zero on the boundary. Only the prime coefficients are needed
for this argument because higher prime powers converge there absolutely. -/
namespace OMA.CubicStep.VP
open OeisA218585 Filter Real ArithmeticFunction
open scoped Topology Classical

set_option maxHeartbeats 2800000 in
/-- Continuation and the logarithmic derivative in the open half-plane. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 ≠ 0 → ∃ (L : ℂ → ℂ) (a : ℕ → ℂ),
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ n, ‖a n‖ ≤ Λ n) ∧ (∀ p : ℕ, p.Prime → a p =
      ((Λ p*(if p%3 = 1 then cos (OMA.CubicChar.ang k p) else 0):ℝ):ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv L s/(2*L s)

set_option maxHeartbeats 2800000 in
/-- The three-four-one trigonometric estimate for split prime coefficients.
The limiting lower bound is -3/2, so -7/4 leaves a fixed margin. -/
def H2 : Prop := ∀ (θ : ℕ → ℝ) (a b : ℕ → ℂ), (∀ n, ‖a n‖ ≤ Λ n) → (∀ n, ‖b n‖ ≤ Λ n) →
  (∀ p : ℕ, p.Prime → a p = ((Λ p*(if p%3 = 1 then cos (θ p) else 0):ℝ):ℂ)) →
  (∀ p : ℕ, p.Prime → b p = ((Λ p*(if p%3 = 1 then cos (2*θ p) else 0):ℝ):ℂ)) →
  ∀ t : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, -(7/4:ℝ) ≤ h *
    (4*(LSeries a ((⟨1,t⟩:ℂ)+h)).re + (LSeries b ((⟨1,2*t⟩:ℂ)+h)).re)

set_option maxHeartbeats 2800000 in
lemma horizontal_order {L : ℂ → ℂ} {a : ℕ → ℂ} {s : ℂ} (sr : s.re = 1)
    (an : AnalyticAt ℂ L s) (nz : ∀ z : ℂ, 1 < z.re → L z ≠ 0)
    (eq : ∀ z : ℂ, 1 < z.re → LSeries a z = -deriv L z/(2*L z)) :
    ∃ m : ℕ, (L s = 0 → 0 < m) ∧
      Tendsto (fun h : ℝ => h*(LSeries a (s+h)).re) (𝓝[>] 0) (𝓝 (-(m:ℝ)/2)) := by
  let z (h : ℝ) := s+(h:ℂ)
  have zl : Tendsto z (𝓝[>] 0) (𝓝 s) := by
    have hc : ContinuousAt (fun h : ℝ => s+(h:ℂ)) 0 := by fun_prop
    simpa [z] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have half (h : ℝ) (hp : 0 < h) : 1 < (z h).re := by simp [z,sr,hp]
  have good : analyticOrderAt L s ≠ ⊤ := by
    intro top
    obtain ⟨h,zero,hp⟩ := ((zl.eventually (analyticOrderAt_eq_top.mp top)).and
      (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h)).exists
    exact nz (z h) (half h hp) zero
  let m := analyticOrderNatAt L s
  obtain ⟨g,ga,gn,eg⟩ := (an.analyticOrderNatAt_eq_iff good).mp (rfl : analyticOrderNatAt L s = m)
  have prodEq : L =ᶠ[𝓝 s] (fun w => (w-s)^m*g w) := by
    filter_upwards [eg] with w hw
    simpa [m,smul_eq_mul] using hw
  refine ⟨m,?_,?_⟩
  · intro ls
    by_contra! bad
    have em : m = 0 := by omega
    have h := prodEq.self_of_nhds
    simp [ls,em] at h
    exact gn h.symm
  have hg : ContinuousAt (logDeriv g) s := ga.deriv.continuousAt.div ga.continuousAt gn
  have ht0 : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have li : Tendsto (fun h : ℝ => (m:ℂ)+(h:ℂ)*logDeriv g (z h)) (𝓝[>] 0) (𝓝 (m:ℂ)) := by
    simpa using (tendsto_const_nhds (x:=(m:ℂ))).add (ht0.mul (hg.tendsto.comp zl))
  have inC : Tendsto (fun h : ℝ => (h:ℂ)*LSeries a (z h)) (𝓝[>] 0) (𝓝 (-(m:ℂ)/2)) := by
    apply (li.neg.div_const 2).congr'
    filter_upwards [self_mem_nhdsWithin,zl.eventually prodEq,zl.eventually prodEq.deriv,
      zl.eventually ga.eventually_analyticAt,zl.eventually (ga.continuousAt.eventually_ne gn)] with h hp val der dg gne
    change 0 < h at hp
    have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have diff : z h-s ≠ 0 := by simpa [z] using hc
    have ld : logDeriv L (z h)= (m:ℂ)/(h:ℂ)+logDeriv g (z h) := by
      calc
        _ = logDeriv (fun w => (w-s)^m*g w) (z h) := by simp only [logDeriv_apply,der,val]
        _ = logDeriv (fun w : ℂ => (w-s)^m) (z h)+logDeriv g (z h) :=
          logDeriv_mul _ (pow_ne_zero _ diff) gne (by fun_prop) dg.differentiableAt
        _ = _ := by rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w-s) (z h)) m]
                    simp [logDeriv_apply,z,div_eq_mul_inv]
    change -((m:ℂ)+(h:ℂ)*logDeriv g (z h))/2 = (h:ℂ)*LSeries a (z h)
    rw [eq _ (half h hp)]
    have conv : -deriv L (z h)/(2*L (z h))= -logDeriv L (z h)/2 := by rw [logDeriv_apply]; ring
    rw [conv,ld]
    field_simp
  simpa [Function.comp_def,z,Complex.mul_re,Complex.div_ofNat_re] using (Complex.continuous_re.continuousAt.tendsto.comp inC)

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.CubicStep.Boundary.H1 := by
  intro data positivity k hk
  obtain ⟨L,a,an,nz,ab,ap,ae⟩ := data k hk
  obtain ⟨F,b,fan,fnz,bb,bp,be⟩ := data (2*k) (by omega)
  refine ⟨L,a,fun s hs => ⟨an s hs,?_⟩,ab,ap,ae⟩
  rcases hs.lt_or_eq with inside | boundary
  · exact nz s inside
  · intro bad
    let t := s.im
    let u : ℂ := ⟨1,2*t⟩
    have es : s = (⟨1,t⟩:ℂ) := Complex.ext boundary.symm rfl
    obtain ⟨m,mpos,lm⟩ := horizontal_order boundary.symm (an s boundary.le) nz ae
    obtain ⟨j,_,lj⟩ := horizontal_order (s:=u) rfl (fan u le_rfl) fnz be
    let θ := fun p : ℕ => OMA.CubicChar.ang k p
    have bprime (p : ℕ) (pp : p.Prime) :
        b p = ((Λ p*(if p%3 = 1 then cos (2*θ p) else 0):ℝ):ℂ) := by
      rw [bp p pp, OMA.CubicChar.ang_two_mul]
    have eventual := positivity θ a b ab bb ap bprime t
    have lim := (lm.const_mul 4).add lj
    have cmp : -(7/4:ℝ) ≤ 4*(-(m:ℝ)/2)+(-(j:ℝ)/2) := by
      apply ge_of_tendsto lim
      filter_upwards [eventual] with h H
      rw [es]
      dsimp [u] at *
      linarith only [H]
    have hm : (1:ℝ) ≤ m := by exact_mod_cast mpos bad
    have hj := Nat.cast_nonneg j (α:=ℝ)
    linarith

end OMA.CubicStep.VP
end
set_option maxHeartbeats 2800000 in
theorem OMA.cubicHecke : OMA.CubicStep.VP.H1 :=
  fun k hk => OMA.CubicChar.hecke k hk

section
/- Integrated source: proofs/OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2 -/
-- Step OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Reused from the upstream file named above.

/-
The three-four-one estimate. For primes in the class 1 mod 3 the combination
`4 cos x cos u + cos 2x cos 2u` is at least `-3`; prime powers contribute a bounded amount;
and the von Mangoldt series over the class 1 mod 3 has a simple pole of residue 1/2 at 1
(Mathlib's `LFunctionResidueClassAux`), so the limiting lower bound is `-3/2 > -7/4`.
-/
namespace F2Oeis
open Filter Real ArithmeticFunction
open scoped Topology Classical

set_option maxHeartbeats 2800000 in
theorem trig (x u : ℝ) : -3 ≤ 4 * (cos x * cos u) + cos (2 * x) * cos (2 * u) := by
  rw [Real.cos_two_mul, Real.cos_two_mul]
  have h1 := Real.cos_sq_le_one x
  have h2 := Real.cos_sq_le_one u
  nlinarith [sq_nonneg (1 + cos x * cos u), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

set_option maxHeartbeats 2800000 in
theorem cpow_neg_re (n : ℕ) (hn : n ≠ 0) (x y : ℝ) :
    ((n : ℂ) ^ (-(⟨x, y⟩ : ℂ))).re = (n : ℝ) ^ (-x) * cos (y * Real.log n) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log, Complex.exp_re,
    Real.rpow_def_of_pos hpos]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im]
  rw [show Real.log n * -x - 0 * -y = Real.log n * -x by ring,
    show Real.log n * -y + 0 * -x = -(y * Real.log n) by ring, Real.cos_neg]

set_option maxHeartbeats 2800000 in
theorem cpow_neg_norm (n : ℕ) (hn : n ≠ 0) (x y : ℝ) :
    ‖(n : ℂ) ^ (-(⟨x, y⟩ : ℂ))‖ = (n : ℝ) ^ (-x) := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

set_option maxHeartbeats 2800000 in
theorem term_eq (f : ℕ → ℂ) (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term f s n = f n * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

set_option maxHeartbeats 2800000 in
theorem summ (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ Λ n) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) s n‖) h.norm
    (fun n => LSeries.norm_term_le s ?_)
  simpa [abs_of_nonneg vonMangoldt_nonneg] using hf n

set_option maxHeartbeats 2800000 in
theorem rho_le (n : ℕ) (hn : n ≠ 0) (h : ℝ) (hh : 0 < h) :
    (n : ℝ) ^ (-(1 + h)) ≤ 1 / n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc (n : ℝ) ^ (-(1 + h)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = 1 / n := by rw [Real.rpow_neg_one, one_div]

set_option maxHeartbeats 2800000 in
/-- The termwise bound. -/
theorem termwise (θ : ℕ → ℝ) (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ Λ n) (hb : ∀ n, ‖b n‖ ≤ Λ n)
    (hap : ∀ p : ℕ, p.Prime → a p = ((Λ p * (if p % 3 = 1 then cos (θ p) else 0) : ℝ) : ℂ))
    (hbp : ∀ p : ℕ, p.Prime → b p = ((Λ p * (if p % 3 = 1 then cos (2 * θ p) else 0) : ℝ) : ℂ))
    (t h : ℝ) (hh : 0 < h) (n : ℕ) :
    (-3) * (LSeries.term (fun n => ((vonMangoldt.residueClass (1 : ZMod 3) n : ℝ) : ℂ))
        (⟨1 + h, 0⟩ : ℂ) n).re + (-5) * ((if n.Prime then 0 else Λ n) / n) ≤
      4 * (LSeries.term a (⟨1 + h, t⟩ : ℂ) n).re + (LSeries.term b (⟨1 + h, 2 * t⟩ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hρ : 0 < (n : ℝ) ^ (-(1 + h)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  have hRn : 0 ≤ vonMangoldt.residueClass (1 : ZMod 3) n := vonMangoldt.residueClass_nonneg _ n
  have eR : (LSeries.term (fun n => ((vonMangoldt.residueClass (1 : ZMod 3) n : ℝ) : ℂ))
        (⟨1 + h, 0⟩ : ℂ) n).re = vonMangoldt.residueClass (1 : ZMod 3) n * (n : ℝ) ^ (-(1 + h)) := by
    rw [term_eq _ _ _ hn, Complex.re_ofReal_mul, cpow_neg_re n hn]
    simp
  rw [eR, term_eq a _ _ hn, term_eq b _ _ hn]
  by_cases hp : n.Prime
  · rw [hap n hp, hbp n hp, Complex.re_ofReal_mul, Complex.re_ofReal_mul, cpow_neg_re n hn,
      cpow_neg_re n hn, if_pos hp]
    have hmod : ((n : ZMod 3) = 1) ↔ n % 3 = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    by_cases h3 : n % 3 = 1
    · have hR : vonMangoldt.residueClass (1 : ZMod 3) n = Λ n := by
        simp [vonMangoldt.residueClass, Set.indicator, hmod.mpr h3]
      rw [hR, if_pos h3, if_pos h3]
      have key := mul_nonneg (mul_nonneg hΛ hρ.le)
        (sub_nonneg.mpr (trig (θ n) (t * Real.log n)))
      have e2 : 2 * t * Real.log n = 2 * (t * Real.log n) := by ring
      rw [e2, zero_div, mul_zero, add_zero]
      have e3 : 4 * (Λ n * cos (θ n) * ((n : ℝ) ^ (-(1 + h)) * cos (t * Real.log n))) +
          Λ n * cos (2 * θ n) * ((n : ℝ) ^ (-(1 + h)) * cos (2 * (t * Real.log n))) -
          (-3 * (Λ n * (n : ℝ) ^ (-(1 + h)))) = Λ n * (n : ℝ) ^ (-(1 + h)) *
          (4 * (cos (θ n) * cos (t * Real.log n)) + cos (2 * θ n) * cos (2 * (t * Real.log n)) - -3) := by
        ring
      linarith
    · have hR : vonMangoldt.residueClass (1 : ZMod 3) n = 0 := by
        simp [vonMangoldt.residueClass, Set.indicator, mt hmod.mp h3]
      rw [hR, if_neg h3, if_neg h3]
      simp
  · rw [if_neg hp]
    have b1 : |(a n * (n : ℂ) ^ (-(⟨1 + h, t⟩ : ℂ))).re| ≤ Λ n / n := by
      calc |(a n * (n : ℂ) ^ (-(⟨1 + h, t⟩ : ℂ))).re|
          ≤ ‖a n * (n : ℂ) ^ (-(⟨1 + h, t⟩ : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖a n‖ * (n : ℝ) ^ (-(1 + h)) := by rw [norm_mul, cpow_neg_norm n hn]
        _ ≤ Λ n * (1 / n) := mul_le_mul (ha n) (rho_le n hn h hh) hρ.le hΛ
        _ = Λ n / n := by ring
    have b2 : |(b n * (n : ℂ) ^ (-(⟨1 + h, 2 * t⟩ : ℂ))).re| ≤ Λ n / n := by
      calc |(b n * (n : ℂ) ^ (-(⟨1 + h, 2 * t⟩ : ℂ))).re|
          ≤ ‖b n * (n : ℂ) ^ (-(⟨1 + h, 2 * t⟩ : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖b n‖ * (n : ℝ) ^ (-(1 + h)) := by rw [norm_mul, cpow_neg_norm n hn]
        _ ≤ Λ n * (1 / n) := mul_le_mul (hb n) (rho_le n hn h hh) hρ.le hΛ
        _ = Λ n / n := by ring
    have c1 := (abs_le.mp b1).1
    have c2 := (abs_le.mp b2).1
    have c3 := mul_nonneg hRn hρ.le
    linarith

set_option maxHeartbeats 2800000 in
theorem three_four_one : ∀ (θ : ℕ → ℝ) (a b : ℕ → ℂ), (∀ n, ‖a n‖ ≤ Λ n) → (∀ n, ‖b n‖ ≤ Λ n) →
  (∀ p : ℕ, p.Prime → a p = ((Λ p*(if p%3 = 1 then cos (θ p) else 0):ℝ):ℂ)) →
  (∀ p : ℕ, p.Prime → b p = ((Λ p*(if p%3 = 1 then cos (2*θ p) else 0):ℝ):ℂ)) →
  ∀ t : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, -(7/4:ℝ) ≤ h *
    (4*(LSeries a ((⟨1,t⟩:ℂ)+h)).re + (LSeries b ((⟨1,2*t⟩:ℂ)+h)).re) := by
  intro θ a b ha hb hap hbp t
  have hGsum : Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / (n : ℝ)) := by
    have h := vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    refine h.congr (fun n => ?_)
    have : vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
      simp [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]
    rw [this]
  have hRle : ∀ n, ‖((vonMangoldt.residueClass (1 : ZMod 3) n : ℝ) : ℂ)‖ ≤ Λ n := by
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg _ n)]
    exact vonMangoldt.residueClass_le _ n
  have key : ∀ h : ℝ, 0 < h →
      -(3/2) - 3 * (h * (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re)
        - 5 * (h * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ)) ≤
      h * (4*(LSeries a ((⟨1,t⟩:ℂ)+h)).re + (LSeries b ((⟨1,2*t⟩:ℂ)+h)).re) := by
    intro h hh
    have e1 : (⟨1, t⟩ : ℂ) + (h : ℂ) = ⟨1 + h, t⟩ := by apply Complex.ext <;> simp
    have e2 : (⟨1, 2 * t⟩ : ℂ) + (h : ℂ) = ⟨1 + h, 2 * t⟩ := by apply Complex.ext <;> simp
    have e0 : ((1 + h : ℝ) : ℂ) = ⟨1 + h, 0⟩ := rfl
    rw [e1, e2]
    have hre : ∀ y : ℝ, 1 < (⟨1 + h, y⟩ : ℂ).re := fun y => by simp [hh]
    have A1 := Complex.hasSum_re (summ a ha (hre t)).hasSum
    have B1 := Complex.hasSum_re (summ b hb (hre (2 * t))).hasSum
    have R0 := Complex.hasSum_re (summ _ hRle (hre 0)).hasSum
    have le := hasSum_le (termwise θ a b ha hb hap hbp t h hh)
      ((R0.mul_left (-3)).add (hGsum.hasSum.mul_left (-5))) ((A1.mul_left 4).add B1)
    have eqAux := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 3) (a := 1) isUnit_one
      (show ((1 + h : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} by simp [hh])
    have tot : (Nat.totient 3 : ℂ) = 2 := by
      rw [Nat.totient_prime Nat.prime_three]; norm_num
    have hval : (∑' n, LSeries.term (fun n => ((vonMangoldt.residueClass (1 : ZMod 3) n : ℝ) : ℂ))
        (⟨1 + h, 0⟩ : ℂ) n).re =
        (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re + 1 / (2 * h) := by
      rw [eqAux]
      simp only [tot]
      have e3 : ((2 : ℂ)⁻¹ / (((1 + h : ℝ) : ℂ) - 1)) = ((1 / (2 * h) : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring
      rw [e3, Complex.sub_re, Complex.ofReal_re]
      change (LSeries _ _).re = _
      rw [e0]
      ring
    rw [hval] at le
    have hmul := mul_le_mul_of_nonneg_left le hh.le
    have hne : h ≠ 0 := hh.ne'
    have expand : h * (-3 * ((vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re
        + 1 / (2 * h)) + -5 * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ)) =
        -(3/2) - 3 * (h * (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re)
        - 5 * (h * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ)) := by
      field_simp
      ring
    rw [expand] at hmul
    exact hmul
  have lim : Tendsto (fun h : ℝ =>
      -(3/2) - 3 * (h * (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re)
        - 5 * (h * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ))) (𝓝[>] 0) (𝓝 (-(3/2))) := by
    have hcont := vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 3)
    have h1mem : (1 : ℂ) ∈ {s : ℂ | 1 ≤ s.re} := by simp
    have hto : Tendsto (fun h : ℝ => ((1 + h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have : Tendsto (fun h : ℝ => ((1 + h : ℝ) : ℂ)) (𝓝 0) (𝓝 (((1 + 0 : ℝ)) : ℂ)) :=
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        show 1 ≤ ((1 + h : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        linarith [Set.mem_Ioi.mp hh]
    have haux : Tendsto (fun h : ℝ =>
        (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) ((1 + h : ℝ) : ℂ)).re) (𝓝[>] 0)
        (𝓝 (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 3) 1).re) :=
      (Complex.continuous_re.tendsto _).comp ((hcont 1 h1mem).tendsto.comp hto)
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have := ((tendsto_const_nhds (x := -(3/2 : ℝ))).sub ((hid.mul haux).const_mul 3)).sub
      ((hid.mul_const (∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ))).const_mul 5)
    simpa using this
  filter_upwards [lim.eventually_const_lt (by norm_num : -(7/4:ℝ) < -(3/2)), self_mem_nhdsWithin]
    with h h1 h2
  exact h1.le.trans (key h h2)

end F2Oeis

set_option maxHeartbeats 2800000 in
theorem OMA.angularPositivity : OMA.CubicStep.VP.H2 :=
  F2Oeis.three_four_one
end
section
/- Integrated source: proofs/OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H2 -/
-- Step OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1
-- Reused from the upstream file named above.
-- Target of the prime-power estimate.

/-
A Dirichlet series whose coefficients vanish at the primes and are bounded by the von Mangoldt
function converges absolutely and uniformly on `1 ≤ re s`: its terms are bounded there by
`Λ n / n` restricted to non-primes, which is summable
(`ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div` with modulus `1`).
Continuity follows from the Weierstrass M-test.
-/

namespace OeisA218585StepCont

open ArithmeticFunction

set_option maxHeartbeats 2800000 in
lemma summable_nonprime : Summable fun n : ℕ => (if n.Prime then 0 else Λ n) / (n : ℝ) := by
  have h := vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  refine h.congr ?_
  intro n
  have hres : vonMangoldt.residueClass (0 : ZMod 1) n = Λ n :=
    Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod 1) = 0} from Subsingleton.elim _ _) _
  rw [hres]

set_option maxHeartbeats 2800000 in
theorem continuousOn_LSeries (b : ℕ → ℂ) (hb : ∀ p : ℕ, p.Prime → b p = 0)
    (hΛ : ∀ n, ‖b n‖ ≤ Λ n) : ContinuousOn (LSeries b) {s : ℂ | 1 ≤ s.re} := by
  have hb0 : b 0 = 0 := by
    have h := hΛ 0
    simpa using h
  show ContinuousOn (fun s : ℂ => ∑' n, LSeries.term b s n) {s : ℂ | 1 ≤ s.re}
  refine continuousOn_tsum (u := fun n : ℕ => (if n.Prime then 0 else Λ n) / (n : ℝ)) ?_
    summable_nonprime ?_
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero]
      exact continuousOn_const
    · have e : (fun s : ℂ => LSeries.term b s n) = fun s : ℂ => b n * (n : ℂ) ^ (-s) := by
        funext s
        exact LSeries.term_def₀ hb0 s n
      rw [e]
      exact (continuous_const.mul
        (continuous_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))).continuousOn
  · intro n s hs
    have hs' : 1 ≤ s.re := hs
    rw [LSeries.norm_term_eq]
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [if_neg h0]
      by_cases hp : n.Prime
      · rw [if_pos hp, hb n hp]
        simp
      · rw [if_neg hp]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
          have := Real.rpow_le_rpow_of_exponent_le hn1 hs'
          rwa [Real.rpow_one] at this
        exact div_le_div₀ vonMangoldt_nonneg (hΛ n) (by linarith) hpow

end OeisA218585StepCont

set_option maxHeartbeats 2800000 in
theorem OMA.angularPrimePowers : OMA.CubicStep.Boundary.H2 :=
  fun b hb hL => OeisA218585StepCont.continuousOn_LSeries b hb hL
end
section
/- Integrated source: proofs/OeisA218585.conjecture_3.R1.H2 -/
/-
# Dyadic counts of primes congruent to one modulo three

The arithmetic progression estimate below is from the merged proof of Erdős 727 on upstream main,
merged in PR 1835. The Tauberian proof is ported from the PrimeNumberTheoremAnd project (Apache-2.0).
The dyadic unweighting argument is adapted from the upstream proof cited above (commit 98fbdd8). The two reductions require the same prime count.
-/

/-
The proof of θ(x) ~ x (and of the weak prime number theorem it rests on, via the Wiener-Ikehara
tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT', WeakPNT'',
    isLittleO_sqrt_mul_log and chebyshev_asymptotic)
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
The progression argument also adapts the arithmetic-progression consequence from the same project.
-/

-- Ported from PrimeNumberTheoremAnd: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

set_option maxHeartbeats 2800000 in
theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

set_option maxHeartbeats 2800000 in
theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


set_option maxHeartbeats 2800000 in
theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

set_option maxHeartbeats 2800000 in
theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

set_option maxHeartbeats 2800000 in
/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

set_option maxHeartbeats 2800000 in
theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

set_option maxHeartbeats 2800000 in
noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

set_option maxHeartbeats 2800000 in
lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 2800000 in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

set_option maxHeartbeats 2800000 in
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

set_option maxHeartbeats 2800000 in
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

set_option maxHeartbeats 2800000 in
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

set_option maxHeartbeats 2800000 in
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

set_option maxHeartbeats 2800000 in
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

set_option maxHeartbeats 2800000 in
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

set_option maxHeartbeats 2800000 in
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

set_option maxHeartbeats 2800000 in
lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

set_option maxHeartbeats 2800000 in
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

set_option maxHeartbeats 2800000 in
lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

set_option maxHeartbeats 2800000 in
lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

set_option maxHeartbeats 2800000 in
lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

set_option maxHeartbeats 2800000 in
lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

set_option maxHeartbeats 2800000 in
lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

set_option maxHeartbeats 2800000 in
lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

set_option maxHeartbeats 2800000 in
lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

set_option maxHeartbeats 2800000 in
lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

set_option maxHeartbeats 2800000 in
@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

set_option maxHeartbeats 2800000 in
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

set_option maxHeartbeats 2800000 in
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

set_option maxHeartbeats 2800000 in
lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

set_option maxHeartbeats 2800000 in
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

set_option maxHeartbeats 2800000 in
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

set_option maxHeartbeats 2800000 in
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

set_option maxHeartbeats 2800000 in
lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

set_option maxHeartbeats 2800000 in
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

set_option maxHeartbeats 2800000 in
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

set_option maxHeartbeats 2800000 in
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

set_option maxHeartbeats 2800000 in
def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

set_option maxHeartbeats 2800000 in
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

set_option maxHeartbeats 2800000 in
lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

set_option maxHeartbeats 2800000 in
lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

set_option maxHeartbeats 2800000 in
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

set_option maxHeartbeats 2800000 in
@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

set_option maxHeartbeats 2800000 in
@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

set_option maxHeartbeats 2800000 in
noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

set_option maxHeartbeats 2800000 in
@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

set_option maxHeartbeats 2800000 in
@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

set_option maxHeartbeats 2800000 in
@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

set_option maxHeartbeats 2800000 in
@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

set_option maxHeartbeats 2800000 in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

set_option maxHeartbeats 2800000 in
theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

set_option maxHeartbeats 2800000 in
@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

set_option maxHeartbeats 2800000 in
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



set_option maxHeartbeats 2800000 in
lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



set_option maxHeartbeats 2800000 in
noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

set_option maxHeartbeats 2800000 in
lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

set_option maxHeartbeats 2800000 in
theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

set_option maxHeartbeats 2800000 in
lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


set_option maxHeartbeats 2800000 in
lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

set_option maxHeartbeats 2800000 in
lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

set_option maxHeartbeats 2800000 in
lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

set_option maxHeartbeats 2800000 in
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



set_option maxHeartbeats 2800000 in
lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

set_option maxHeartbeats 2800000 in
lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

set_option maxHeartbeats 2800000 in
lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

set_option maxHeartbeats 2800000 in
lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

set_option maxHeartbeats 2800000 in
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



set_option maxHeartbeats 2800000 in
lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

set_option maxHeartbeats 2800000 in
lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

set_option maxHeartbeats 2800000 in
lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

set_option maxHeartbeats 2800000 in
lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

set_option maxHeartbeats 2800000 in
lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





set_option maxHeartbeats 2800000 in
lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
set_option maxHeartbeats 2800000 in
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

set_option maxHeartbeats 2800000 in
def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

set_option maxHeartbeats 2800000 in
def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
set_option maxHeartbeats 2800000 in
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

set_option maxHeartbeats 2800000 in
def shift (u : α → E) (n : α) : E := u (n + 1)

set_option maxHeartbeats 2800000 in
@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

set_option maxHeartbeats 2800000 in
lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

set_option maxHeartbeats 2800000 in
@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

set_option maxHeartbeats 2800000 in
lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

set_option maxHeartbeats 2800000 in
lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
set_option maxHeartbeats 2800000 in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
set_option maxHeartbeats 2800000 in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
set_option maxHeartbeats 2800000 in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

set_option maxHeartbeats 2800000 in
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

set_option maxHeartbeats 2800000 in
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

set_option maxHeartbeats 2800000 in
lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

set_option maxHeartbeats 2800000 in
lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

set_option maxHeartbeats 2800000 in
lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

set_option maxHeartbeats 2800000 in
lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

set_option maxHeartbeats 2800000 in
lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

set_option maxHeartbeats 2800000 in
lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

set_option maxHeartbeats 2800000 in
lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

set_option maxHeartbeats 2800000 in
lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

set_option maxHeartbeats 2800000 in
lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

set_option maxHeartbeats 2800000 in
lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

set_option maxHeartbeats 2800000 in
lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

set_option maxHeartbeats 2800000 in
lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

set_option maxHeartbeats 2800000 in
lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

set_option maxHeartbeats 2800000 in
lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

set_option maxHeartbeats 2800000 in
lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

set_option maxHeartbeats 2800000 in
lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

set_option maxHeartbeats 2800000 in
lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

set_option maxHeartbeats 2800000 in
lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

set_option maxHeartbeats 2800000 in
lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

set_option maxHeartbeats 2800000 in
lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

set_option maxHeartbeats 2800000 in
lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

set_option maxHeartbeats 2800000 in
lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

set_option maxHeartbeats 2800000 in
theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

set_option maxHeartbeats 2800000 in
lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

set_option maxHeartbeats 2800000 in
lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

set_option maxHeartbeats 2800000 in
lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

set_option maxHeartbeats 2800000 in
lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

set_option maxHeartbeats 2800000 in
lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

set_option maxHeartbeats 2800000 in
lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

set_option maxHeartbeats 2800000 in
lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

set_option maxHeartbeats 2800000 in
/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

set_option maxHeartbeats 2800000 in
lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

set_option maxHeartbeats 2800000 in
lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

set_option maxHeartbeats 2800000 in
def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

set_option maxHeartbeats 2800000 in
def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

set_option maxHeartbeats 2800000 in
lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

set_option maxHeartbeats 2800000 in
lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

set_option maxHeartbeats 2800000 in
theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

set_option maxHeartbeats 2800000 in
theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

set_option maxHeartbeats 2800000 in
theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

set_option maxHeartbeats 2800000 in
theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

set_option maxHeartbeats 2800000 in
lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




set_option maxHeartbeats 2800000 in
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

set_option maxHeartbeats 2800000 in
lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





set_option maxHeartbeats 2800000 in
lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



set_option maxHeartbeats 2800000 in
noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

set_option maxHeartbeats 2800000 in
noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

set_option maxHeartbeats 2800000 in
lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

set_option maxHeartbeats 2800000 in
noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

set_option maxHeartbeats 2800000 in
noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

set_option maxHeartbeats 2800000 in
lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

set_option maxHeartbeats 2800000 in
lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

set_option maxHeartbeats 2800000 in
lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

set_option maxHeartbeats 2800000 in
lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

set_option maxHeartbeats 2800000 in
lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

set_option maxHeartbeats 2800000 in
noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

set_option maxHeartbeats 2800000 in
lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

set_option maxHeartbeats 2800000 in
lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

set_option maxHeartbeats 2800000 in
lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

set_option maxHeartbeats 2800000 in
lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

set_option maxHeartbeats 2800000 in
lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

set_option maxHeartbeats 2800000 in
lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

set_option maxHeartbeats 2800000 in
lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

set_option maxHeartbeats 2800000 in
theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

set_option maxHeartbeats 2800000 in
lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

set_option maxHeartbeats 2800000 in
lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

set_option maxHeartbeats 2800000 in
lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

set_option maxHeartbeats 2800000 in
lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

set_option maxHeartbeats 2800000 in
lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

set_option maxHeartbeats 2800000 in
lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

set_option maxHeartbeats 2800000 in
lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
set_option maxHeartbeats 2800000 in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

set_option maxHeartbeats 2800000 in
lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

set_option maxHeartbeats 2800000 in
lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

set_option maxHeartbeats 2800000 in
lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

set_option maxHeartbeats 2800000 in
lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

set_option maxHeartbeats 2800000 in
lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


set_option maxHeartbeats 2800000 in
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

set_option maxHeartbeats 2800000 in
lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

set_option maxHeartbeats 2800000 in
lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




set_option maxHeartbeats 2800000 in
noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

set_option maxHeartbeats 2800000 in
@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

set_option maxHeartbeats 2800000 in
lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

set_option maxHeartbeats 2800000 in
lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

set_option maxHeartbeats 2800000 in
lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

set_option maxHeartbeats 2800000 in
theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

set_option maxHeartbeats 2800000 in
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

set_option maxHeartbeats 2800000 in
theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



set_option maxHeartbeats 2800000 in
lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



set_option maxHeartbeats 2800000 in
lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

set_option maxHeartbeats 2800000 in
lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

set_option maxHeartbeats 2800000 in
lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

set_option maxHeartbeats 2800000 in
lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

set_option maxHeartbeats 2800000 in
lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

set_option maxHeartbeats 2800000 in
lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

set_option maxHeartbeats 2800000 in
lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

set_option maxHeartbeats 2800000 in
lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

set_option maxHeartbeats 2800000 in
lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

set_option maxHeartbeats 2800000 in
lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

set_option maxHeartbeats 2800000 in
lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

set_option maxHeartbeats 2800000 in
lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

set_option maxHeartbeats 2800000 in
theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



set_option maxHeartbeats 2800000 in
lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



set_option maxHeartbeats 2800000 in
lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

set_option maxHeartbeats 2800000 in
lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

set_option maxHeartbeats 2800000 in
lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

set_option maxHeartbeats 2800000 in
lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

set_option maxHeartbeats 2800000 in
lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

set_option maxHeartbeats 2800000 in
lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



set_option maxHeartbeats 2800000 in
/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

set_option maxHeartbeats 2800000 in
noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

set_option maxHeartbeats 2800000 in
lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

set_option maxHeartbeats 2800000 in
lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

set_option maxHeartbeats 2800000 in
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

set_option maxHeartbeats 2800000 in
theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith



-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

set_option maxHeartbeats 2800000 in
theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

set_option maxHeartbeats 2800000 in
/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

set_option maxHeartbeats 2800000 in
theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

set_option maxHeartbeats 2800000 in
/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

set_option maxHeartbeats 2800000 in
/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

set_option maxHeartbeats 2800000 in
theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq
end PNTX_Conseq

namespace Fact727AP
open Filter Real
open ArithmeticFunction hiding log
open scoped Topology
set_option maxHeartbeats 2800000 in
private theorem WeakPNT_AP {q a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun N ↦ cumsum (fun n ↦ if n % q = a then vonMangoldt n else 0) N / N)
      atTop (𝓝 (1 / q.totient)) := by
  have : NeZero q := ⟨by omega⟩
  let F := vonMangoldt.residueClass (a : ZMod q)
  have hpos : 0 ≤ F := fun n => vonMangoldt.residueClass_nonneg _ _
  have hle (n : ℕ) : F n ≤ vonMangoldt n := vonMangoldt.residueClass_le _ _
  have habs (n : ℕ) : ‖(F n : ℂ)‖ ≤ ‖(vonMangoldt n : ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos _),
      abs_of_nonneg vonMangoldt_nonneg] using hle n
  have hcheb : cheby (fun n => (F n : ℂ)) := by
    obtain ⟨C,hC⟩ := vonMangoldt_cheby
    exact ⟨C,fun N => (Finset.sum_le_sum fun n _ => habs n).trans (hC N)⟩
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable (nterm (fun n => (F n:ℂ)) σ) := by
    have hbase : Summable (nterm (fun n => (vonMangoldt n:ℂ)) σ) := by
      simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ hσ).norm
    apply Summable.of_nonneg_of_le _ _ hbase
    · intro n; simp only [nterm]; split <;> positivity
    · intro n; simp only [nterm]; split <;> first | exact le_rfl | exact div_le_div_of_nonneg_right (habs n) (by positivity)
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hres : Set.EqOn (vonMangoldt.LFunctionResidueClassAux (a : ZMod q))
      (fun s : ℂ => LSeries (fun n => (F n:ℂ)) s - ((1 / (q.totient:ℝ):ℝ):ℂ) / (s-1))
      {s | 1 < s.re} := by
    simpa [F,one_div] using vonMangoldt.eqOn_LFunctionResidueClassAux hu
  have ht := WienerIkeharaTheorem' hpos hsum hcheb
    (vonMangoldt.continuousOn_LFunctionResidueClassAux (a : ZMod q)) hres
  have he (n : ℕ) : F n = (if n % q = a then vonMangoldt n else 0) := by
    simp [F,vonMangoldt.residueClass,Set.indicator_apply,ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha']
  simpa only [cumsum,he] using ht

open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

set_option maxHeartbeats 2800000 in
lemma tendsto_floor_add_one_div_self : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1 : ℝ) / x) atTop (nhds 1) := by
  have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h' : IsEquivalent atTop (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) + 1) _root_.id :=
    h.add_isLittleO (isLittleO_const_id_atTop 1)
  rwa [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx a; simp only [_root_.id] at a; linarith)] at h'

set_option maxHeartbeats 2800000 in
/-- `x =Θ x / c` for nonzero constant `c`. -/
lemma isTheta_self_div_const {c : ℝ} (hc : c ≠ 0) : (fun x : ℝ ↦ x) =Θ[atTop] fun x ↦ x / c := by
  have : (fun x : ℝ ↦ x / c) = fun x ↦ c⁻¹ * x := by ext x; ring
  exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm

set_option maxHeartbeats 2800000 in
/-- Filtered sum over `Iic n` equals filtered sum over `Icc 1 n` for primes. -/
lemma filter_prime_Iic_eq_Icc (n : ℕ) : filter Prime (Iic n) = filter Prime (Icc 1 n) := by
  ext p; simp only [mem_filter, mem_Iic, mem_Icc, and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le, h⟩, fun ⟨_, h⟩ ↦ h⟩

set_option maxHeartbeats 2800000 in
/-- `Icc 0 n = insert 0 (Icc 1 n)` -/
lemma Icc_zero_eq_insert (n : ℕ) : Icc 0 n = insert 0 (Icc 1 n) := by
  ext m; simp [mem_Icc]; omega


set_option maxHeartbeats 2800000 in
theorem chebyshev_asymptotic_pnt
    {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    (fun x ↦ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0) ~[atTop]
      fun x ↦ x / q.totient := by
  let ψ_aq : ℝ → ℝ := fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else 0
  have htot_pos : (0 : ℝ) < q.totient := cast_pos.mpr (totient_pos.mpr hq)
  have hψ_equiv : ψ_aq ~[atTop] fun x ↦ x / q.totient := by
    have hW := WeakPNT_AP hq ha ha'
    simp only [cumsum, ← Iio_eq_range] at hW
    have hψ_eq x : ψ_aq x = ∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0 := by
      simp only [ψ_aq, show Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊ + 1)).filter (1 ≤ ·) by
        ext n; simp [mem_Icc, mem_filter]; tauto, sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      by_cases hn : 1 ≤ n <;> simp only [hn, ↓reduceIte]
      push Not at hn; interval_cases n; simp
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx; exact div_ne_zero (by linarith) htot_pos.ne'
    have hlim1 : Tendsto (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
        (⌊x⌋₊ + 1 : ℝ)) atTop (nhds (1 / q.totient)) := by
      have heq : (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
          (⌊x⌋₊ + 1 : ℝ)) = (fun N ↦ (∑ n ∈ Iio N, if n % q = a then Λ n else 0) / N) ∘
          (fun x : ℝ ↦ ⌊x⌋₊ + 1) := by ext x; simp [Function.comp_apply]
      exact heq ▸ hW.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    have hgoal_eq : (ψ_aq / fun x ↦ x / (q.totient : ℝ)) =
        fun x ↦ ψ_aq x / x * q.totient := by ext x; simp only [Pi.div_apply, div_div_eq_mul_div]; ring
    rw [hgoal_eq, show (1 : ℝ) = 1 / q.totient * 1 * q.totient by field_simp]
    refine Tendsto.mul ?_ tendsto_const_nhds
    have heq' : (fun x ↦ ψ_aq x / x) =ᶠ[atTop]
        fun x ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) / (⌊x⌋₊ + 1 : ℝ) * ((⌊x⌋₊ + 1 : ℝ) / x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [hψ_eq]; field_simp
    exact Tendsto.congr' heq'.symm (hlim1.mul tendsto_floor_add_one_div_self)
  refine hψ_equiv.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
    simp only [Pi.sub_apply, norm_eq_abs, one_mul]
    have hdiff_nonneg : 0 ≤ ψ_aq x - ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0 := by
      simp only [ψ_aq, sub_nonneg]
      calc (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ))
          ≤ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) :=
            sum_le_sum fun p hp ↦ by split_ifs <;> simp [vonMangoldt_apply_prime (mem_filter.mp hp).2]
        _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else (0 : ℝ) :=
            sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ by simp only [mem_filter, mem_Iic, mem_Icc] at hp ⊢; exact ⟨hp.2.one_lt.le, hp.1⟩)
              (fun n _ _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; rfl])
    have hdiff_le : ψ_aq x - (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) ≤ ψ x - θ x := by
      simp only [ψ_aq, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      conv_rhs => rw [Icc_zero_eq_insert, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 ⌊x⌋₊),
        show Λ 0 = 0 by simp only [ArithmeticFunction.map_zero], zero_add,
        show filter Nat.Prime (insert 0 (Icc 1 ⌊x⌋₊)) = filter Nat.Prime (Icc 1 ⌊x⌋₊) by
          simp [filter_insert, Nat.not_prime_zero]]
      rw [filter_prime_Iic_eq_Icc, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) =
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) from
          sum_congr rfl fun p hp ↦ by simp only [mem_filter] at hp; split_ifs <;> simp [vonMangoldt_apply_prime hp.2],
        ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Λ p) = ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), log p from
          sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2]
      have h1 : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), if n % q = a then Λ n else (0 : ℝ)) ≤
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), Λ n :=
        sum_le_sum fun n _ ↦ by split_ifs <;> [exact le_refl _; exact vonMangoldt_nonneg]
      linarith
    rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by bound)]
    exact hdiff_le.trans ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))
  · simpa only [mul_assoc] using
      (isLittleO_sqrt_mul_log.const_mul_left 2).trans_isTheta (isTheta_self_div_const htot_pos.ne')

end Fact727AP
namespace OMA.SplitPrimes
open Finset Filter Real Asymptotics
open scoped Topology

private noncomputable def primesTo (x : ℝ) := (Iic ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ p % 3 = 1

private noncomputable def theta (x : ℝ) := ∑ p ∈ primesTo x, log (p : ℝ)

set_option maxHeartbeats 2800000 in
private lemma mem_primesTo {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primesTo x ↔ (p : ℝ) ≤ x ∧ p.Prime ∧ p % 3 = 1 := by
  simp only [primesTo, mem_filter, mem_Iic, Nat.le_floor_iff hx]
end OMA.SplitPrimes
end

section
/- Integrated source: proofs/OeisA218585.conjecture_3.R1.H1.R1.H2 (shared AP prime-number theorem above) -/
namespace OMA.SplitPrimes
open Finset Filter Real Asymptotics
open scoped Topology
set_option maxHeartbeats 2800000 in
private theorem split_prime_log_mean (h : theta ~[atTop] (fun x : ℝ => x/2)) :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ (range N).filter (fun p => p.Prime ∧ p % 3 = 1), log p) / N) atTop (𝓝 (1/2:ℝ)) := by
  have nz : ∀ᶠ x : ℝ in atTop, x/2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    positivity
  have realMean := (isEquivalent_iff_tendsto_one nz).mp h
  have shift : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun n : ℕ => ((n:ℝ)-1)/n) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h₁ := h₀.const_sub 1
    rw [sub_zero] at h₁
    apply h₁.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have combined := ((realMean.comp shift).mul ratio).div_const 2
  rw [one_mul] at combined
  apply combined.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have seteq : primesTo ((n:ℝ)-1) = (range n).filter fun p => p.Prime ∧ p % 3 = 1 := by
    ext p
    rw [mem_primesTo (by linarith)]
    simp only [mem_filter,mem_range]
    constructor <;> rintro ⟨hl,hp,hm⟩ <;> refine ⟨?_,hp,hm⟩
    · exact_mod_cast (by linarith : (p:ℝ)+1 ≤ n)
    · have hh : (p:ℝ)+1 ≤ n := by exact_mod_cast hl
      linarith
  change theta ((n:ℝ)-1) / (((n:ℝ)-1)/2) * (((n:ℝ)-1)/n) / 2 = _
  rw [theta,seteq]
  field_simp [show (n:ℝ)-1 ≠ 0 by linarith]

end OMA.SplitPrimes

set_option maxHeartbeats 2800000 in
theorem OMA.splitMass :
    let primes (N : ℕ) := (Finset.range N).filter fun p => p.Prime ∧ p % 3 = 1
    Filter.Tendsto (fun N => (∑ p ∈ primes N, Real.log p) / N) Filter.atTop (nhds (1/2 : ℝ)) := by
  apply OMA.SplitPrimes.split_prime_log_mean
  have ht := Fact727AP.chebyshev_asymptotic_pnt (q := 3) (a := 1)
    (by decide) (by decide) (by decide)
  have he (x : ℝ) : OMA.SplitPrimes.theta x =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, if p % 3 = 1 then Real.log (p:ℝ) else 0 := by
    classical
    simp only [OMA.SplitPrimes.theta, OMA.SplitPrimes.primesTo, ← Finset.sum_filter, Finset.filter_filter]
  rw [funext he]
  simpa only [show Nat.totient 3 = 2 by decide,Nat.cast_ofNat] using ht
end
section
/- Integrated source: proofs/OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H2 (shared Wiener–Ikehara proof above) -/
open ArithmeticFunction Filter Finset
open scoped Topology

/- The Wiener–Ikehara theorem above is the port used in PR 4399.
Here domination by twice the von Mangoldt function supplies both of its growth bounds. -/
set_option maxHeartbeats 2800000 in
theorem OMA.angularTauberian : OMA.CubicStep.Top.H2 := by
  intro f hf ⟨G,hG,heq⟩
  have hn (n : ℕ) : ‖(f n : ℂ)‖ ≤ 2*‖(Λ n : ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (hf n).1,
      abs_of_nonneg vonMangoldt_nonneg] using (hf n).2
  have hc : cheby (fun n => (f n:ℂ)) := by
    obtain ⟨C,c⟩ := vonMangoldt_cheby
    refine ⟨2*C,fun N => ?_⟩
    calc
      _ ≤ ∑ n ∈ range N, 2*‖(Λ n:ℂ)‖ := sum_le_sum fun n _ => hn n
      _ = 2*cumsum (fun n => ‖(Λ n:ℂ)‖) N := (mul_sum ..).symm
      _ ≤ _ := by have h := c N; linarith
  have hs (s : ℝ) (hs : 1<s) : Summable (nterm (fun n => (f n:ℂ)) s) := by
    have base : Summable (nterm (fun n => (Λ n:ℂ)) s) := by
      simpa only [←nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt s hs).norm
    apply Summable.of_nonneg_of_le _ _ (base.mul_left 2)
    · intro n; simp only [nterm]; split <;> positivity
    · intro n
      simp only [nterm]
      split
      · simp
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (hn n) (by positivity)
  have bound := WienerIkeharaTheorem' (f := f) (A := 1) (fun n => (hf n).1) hs hc hG
  apply bound
  simpa only [Complex.ofReal_one] using heq
end
section
/- Integrated source: reductions/OeisA218585.conjecture_4.R1.H2.R1.H1.R1 (exact weighted part) -/
namespace OMA.CubicStep.Top
open Finset OeisA218585 Filter Real ArithmeticFunction
open scoped Topology

set_option maxHeartbeats 2800000 in
theorem log_modes : H1 → H2 →
    let primes (N : ℕ) := (range N).filter fun p => p.Prime ∧ p % 3 = 1
    ∀ k : ℕ, k % 3 ≠ 0 → Tendsto (fun N =>
      (∑ p ∈ primes N, Real.log p * Real.cos (OMA.CubicChar.ang k p)) / N) atTop (𝓝 0) := by
  classical
  intro boundary tauberian _ k hk
  let u (n : ℕ) := cos (OMA.CubicChar.ang k n)
  let P (N : ℕ) := (range N).filter fun p => p.Prime ∧ p%3=1
  let w (n : ℕ) := if n.Prime ∧ n%3=1 then u n else 0
  let f (e : ℝ) (n : ℕ) := Λ n*(1+e*w n)
  have hw (n) : |w n| ≤ 1 := by dsimp [w]; split <;> simp [u,abs_cos_le_one]
  have mean (e : ℝ) (he : |e|=1) :
      Tendsto (fun N : ℕ => (∑ n ∈ range N, f e n)/N) atTop (𝓝 1) := by
    apply tauberian (f e) _ (boundary k hk e he)
    intro n
    have h : |e*w n| ≤ 1 := by simpa [abs_mul,he] using hw n
    obtain ⟨lo,hi⟩ := abs_le.mp h
    dsimp [f]
    exact ⟨mul_nonneg vonMangoldt_nonneg (by linarith),
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left (by linarith : 1+e*w n≤2) (vonMangoldt_nonneg (n:=n))⟩
  let W (N : ℕ) := ∑ p ∈ P N, Real.log p*u p
  have canc : Tendsto (fun N : ℕ => W N/N) atTop (𝓝 0) := by
    have h := ((mean 1 (by norm_num)).sub (mean (-1) (by norm_num))).div_const 2
    rw [sub_self,zero_div] at h
    apply h.congr
    intro N
    rw [←sub_div,←sum_sub_distrib]
    have sumid : (∑ n ∈ range N, (f 1 n-f (-1) n)) = 2*W N := by
      dsimp only [W,P]
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases b : n.Prime ∧ n%3=1
      · simp [f,w,b,vonMangoldt_apply_prime b.1]; ring
      · simp [f,w,b]
    rw [sumid]; ring
  exact canc
end OMA.CubicStep.Top
end
set_option maxHeartbeats 2800000 in
theorem OMA.cubicModes :
    let primes (N : ℕ) := (Finset.range N).filter fun p => p.Prime ∧ p % 3 = 1
    ∀ k : ℕ, k % 3 ≠ 0 → Filter.Tendsto (fun N =>
      (∑ p ∈ primes N, Real.log p * Real.cos (OMA.CubicChar.ang k p)) / N) Filter.atTop (nhds 0) :=
  OMA.CubicStep.Top.log_modes
    (OMA.CubicStep.Boundary.main
      (OMA.CubicStep.VP.main OMA.cubicHecke OMA.angularPositivity)
      OMA.angularPrimePowers) OMA.angularTauberian

section
/- The supplement to cubic reciprocity in the direction needed: if p = N(q) with q congruent
to a unit modulo 6, then 2 is a cube modulo p. Let chi be a cubic character of (ZMod p) with
values in the Eisenstein integers and J = J(chi, chi). Mathlib gives J = -1 + z (omega - 1)^2,
so J = -1 (mod 3); pairing x with 1 - x gives J = chi(1/2)^2 = chi(2) (mod 2); and J has norm p,
so J is an associate of q or of its conjugate, hence congruent to a unit modulo 6. A finite
check modulo 6 then forces chi(2) = 1, and the kernel of a character of order three consists
of cubes. -/
namespace OMA.CubicRec
open AngularRing AngularShell AngularWeight OMA.CubicChar

abbrev omR : R := ⟨-1, 1⟩

set_option maxHeartbeats 2800000 in
lemma omR_cube : omR^3 = 1 := by decide

set_option maxHeartbeats 2800000 in
lemma omR_prim : IsPrimitiveRoot omR 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime omR_cube (by decide))

set_option maxHeartbeats 2800000 in
lemma red_add (x y : R) : red (x+y) = red x + red y := by
  simp only [red, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; rfl

set_option maxHeartbeats 2800000 in
lemma red_two_mul (x : R) : red (2*x) = rmul (2,0) (red x) := by
  rw [red_mul]; congr 1

set_option maxHeartbeats 2800000 in
lemma cube_roots : ∀ u ∈ units, u^3 = 1 → u = 1 ∨ u = omR ∨ u = omR^2 := by decide

set_option maxHeartbeats 2800000 in
lemma star_cube : ∀ u ∈ units, u^3 = 1 → star u = u^2 := by decide

set_option maxHeartbeats 2800000 in
lemma unit_of_cube {v : R} (h : v^3 = 1) : v ∈ units := by
  rw [mem_units, unit_iff]
  have h1 := congrArg N h
  rw [show v^3 = v*(v*v) by ring, N_mul, N_mul, N_one] at h1
  exact Nat.eq_one_of_mul_eq_one_right h1

set_option maxHeartbeats 2800000 in
lemma final_check : ∀ rz rw : Res, ∀ rc ∈ ([(5,1),(0,5)] : List Res),
    tab ((5,0) + rmul rz (3,3)) = some 0 → (5,0) + rmul rz (3,3) ≠ rc + rmul (2,0) rw := by
  decide +kernel

variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 2800000 in
lemma two_ne_zero' (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : (p:ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  rcases (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this with h' <;> omega

set_option maxHeartbeats 2800000 in
lemma chi_pow_three (χ : MulChar (ZMod p) R) (h3 : χ^3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    χ x ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by norm_num), h3, MulChar.one_apply (Ne.isUnit hx)]

set_option maxHeartbeats 2800000 in
lemma chi_inv_eq (χ : MulChar (ZMod p) R) (h3 : χ^3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    χ x⁻¹ = χ x ^ 2 := by
  have h1 : χ x⁻¹ * χ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have h2 : χ x ^ 2 * χ x = 1 := by rw [← pow_succ, chi_pow_three χ h3 hx]
  have hne : χ x ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

set_option maxHeartbeats 2800000 in
/-- Pairing `x` with `1 - x` in the Jacobi sum. -/
lemma jacobi_mod_two (h2 : p ≠ 2) (χ : MulChar (ZMod p) R) :
    ∃ w : R, jacobiSum χ χ = χ (2⁻¹) * χ (2⁻¹) + 2 * w := by
  classical
  have two := two_ne_zero' h2
  have half : (1 : ZMod p) - 2⁻¹ = 2⁻¹ := by
    have : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ two
    linear_combination -this
  have key (x : ZMod p) : x = 1 - x ↔ x = 2⁻¹ := by
    constructor
    · intro h
      have : (2 : ZMod p) * x = 1 := by linear_combination h
      exact eq_inv_of_mul_eq_one_right this
    · intro h; rw [h, half]
  let f (x : ZMod p) : R := χ x * χ (1 - x)
  let P (x : ZMod p) : Prop := x.val < (1 - x).val
  have fs (x : ZMod p) : f (1 - x) = f x := by simp only [f, sub_sub_cancel]; ring
  have point (x : ZMod p) : f x = (if P x then f x else 0) + (if P (1 - x) then f x else 0) +
      (if x = 2⁻¹ then f x else 0) := by
    by_cases a : P x
    · have b : ¬ P (1 - x) := by simp only [P, sub_sub_cancel] at *; omega
      have c : x ≠ 2⁻¹ := by
        intro e; rw [← key] at e; simp only [P] at a; rw [← e] at a; omega
      rw [if_pos a, if_neg b, if_neg c]; ring
    · by_cases b : P (1 - x)
      · have c : x ≠ 2⁻¹ := by
          intro e; rw [← key] at e; simp only [P] at b; rw [← e] at b; omega
        rw [if_neg a, if_pos b, if_neg c]; ring
      · have c : x = 2⁻¹ := by
          rw [← key]
          apply ZMod.val_injective
          have a' : ¬ x.val < (1-x).val := a
          have b' : ¬ (1-x).val < x.val := by simpa [P] using b
          omega
        rw [if_neg a, if_neg b, if_pos c]; ring
  have swap : ∑ x, (if P (1 - x) then f x else 0) = ∑ x, (if P x then f x else 0) := by
    have := Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p))
      (fun x => if P (1 - x) then f x else 0) (fun x => if P x then f x else 0)
      (fun x => by simp only [Equiv.subLeft_apply, sub_sub_cancel, fs])
    exact this
  refine ⟨∑ x, (if P x then f x else 0), ?_⟩
  have hJ : jacobiSum χ χ = ∑ x, f x := rfl
  rw [hJ, Finset.sum_congr rfl (fun x _ => point x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    swap, Finset.sum_ite_eq' Finset.univ (2⁻¹ : ZMod p)]
  simp only [Finset.mem_univ, if_true, f, half]
  ring

set_option maxHeartbeats 2800000 in
lemma star_chi (χ : MulChar (ZMod p) R) (h3 : χ^3 = 1) (x : ZMod p) :
    star (χ x) = χ⁻¹ x := by
  rw [MulChar.inv_apply']
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero]
  · rw [chi_inv_eq χ h3 hx]
    have c := chi_pow_three χ h3 hx
    exact star_cube _ (unit_of_cube c) c

set_option maxHeartbeats 2800000 in
lemma star_jacobi (χ : MulChar (ZMod p) R) (h3 : χ^3 = 1) :
    star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
  have e : star (jacobiSum χ χ) = starRingEnd R (jacobiSum χ χ) := rfl
  rw [e, jacobiSum, _root_.map_sum, jacobiSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul]
  change star (χ x) * star (χ (1 - x)) = _
  rw [star_chi χ h3, star_chi χ h3]

set_option maxHeartbeats 2800000 in
lemma place_injective : Function.Injective place := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact place_eq_zero hx

set_option maxHeartbeats 2800000 in
lemma norm_jacobi (χ : MulChar (ZMod p) R) (h3 : χ^3 = 1) (hχ : χ ≠ 1) (hχ2 : χ * χ ≠ 1) :
    N (jacobiSum χ χ) = p := by
  have hinj := place_injective
  let χ' := χ.ringHomComp place
  have H1 : χ' ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ
  have H2 : χ' * χ' ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]; exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ2
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.out.ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hc H1 H1 H2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ← map_mul,
    ZMod.card] at H
  have H' : jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (p : R) := hinj (by rw [H, map_natCast])
  rw [← star_jacobi χ h3, mul_conj] at H'
  exact_mod_cast H'

set_option maxHeartbeats 2800000 in
theorem cube_of_unit_class (hs : p%3=1) (q : R) (hq : N q = p) (ht : tab (red q) = some 0) :
    ∃ a : ZMod p, a^3 = 2 := by
  classical
  have h2 : p ≠ 2 := by omega
  have two := two_ne_zero' h2
  have hcard : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hcard omR_prim
  have h3 : χ^3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one χ
  have hχ : χ ≠ 1 := by intro h; rw [h, orderOf_one] at hord; omega
  have hχ2 : χ * χ ≠ 1 := by
    rw [← pow_two]; exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  -- the value at 2
  set c := χ 2 with hc
  have c3 : c^3 = 1 := chi_pow_three χ h3 two
  have chalf : χ (2⁻¹) * χ (2⁻¹) = c := by
    rw [chi_inv_eq χ h3 two, ← hc, ← pow_add]
    calc c^(2+2) = c^3 * c := by ring
      _ = c := by rw [c3, one_mul]
  obtain ⟨w, hw⟩ := jacobi_mod_two h2 χ
  rw [chalf] at hw
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by norm_num) h3 h3 hcard omR_prim
  have hsq : (omR - 1)^2 = ⟨3,-3⟩ := by decide
  rw [hsq] at hz
  -- J is an associate of q or of its conjugate
  set J := jacobiSum χ χ with hJ
  have hN := norm_jacobi χ h3 hχ hχ2
  have hunitJ : tab (red J) = some 0 := by
    rcases split_divides hp.out hq (show p ∣ N J by rw [hN]) with ⟨y, hy⟩ | ⟨y, hy⟩
    · have hNy : N y = 1 := by
        have := congrArg N hy
        rw [N_mul, hq, hN] at this
        have hp0 := hp.out.pos
        nlinarith
      have hyu : y ∈ units := (mem_units y).mpr ((unit_iff y).mpr hNy)
      rw [hy, red_mul, tab_mul, ht, units_tab y hyu]; rfl
    · have hNy : N y = 1 := by
        have := congrArg N hy
        rw [N_mul, N_star, hq, hN] at this
        have hp0 := hp.out.pos
        nlinarith
      have hyu : y ∈ units := (mem_units y).mpr ((unit_iff y).mpr hNy)
      rw [hy, red_mul, tab_mul, red_star, tab_conj, ht, units_tab y hyu]; rfl
  -- residues modulo 6
  have r3 : red J = (5,0) + rmul (red z) (3,3) := by
    rw [hz, red_add, red_mul]; rfl
  have r2 : red J = red c + rmul (2,0) (red w) := by
    rw [hw, red_add, red_two_mul]
  have cval : c = 1 := by
    rcases cube_roots c (unit_of_cube c3) c3 with h | h | h
    · exact h
    · exfalso
      have hr : red c = (5,1) := by rw [h]; rfl
      rw [r3] at hunitJ
      exact final_check (red z) (red w) (5,1) (by simp) hunitJ (r3.symm.trans (r2.trans (by rw [hr])))
    · exfalso
      have hr : red c = (0,5) := by rw [h]; rfl
      rw [r3] at hunitJ
      exact final_check (red z) (red w) (0,5) (by simp) hunitJ (r3.symm.trans (r2.trans (by rw [hr])))
  -- the kernel of a cubic character consists of cubes
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg (Units.mk0 (2 : ZMod p) two))
  have cg3 : χ (g : ZMod p) ^ 3 = 1 := chi_pow_three χ h3 g.ne_zero
  have cg1 : χ (g : ZMod p) ≠ 1 := by
    intro h1
    apply hχ
    rw [MulChar.eq_one_iff]
    intro a
    obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg a)
    rw [← hn, Units.val_pow_eq_pow_val, map_pow, h1, one_pow]
  have hcm : χ (g : ZMod p) ^ m = 1 := by
    have : ((g^m : (ZMod p)ˣ) : ZMod p) = 2 := by rw [hm]; rfl
    rw [← map_pow, ← Units.val_pow_eq_pow_val, this, ← hc, cval]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf (χ (g : ZMod p)) = 3 := orderOf_eq_prime cg3 cg1
  obtain ⟨t, ht⟩ := ho ▸ orderOf_dvd_of_pow_eq_one hcm
  refine ⟨((g^t : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, hm]
  rfl

end OMA.CubicRec
end

section
/- Assembly. For p = 1 (mod 3) the weight (1 + 2 cos(ang 1 p))/3 is the indicator of
the prime above p being congruent to a unit modulo 6, so the logarithmic mass of these primes
up to N is N/6 + o(N). They all have 2 as a cube residue, and Chebyshev's bound
pi(x) <= (log 4 + 1/10) x / log x finishes the comparison with the constant 12. -/
namespace OMA.CubicFinal
open Filter Real Finset AngularRing OMA.CubicChar
open scoped Topology

set_option maxHeartbeats 2800000 in
lemma weight (p : ℕ) (hp : p.Prime) (hs : p%3=1) :
    (1 + 2*Real.cos (ang 1 p))/3 =
      if tab (red (AngularArithmetic.fac p)) = some 0 then 1 else 0 := by
  have hN : N (AngularArithmetic.fac p) = p := AngularSplit.specified hp hs
  have h2 : ¬ 2 ∣ N (AngularArithmetic.fac p) := by
    rw [hN]; intro d
    rcases hp.eq_one_or_self_of_dvd 2 d with h | h <;> omega
  have h3 : ¬ 3 ∣ N (AngularArithmetic.fac p) := by rw [hN]; omega
  obtain ⟨i, hi⟩ := tab_some_of_N h2 h3
  unfold ang
  rw [hi]
  simp only [Option.getD_some, Nat.cast_one, one_mul, Option.some.injEq]
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := ZMod.val_lt i; omega
  rcases hv with h | h | h
  · have hi0 : i = 0 := (ZMod.val_eq_zero i).mp h
    rw [h, if_pos hi0]; norm_num
  · have hi0 : i ≠ 0 := fun e => by rw [e] at h; exact absurd h (by decide)
    rw [h, if_neg hi0]
    have e : ((1:ℕ):ℝ) * (2*π/3) = π - π/3 := by push_cast; ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · have hi0 : i ≠ 0 := fun e => by rw [e] at h; exact absurd h (by decide)
    rw [h, if_neg hi0]
    have e : ((2:ℕ):ℝ) * (2*π/3) = π/3 + π := by push_cast; ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

set_option maxHeartbeats 2800000 in
theorem h1 : ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    Nat.primeCounting x ≤
      12 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2}.ncard := by
  classical
  let P (N : ℕ) := (range N).filter fun p => p.Prime ∧ p % 3 = 1
  let Q (N : ℕ) := (P N).filter fun p => tab (red (AngularArithmetic.fac p)) = some 0
  have hQ (N : ℕ) : ∑ p ∈ Q N, Real.log p =
      (∑ p ∈ P N, Real.log p + 2 * ∑ p ∈ P N, Real.log p * Real.cos (ang 1 p))/3 := by
    calc ∑ p ∈ Q N, Real.log p
        = ∑ p ∈ P N, Real.log p * ((1 + 2*Real.cos (ang 1 p))/3) := by
          rw [sum_filter]
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨-, hpr, hm⟩ := mem_filter.mp hp
          rw [weight p hpr hm]
          split_ifs <;> simp
      _ = _ := by
          rw [mul_sum, ← sum_add_distrib, sum_div]
          refine sum_congr rfl fun p _ => ?_
          ring
  have T1 : Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p)/N) atTop (𝓝 (1/2:ℝ)) := OMA.splitMass
  have T2 : Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p * Real.cos (ang 1 p))/N) atTop (𝓝 0) :=
    OMA.cubicModes 1 (by norm_num)
  have T : Tendsto (fun N : ℕ => (∑ p ∈ Q N, Real.log p)/N) atTop (𝓝 (1/6:ℝ)) := by
    have h := (T1.add (T2.const_mul 2)).div_const 3
    have e : (1/2 + 2*0)/3 = (1/6:ℝ) := by norm_num
    rw [e] at h
    refine h.congr fun N => ?_
    rw [hQ]; ring
  have E0 : ∀ᶠ N : ℕ in atTop, (16/100:ℝ) * N < ∑ p ∈ Q N, Real.log p := by
    filter_upwards [T.eventually (lt_mem_nhds (by norm_num : (16/100:ℝ) < 1/6)),
      eventually_gt_atTop 0] with N hN hpos
    have hNpos : (0:ℝ) < N := by exact_mod_cast hpos
    rw [lt_div_iff₀ hNpos] at hN
    exact hN
  have E1 : ∀ᶠ n : ℕ in atTop, (16/100:ℝ) * ((n+1 : ℕ):ℝ) < ∑ p ∈ Q (n+1), Real.log p :=
    (tendsto_add_atTop_nat 1).eventually E0
  have E2 : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1/10) * n / Real.log n := by
    have h := tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1/10))
    filter_upwards [h] with n hn
    simpa only [Nat.floor_natCast] using hn
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (E1.and (E2.and (eventually_ge_atTop 3)))
  refine ⟨x0, fun n hn => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hx0 n hn
  set S := {p : ℕ | p ≤ n ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2} with hS
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsum : ∑ p ∈ Q (n+1), Real.log p ≤ (Q (n+1)).card * Real.log n := by
    have h := Finset.sum_le_card_nsmul (Q (n+1)) (fun p => Real.log p) (Real.log n) (by
      intro p hp
      obtain ⟨hp1, -⟩ := mem_filter.mp hp
      obtain ⟨hr, hpr, -⟩ := mem_filter.mp hp1
      have hlt := mem_range.mp hr
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (by omega : p ≤ n)))
    simpa [nsmul_eq_mul] using h
  have hsub : (↑(Q (n+1)) : Set ℕ) ⊆ S := by
    intro p hp
    obtain ⟨hp1, hc⟩ := mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hr, hpr, hm⟩ := mem_filter.mp hp1
    haveI : Fact p.Prime := ⟨hpr⟩
    exact ⟨by have := mem_range.mp hr; omega, hpr, hm,
      OMA.CubicRec.cube_of_unit_class hm (AngularArithmetic.fac p) (AngularSplit.specified hpr hm) hc⟩
  have hfin : S.Finite := (Set.finite_Iic n).subset (fun p hp => hp.1)
  have hcard : (Q (n+1)).card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hfin
  have hl4 : Real.log 4 < 139/100 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have a1 : (Nat.primeCounting n : ℝ) * Real.log n ≤ (Real.log 4 + 1/10) * n := by
    rw [le_div_iff₀ hlog] at e2; exact e2
  have key : (Nat.primeCounting n : ℝ) * Real.log n ≤ (12 * (Q (n+1)).card) * Real.log n := by
    push_cast at e1
    nlinarith [hsum, e1, a1, hl4]
  have h3 := le_of_mul_le_mul_right key hlog
  have h4 : (Nat.primeCounting n : ℝ) ≤ 12 * S.ncard :=
    h3.trans (by exact_mod_cast Nat.mul_le_mul_left 12 hcard)
  exact_mod_cast h4

end OMA.CubicFinal
end

set_option maxHeartbeats 2800000 in
theorem OMA.lowerBoundH1 : OMA.R_mo_474015_R1.H1 := OMA.CubicFinal.h1
end


-- Module Bands
section
/- Prime input for the two short ranges. The arithmetic progression PNT is
the public theorem in the existing H1 proof (PR 221785). -/
namespace PrimeBands
open Filter Real Finset Asymptotics
open scoped Classical Topology
noncomputable section

def good (p : ℕ) := p.Prime ∧ p % 3 = 2
def ps (n : ℕ) := (Iic n).filter good
def band (a b : ℕ) := (Ioc (2^a) (2^b)).filter good
def θ (n : ℕ) := ∑ p ∈ ps n, log p
def mass (s : Finset ℕ) := ∑ p ∈ s, (p:ℝ)⁻¹


theorem pnt : ∀ᶠ n : ℕ in atTop,
    47/100*(n:ℝ) ≤ θ n ∧ θ n ≤ 53/100*(n:ℝ) := by
  have h := Fact727AP.chebyshev_asymptotic_pnt (q:=3) (a:=2)
    (by decide) (by decide) (by decide)
  rw [show Nat.totient 3 = 2 by decide,Nat.cast_ofNat] at h
  have nz : ∀ᶠ x : ℝ in atTop, x/2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx; positivity
  have hlim := ((isEquivalent_iff_tendsto_one nz).mp h).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv : Tendsto (fun n : ℕ => θ n / ((n:ℝ)/2)) atTop (𝓝 1) := by
    have he (n : ℕ) : ps n = ((Iic n).filter Nat.Prime).filter (fun p => p%3=2) := by
      ext p; simp [ps,good,and_assoc]
    simpa only [Function.comp_def, Pi.div_apply,Nat.floor_natCast, θ, he,
      ← sum_filter] using hlim
  filter_upwards [eventually_gt_atTop 0,hv.eventually (lt_mem_nhds (by norm_num : (94:ℝ)/100 < 1)),
    hv.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 106/100))] with n hn hl hu
  have hp : 0 < (n:ℝ)/2 := by positivity
  constructor <;> linarith [(lt_div_iff₀ hp).mp hl,(div_lt_iff₀ hp).mp hu]

theorem split (j : ℕ) :
    θ (2^(j+1)) = θ (2^j) + ∑ p ∈ band j (j+1), log p := by
  have hs : ps (2^(j+1)) = ps (2^j) ∪ band j (j+1) := by
    have hl : (2:ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    ext p
    simp only [ps,band,mem_filter,mem_Iic,mem_union,mem_Ioc]
    by_cases h : good p <;> simp [h]
    omega
  have hd : Disjoint (ps (2^j)) (band j (j+1)) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact not_lt_of_ge (mem_Iic.mp (mem_filter.mp hp).1) (mem_Ioc.mp (mem_filter.mp hq).1).1
  unfold θ
  rw [hs,sum_union hd]

theorem block {N n j : ℕ}
    (ht : ∀ m ≥ N, 47/100*(m:ℝ) ≤ θ m ∧ θ m ≤ 53/100*(m:ℝ))
    (hN : N ≤ n) (hl : 72*n ≤ j) (hu : j+1 ≤ 74*n) :
    1/400 ≤ (n:ℝ)*mass (band j (j+1)) ∧ (n:ℝ)*mass (band j (j+1)) ≤ 1 := by
  have hj : n ≤ 2^j := le_trans (by omega) Nat.lt_two_pow_self.le
  have hk : n ≤ 2^(j+1) := le_trans (by omega) Nat.lt_two_pow_self.le
  have ha := ht _ (hN.trans hj)
  have hb := ht _ (hN.trans hk)
  rw [split] at hb
  push_cast at ha hb
  rw [pow_succ] at hb
  let T := band j (j+1)
  have bounds (p : ℕ) (hp : p ∈ T) :
      (2:ℝ)^j*(2*n)*(p:ℝ)⁻¹ ≤ log p ∧ log p ≤ (2:ℝ)^j*(148*n)*(p:ℝ)⁻¹ := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have ht : (2:ℝ)^j < p := by exact_mod_cast h1
    have ht' : (p:ℝ) ≤ 2^(j+1) := by exact_mod_cast h2
    have hp' : (0:ℝ) < p := (by positivity : (0:ℝ) < 2^j).trans ht
    have hm := Real.log_le_log (by positivity) ht.le
    have hm' := Real.log_le_log hp' ht'
    rw [Real.log_pow] at hm hm'
    have hr : 2*(n:ℝ) ≤ log p := by
      have hh : 72*(n:ℝ) ≤ j := by exact_mod_cast hl
      linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg j)]
    have hs : log p ≤ 74*(n:ℝ) := by
      have hh : ((j+1:ℕ):ℝ) ≤ 74*n := by exact_mod_cast hu
      linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (j+1))]
    rw [pow_succ] at ht'
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ hp',le_div_iff₀ hp']
    constructor
    · rw [mul_comm (log _)]
      exact mul_le_mul ht.le hr (by positivity) hp'.le
    · apply (mul_le_mul_of_nonneg_right hs hp'.le).trans
      linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) n)]
  have hlo := sum_le_sum (s:=T) (fun p hp => (bounds p hp).1)
  have hhi := sum_le_sum (s:=T) (fun p hp => (bounds p hp).2)
  rw [← mul_sum] at hlo hhi
  change 1/400 ≤ (n:ℝ) * ∑ p ∈ T, (p:ℝ)⁻¹ ∧ (n:ℝ) * (∑ p ∈ T, (p:ℝ)⁻¹) ≤ 1
  change 47/100 * ((2:ℝ)^j*2) ≤ θ (2^j) + (∑ p ∈ T,log p) ∧ _ at hb
  have hbb : θ (2^j) + (∑ p ∈ T,log p) ≤ 53/100*((2:ℝ)^j*2) := hb.2
  have hz : 0 < (2:ℝ)^j := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hz
    linarith only [ha.2,hb.1,hhi,hz]
  · apply le_of_mul_le_mul_left _ hz
    linarith only [ha.1,hbb,hlo,hz]

theorem add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    mass (band a c) = mass (band a b) + mass (band b c) := by
  have h1 : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) hab
  have h2 : (2:ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) hbc
  have he : band a c = band a b ∪ band b c := by
    ext p
    simp only [band,mem_filter,mem_union,mem_Ioc]
    by_cases h : good p <;> simp [h]
    omega
  have hd : Disjoint (band a b) (band b c) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2 (mem_Ioc.mp (mem_filter.mp hq).1).1
  unfold mass
  rw [he,sum_union hd]

theorem allBlocks {N n a b : ℕ}
    (ht : ∀ m ≥ N, 47/100*(m:ℝ) ≤ θ m ∧ θ m ≤ 53/100*(m:ℝ))
    (hN : N ≤ n) (hn : 150 ≤ n) (hl : 72*n ≤ a) (hu : b ≤ 74*n)
    (h : n ≤ 2*(b-a)) (h' : b-a ≤ n) :
    1/800 ≤ mass (band a b) ∧ mass (band a b) ≤ 1 := by
  have main (l : ℕ) (hd : a+l ≤ b) :
      (l:ℝ)/400 ≤ n*mass (band a (a+l)) ∧ (n:ℝ)*mass (band a (a+l)) ≤ l := by
    induction l with
    | zero => simp [mass,band]
    | succ l ih =>
      rw [← Nat.add_assoc,add _ (a+l) _ (by omega) (by omega)]
      have hx := block ht hN (j:=a+l) (by omega) (by omega)
      push_cast
      constructor <;> linarith [(ih (by omega)).1,(ih (by omega)).2,hx.1,hx.2]
  have hm := main (b-a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a ≤ b)] at hm
  have hx : (n:ℝ) ≤ 2*((b-a:ℕ):ℝ) := by exact_mod_cast h
  have hy : ((b-a:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast h'
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

def Pool (H : ℕ) (U V : Finset ℕ) : Prop :=
  (∀ r ∈ U, good r ∧ H^72 < r^100 ∧ r^100 ≤ H^73) ∧
  (∀ s ∈ V, good s ∧ H^73 < s^100 ∧ s^100 ≤ H^74) ∧
  1/1000000 ≤ mass U * mass V ∧ mass U * mass V ≤ 1

theorem pools : ∀ᶠ H : ℕ in atTop, ∃ U V, Pool H U V := by
  obtain ⟨N,ht⟩ := eventually_atTop.mp pnt
  filter_upwards [eventually_ge_atTop ((2^100)^(N+150))] with H hH
  let n := Nat.log (2^100) H
  have hN : N+150 ≤ n := Nat.le_log_of_pow_le (by decide) hH
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have h1 : (2^100)^n ≤ H := Nat.pow_log_le_self _ hh.ne'
  have h2 : H < (2^100)^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have part (a b : ℕ) (p : ℕ) (hp : p ∈ band (a*(n+1)) (b*n)) :
      good p ∧ H^a < p^100 ∧ p^100 ≤ H^b := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    refine ⟨hg,?_,?_⟩
    · refine lt_of_le_of_lt (Nat.pow_le_pow_left h2.le a) ?_
      rw [←pow_mul,←pow_mul, show 100*((n+1)*a) = a*(n+1)*100 by ring, pow_mul]
      exact Nat.pow_lt_pow_left hl (by decide)
    · apply le_trans (Nat.pow_le_pow_left hu 100)
      apply le_trans _ (Nat.pow_le_pow_left h1 b)
      rw [←pow_mul,←pow_mul,←pow_mul,show b*n*100 = 100*(n*b) by ring]
  refine ⟨band (72*(n+1)) (73*n),band (73*(n+1)) (74*n),part 72 73,
    part 73 74,?_⟩
  have a := allBlocks (a:=72*(n+1)) (b:=73*n) ht (n:=n) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have b := allBlocks (a:=73*(n+1)) (b:=74*n) ht (n:=n) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  constructor
  · exact le_trans (by norm_num : (1:ℝ)/1000000 ≤ 1/800*(1/800))
      (mul_le_mul a.1 b.1 (by norm_num) (by linarith [a.1]))
  · exact (mul_le_mul a.2 b.2 (by linarith [b.1]) (by norm_num)).trans (by norm_num)
end
end PrimeBands
end


-- Module Cube
section
namespace BoxImage
open Finset
open scoped Classical
abbrev Pt := ℤ × ℤ × ℤ
noncomputable section
def B (H : ℕ) :=
  let I := Icc (-(H:ℤ)) (H:ℤ)
  I ×ˢ I ×ˢ I

theorem vol (H : ℕ) : (B H).card = (2*H+1)^3 := by
  have he : (Icc (-(H:ℤ)) (H:ℤ)).card = 2*H+1 := by rw [Int.card_Icc]; omega
  simp only [B,card_product,he]
  ring

theorem inside {z : Pt} {H : ℕ} :
    z ∈ B H ↔ (-(H:ℤ) ≤ z.1 ∧ z.1 ≤ (H:ℤ)) ∧
      (-(H:ℤ) ≤ z.2.1 ∧ z.2.1 ≤ (H:ℤ)) ∧ (-(H:ℤ) ≤ z.2.2 ∧ z.2.2 ≤ (H:ℤ)) := by
  simp only [B, mem_product, mem_Icc]

theorem large (z : Pt) : ∃ H : ℕ, z ∈ B H := by
  refine ⟨z.1.natAbs+z.2.1.natAbs+z.2.2.natAbs,inside.mpr ?_⟩
  omega

theorem Bmono {M N : ℕ} (h : M ≤ N) : B M ⊆ B N := by
  intro x hx
  rw [inside] at hx ⊢
  omega

theorem Badd {H R : ℕ} {x y : Pt} (hx : x ∈ B H) (hy : y ∈ B R) :
    x + y ∈ B (H+R) := by
  simp only [inside, Prod.fst_add, Prod.snd_add] at *
  omega

theorem Bsub {H R : ℕ} {x y : Pt} (hx : x ∈ B H) (hy : y ∈ B R) :
    x - y ∈ B (H+R) := by
  simp only [inside, Prod.fst_sub, Prod.snd_sub] at *
  omega

def cut (x : ℤ) (d : ℕ) := max (-(d:ℤ)) (min x (d:ℤ))
def segment (x : Pt) (d : ℕ) : Pt := (cut x.1 d, cut x.2.1 d, cut x.2.2 d)

theorem clip (x : Pt) (d : ℕ) : segment x d ∈ B d := by
  simp only [inside,segment,cut]
  omega

theorem leftOver {x : Pt} {D d : ℕ} (hx : x ∈ B D) (hd : d ≤ D) :
    x - segment x d ∈ B (D-d) := by
  simp only [inside,segment,cut,Prod.fst_sub,Prod.snd_sub] at *
  omega

variable {A : Type} [AddCommGroup A] (f : Pt →+ A)
def imB (h : ℕ) : Finset A := (B h).image f
def kerB (h : ℕ) : Finset Pt := (B h).filter (fun z => f z = 0)

theorem reps (h : ℕ) : ∃ rep : A → Pt, ∀ a ∈ imB f h, rep a ∈ B h ∧ f (rep a) = a := by
  have ht : ∀ a ∈ imB f h, ∃ x ∈ B h, f x = a := by
    intro a ha; exact mem_image.mp ha
  choose! g hg using ht
  exact ⟨g,hg⟩

theorem packing (H R : ℕ) :
    (kerB f H).card * (imB f R).card ≤ (B (H+R)).card := by
  obtain ⟨g,hg⟩ := reps f R
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : Pt × A => z.1 + g z.2)
  · rintro ⟨x,a⟩ h
    obtain ⟨hx,ha⟩ := mem_product.mp h
    exact Badd (mem_filter.mp hx).1 (hg _ ha).1
  · rintro ⟨x,a⟩ h ⟨y,b⟩ h' he
    obtain ⟨hx,ha⟩ := mem_product.mp h
    obtain ⟨hy,hb⟩ := mem_product.mp h'
    change x + g a = y + g b at he
    have hh : a = b := by
      simpa only [map_add,(mem_filter.mp hx).2,(mem_filter.mp hy).2,
        (hg _ ha).2,(hg _ hb).2,zero_add] using congrArg f he
    subst b
    exact Prod.ext (add_right_cancel he) rfl

theorem cover (H R : ℕ) (h : R ≤ H) (hf : imB f (H-R) ⊆ imB f R) :
    (B (H-R)).card ≤ (kerB f H).card * (imB f R).card := by
  obtain ⟨g,hg⟩ := reps f R
  have rep (x : Pt) (hx : x ∈ B (H-R)) : f x ∈ imB f R :=
    hf (mem_image_of_mem f hx)
  rw [← card_product]
  apply card_le_card_of_injOn (fun x : Pt => (x - g (f x), f x))
  · intro x hx
    obtain ⟨hu,hv⟩ := hg (f x) (rep x hx)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Bmono (by omega) (Bsub hx hu),
      by rw [map_sub,hv,sub_self]⟩,rep x hx⟩
  · intro x _ y _ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    rw [hy] at hx
    exact sub_left_inj.mp hx

theorem small (Y : ℕ) :
    (B Y).card ≤ (kerB f (Y+Y)).card * (imB f Y).card := by
  simpa only [Nat.add_sub_cancel] using
    (cover f (Y+Y) Y (by omega) (by rw [Nat.add_sub_cancel]))

/-- If the image at radius 3kY is incomplete, take a shortest representative
of a missing class. Its initial segments induce k disjoint translates. -/
theorem growth [Fintype A] (surj : Function.Surjective f) {k Y : ℕ}
    (hy : 1 ≤ Y) (miss : imB f (k*(3*Y)) ≠ univ) :
    k * (imB f Y).card ≤ (imB f (k*(3*Y))).card := by
  let R := k*(3*Y)
  obtain ⟨a,ha⟩ : ∃ a, a ∉ imB f R := by
    by_contra! h
    exact miss (eq_univ_of_forall h)
  have has : ∃ d, a ∈ imB f d := by
    obtain ⟨x,hx⟩ := surj a
    obtain ⟨d,hd⟩ := large x
    exact ⟨d,mem_image.mpr ⟨x,hd,hx⟩⟩
  let D := Nat.find has
  obtain ⟨x,hx,fx⟩ := mem_image.mp (show a ∈ imB f D from Nat.find_spec has)
  have hD : R < D := by
    by_contra! h
    exact ha (mem_image.mpr ⟨x,Bmono h hx,fx⟩)
  let z := fun j : ℕ => segment x (j*(3*Y))
  have step {i j : ℕ} (hij : i < j) (hj : j < k) {u v : A}
      (hu : u ∈ imB f Y) (hv : v ∈ imB f Y)
      (he : f (z i)+u = f (z j)+v) : False := by
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have h1 : i*(3*Y)+3*Y ≤ j*(3*Y) := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (3*Y) hij
    have h2 : j*(3*Y) ≤ R := Nat.mul_le_mul_right _ hj.le
    have ht : x - z j ∈ B (D-j*(3*Y)) := leftOver hx (by omega)
    have h3 : z i + y - w + (x-z j) ∈ B (i*(3*Y)+Y+Y+(D-j*(3*Y))) :=
      Badd (Bsub (Badd (clip _ _) hy') hw) ht
    have h4 : f (z i + y - w + (x-z j)) = a := by
      rw [map_add,map_sub,map_add,he,add_sub_cancel_right,map_sub,fx,add_sub_cancel]
    have h5 : D ≤ i*(3*Y)+Y+Y+(D-j*(3*Y)) :=
      Nat.find_min' has (mem_image.mpr ⟨_,h3,h4⟩)
    omega
  suffices (range k ×ˢ imB f Y).card ≤ (imB f R).card by simpa [R] using this
  apply card_le_card_of_injOn (fun p : ℕ × A => f (z p.1) + p.2)
  · rintro ⟨j,u⟩ h
    obtain ⟨hj,hu⟩ := mem_product.mp h
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hu
    have h1 : j*(3*Y)+3*Y ≤ k*(3*Y) := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (3*Y) (mem_range.mp hj)
    exact mem_image.mpr ⟨z j+y,Bmono (by omega) (Badd (clip _ _) hy'),map_add f _ _⟩
  · rintro ⟨i,u⟩ h ⟨j,v⟩ h' he
    obtain ⟨hi,hu⟩ := mem_product.mp h
    obtain ⟨hj,hv⟩ := mem_product.mp h'
    change f (z i)+u = f (z j)+v at he
    rcases lt_trichotomy i j with hl|rfl|hr
    · exact (step hl (mem_range.mp hj) hu hv he).elim
    · exact Prod.ext rfl (add_left_cancel he)
    · exact (step hr (mem_range.mp hi) hv hu he.symm).elim

end
end BoxImage
end


-- Module Compare
section
namespace BoxImage
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] [Fintype A] (f : Pt →+ A)

def volR (n : ℕ) : ℝ := (B n).card
def pop (n : ℕ) : ℝ := (kerB f n).card
def mass (A : Type) [Fintype A] : ℝ := (Fintype.card A : ℝ)⁻¹

theorem volpos (n : ℕ) : 0 < volR n := by
  unfold volR; rw [vol]; positivity

theorem missBound (surj : Function.Surjective f) {H R k Y : ℕ}
    (hy : 1 ≤ Y) (hk : 1 ≤ k) (hr : R = k*(3*Y)) (miss : imB f R ≠ univ) :
    volR (H+R) / (imB f R).card ≤ volR (H+R) * pop f (Y+Y) / ((k:ℝ)*volR Y) := by
  have h : k * (B Y).card ≤ (kerB f (Y+Y)).card * (imB f R).card := by
    apply (Nat.mul_le_mul_left k (small f Y)).trans
    rw [mul_left_comm,hr]
    exact Nat.mul_le_mul_left _ (growth f surj hy (hr ▸ miss))
  have he : (k:ℝ)*volR Y ≤ pop f (Y+Y) * (imB f R).card := by
    unfold volR pop; exact_mod_cast h
  have h0 : 0 < (k:ℝ)*volR Y := mul_pos (by exact_mod_cast hk) (volpos _)
  have hi : (0:ℝ) < (imB f R).card :=
    pos_of_mul_pos_right (h0.trans_le he) (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hi h0,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (volpos _).le

theorem counts (surj : Function.Surjective f) {H R k Y : ℕ}
    (hy : 1 ≤ Y) (hk : 1 ≤ k) (hr : R = k*(3*Y)) (hh : R ≤ H) :
    let err := volR (H+R) * pop f (Y+Y) / ((k:ℝ)*volR Y)
    volR (H-R)*mass A - err ≤ pop f H ∧ pop f H ≤ volR (H+R)*mass A + err := by
  have h0 := volpos (H+R)
  have hy' := volpos Y
  have hg : 0 < (Fintype.card A:ℝ) := by positivity
  have he : 0 ≤ volR (H+R) * pop f (Y+Y) / ((k:ℝ)*volR Y) := by unfold pop; positivity
  have hm : 0 ≤ volR (H+R)*mass A := by unfold mass; positivity
  have hp : pop f H * (imB f R).card ≤ volR (H+R) := by
    unfold pop volR; exact_mod_cast packing f H R
  dsimp only
  by_cases h : imB f R = univ
  · have hl := cover f H R hh (by rw [h]; exact subset_univ _)
    rw [h,card_univ] at hl hp
    unfold mass
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    exact ⟨(sub_le_self _ he).trans ((div_le_iff₀ hg).mpr (by unfold volR pop; exact_mod_cast hl)),
      ((le_div_iff₀ hg).mpr hp).trans (le_add_of_nonneg_right he)⟩
  have hc : 0 < (imB f R).card := by
    exact card_pos.mpr ⟨f 0,mem_image.mpr ⟨0,inside.mpr (by simp),rfl⟩⟩
  have hc' : (0:ℝ) < (imB f R).card := by exact_mod_cast hc
  have hb := missBound f (H:=H) surj hy hk hr h
  have hu : volR (H-R)*mass A ≤ volR (H+R) / (imB f R).card := by
    unfold mass
    rw [← div_eq_mul_inv]
    exact div_le_div₀ h0.le (show volR (H-R) ≤ volR (H+R) by
      unfold volR; exact_mod_cast card_le_card (Bmono (show H-R ≤ H+R by omega)))
      hc' (by exact_mod_cast card_le_univ (imB f R))
  exact ⟨(sub_nonpos.mpr (hu.trans hb)).trans (Nat.cast_nonneg _),
    (((le_div_iff₀ hc').mpr hp).trans hb).trans (le_add_of_nonneg_left hm)⟩

def radius (K : ℕ) := (10000000*K)*(3*((2*K)^157))
def smallR (K : ℕ) := (2*K)^157

theorem boundary {K H : ℕ} (hk : (2^200)^3 ≤ K) (hh : K^160 ≤ H) :
    let R := radius K
    R ≤ H ∧ volR (H+R) ≤ 2 * volR H ∧
    (volR H - volR (H-R)) * K ≤ volR H / 16 ∧
    (volR (H+R) - volR H) * K ≤ volR H / 16 := by
  have hk' : 1 ≤ K := le_trans (by decide) hk
  have htt : 1024*radius K*K ≤ H := by
    have hl : 30720000000*2^157 ≤ K := le_trans (by decide) hk
    apply le_trans _ hh
    unfold radius
    rw [mul_pow]
    calc
      _ = (30720000000*2^157)*K^159 := by ring
      _ ≤ K*K^159 := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  have hr : radius K ≤ H := le_trans (by nlinarith) htt
  have hA : (1024:ℝ)*radius K*K ≤ H := by exact_mod_cast htt
  have hB : 1 ≤ (K:ℝ) := by exact_mod_cast hk'
  have hC : (1024:ℝ)*radius K ≤ H := by nlinarith [Nat.cast_nonneg (α:=ℝ) (radius K)]
  let X : ℝ := 2*(H:ℝ)+1
  let Y : ℝ := 2*(radius K:ℝ)
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have h1 : 1024*Y*K ≤ X := by unfold Y X; linarith
  have h2 : 1024*Y ≤ X := by unfold Y X; linarith
  have h3 : (X+Y)^3-X^3 ≤ 7*Y*X^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ X-Y by linarith) (show 0 ≤ 4*X*Y+Y^2 by positivity)]
  have h4 : X^3-(X-Y)^3 ≤ (X+Y)^3-X^3 := by nlinarith [mul_nonneg hx.le (sq_nonneg Y)]
  have h5 : ((X+Y)^3-X^3)*K ≤ X^3/16 := by
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg X),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg K),show 0 ≤ X^3 by positivity]
  have h6 : (X+Y)^3 ≤ 2*X^3 := by
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg X),h3,show 0 ≤ X^3 by positivity]
  refine ⟨hr,?_⟩
  simp only [volR,vol,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub hr]
  rw [show (2:ℝ)*(H+radius K)+1 = X+Y by unfold X Y; ring,
      show (2:ℝ)*(H-radius K)+1 = X-Y by unfold X Y; ring]
  exact ⟨h6,(mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg K)).trans h5,h5⟩
theorem summary {H K : ℕ} (hk : (2^200)^3 ≤ K) (hh : K^160 ≤ H)
    {ι : Type} (I : Finset ι) (m s t : ι → ℝ)
    (mu : (∑ i ∈ I, m i) ≤ 1)
    (ht : ∑ i ∈ I, t i ≤ 10000 * volR (smallR K))
    (h : ∀ i ∈ I,
      let err := volR (H+radius K) * t i / ((10000000*(K:ℝ))*volR (smallR K))
      volR (H-radius K)*m i - err ≤ s i ∧
      s i ≤ volR (H+radius K)*m i + err) :
    (∑ i ∈ I, m i) * volR H - volR H/K/8 ≤ ∑ i ∈ I, s i ∧
    (∑ i ∈ I, s i) ≤ (∑ i ∈ I, m i) * volR H + volR H/K/8 := by
  have hk' : 1 ≤ K := le_trans (by decide) hk
  have hkr : 0 < (K:ℝ) := by exact_mod_cast hk'
  obtain ⟨hr,hp,hlo,hhi⟩ := boundary hk hh
  let e := fun i => volR (H+radius K)*t i/((10000000*(K:ℝ))*volR (smallR K))
  have he : (∑ i ∈ I, e i) * K ≤ volR H/16 := by
    unfold e
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    have hy := volpos (smallR K)
    have hk0 := volpos (H+radius K)
    have hv := volpos H
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht hk0.le,
      mul_le_mul_of_nonneg_right hp hy.le, mul_pos hv hy]
  have h1 : 0 ≤ volR H-volR (H-radius K) := sub_nonneg.mpr (by
    unfold volR; exact_mod_cast card_le_card (Bmono (Nat.sub_le H (radius K))))
  have h2 : 0 ≤ volR (H+radius K)-volR H := sub_nonneg.mpr (by
    unfold volR; exact_mod_cast card_le_card (Bmono (Nat.le_add_right H (radius K))))
  constructor
  · have ha : (∑ i ∈ I, (volR (H-radius K)*m i-e i)) ≤ ∑ i ∈ I, s i :=
      sum_le_sum (fun i hi => (h i hi).1)
    rw [sum_sub_distrib,← mul_sum] at ha
    apply le_of_mul_le_mul_right _ hkr
    rw [sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hkr.ne']
    linarith only [he, mul_le_mul_of_nonneg_right ha hkr.le, hlo,
      mul_le_mul_of_nonneg_right mu (mul_nonneg h1 hkr.le)]
  · have ha : (∑ i ∈ I, s i) ≤ ∑ i ∈ I, (volR (H+radius K)*m i+e i) :=
      sum_le_sum (fun i hi => (h i hi).2)
    rw [sum_add_distrib,← mul_sum] at ha
    apply le_of_mul_le_mul_right _ hkr
    rw [add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hkr.ne']
    linarith only [he, mul_le_mul_of_nonneg_right ha hkr.le, hhi,
      mul_le_mul_of_nonneg_right mu (mul_nonneg h2 hkr.le)]

theorem sharp (surj : Function.Surjective f) {H K : ℕ} (hk : (2^200)^3 ≤ K) (hh : K^160 ≤ H) :
    let err := volR (H+radius K) * pop f (smallR K+smallR K) / ((10000000*(K:ℝ))*volR (smallR K))
    volR (H-radius K)*mass A - err ≤ pop f H ∧
      pop f H ≤ volR (H+radius K)*mass A + err := by
  have h : 1 ≤ K := le_trans (by decide) hk
  have hy : 0 < smallR K := by unfold smallR; positivity
  have hi := counts f surj hy (show 1 ≤ 10000000*K by omega)
    (rfl : radius K = 10000000*K*(3*smallR K)) (boundary hk hh).1
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hi

end
end BoxImage
end


-- Module OMAReductions.R_mo_474015_R1_H2_R1
section
-- Reduction mo-474015.R1.H2.R1 by @qtyan0721, with OpenAI Codex (GPT-6).
-- Split off the singular denominators of a small cubic norm representation.
-- The regular branch is motivated by Entin and ChatGPT 6.3 Astra,
-- Hexagon 2612.04302v2, Theorem 3 (1.1), unconditional in the preprint.
-- We use no imported analytic result about cubic roots.
namespace OMA.R_mo_474015_R1_H2_R1

open Real Filter

-- The exceptional primes are indexed by a pair in a box of side O(P^(1/3)).
def H1 : Prop :=
  ∃ N : ℕ, ∀ P H : ℕ, N ≤ P → H^3 ≤ 2*P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) * Real.log P ≤ (P : ℝ)/512

-- Only regular inverse residues for prime divisors of cubic norms.
-- The cardinality counts primes, not triples. The power saving is uniform in X.
def H2 : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ N : ℕ, ∀ P H X : ℕ, N ≤ P → H^3 ≤ 2*P →
    1 ≤ X → X ≤ P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard : ℝ) ≤
      C * ((X : ℝ) / Real.log P + (P : ℝ) ^ (1 - c))


/-- A convenient lower bound from the lcm argument. -/
theorem primeLogLower {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) / 3 ≤ (Nat.primeCounting n : ℝ) * log n := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / 2^3 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at hlog
  push_cast at hlog
  have hl := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- An eventual bound in doubling intervals yields a subsequential
    cumulative bound. No prime number theorem is required. -/
theorem doublingDensity {B : ℕ → ℕ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → ((B (2*n) : ℝ) - B n) * log n ≤ n / (256 : ℝ)) :
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 13 * B n ≤ Nat.primeCounting n := by
  intro M
  by_contra! hbad
  let F (n : ℕ) : ℝ := (B n : ℝ) * log n / n
  let K := max 16 (max M N)
  have hdrop (n : ℕ) (hn : K ≤ n) : F (2*n) ≤ F n - 1/400 := by
    have h16 : 16 ≤ n := by unfold K at hn; omega
    have h4 : (2 : ℝ)^2 ≤ n := by norm_num; exact_mod_cast (show 4 ≤ n by omega)
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have haux : log (2 * (n : ℝ)) ≤ 3/2 * log n := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith
    have hπ : (Nat.primeCounting n : ℝ) ≤ 13 * B n := by
      exact_mod_cast (hbad n (by unfold K at hn; omega)).le
    have hl := (primeLogLower h16).trans (mul_le_mul_of_nonneg_right hπ
      (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
    have hb := mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (B (2*n)) (α := ℝ))
    have hg := h n (by unfold K at hn; omega)
    unfold F
    push_cast
    field_simp
    linarith
  have hi (k : ℕ) : F (2^k * K) ≤ F K - k / 400 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hdrop (2^k * K) (Nat.le_mul_of_pos_left _ (by positivity))
      rw [pow_succ', mul_assoc]
      push_cast
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (400 * F K)
  have hp : 1 ≤ 2^k * K :=
    (show 1 ≤ K by unfold K; omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hF : 0 ≤ F (2^k * K) := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast hp))) (Nat.cast_nonneg _)
  linarith [hi k]

theorem noCube (u v : ℤ) (h : u^3 = 2*v^3) : u = 0 ∧ v = 0 := by
  suffices ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x^3 = 2*y^3 → x = 0 ∧ y = 0 from
    this _ u v rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hy he
    by_cases hz : y = 0
    · subst y
      simp at he
      exact ⟨he, rfl⟩
    have ex : 2 ∣ x := by
      apply (by norm_num; exact Nat.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow (n := 3)
      rw [he]
      exact dvd_mul_right _ _
    obtain ⟨z, rfl⟩ := ex
    have hy3 : y^3 = 2*(2*z^3) := by linarith
    have ey : 2 ∣ y := by
      apply (by norm_num; exact Nat.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow (n := 3)
      rw [hy3]
      exact dvd_mul_right _ _
    obtain ⟨w, rfl⟩ := ey
    have hi := ih w.natAbs (by omega) z w rfl (by linarith)
    omega

theorem normIdentity {R : Type*} [CommRing R] (t u v a : R)
    (ha : a^3 = 2) (ht : t+u*a+v*a^2 = 0) :
    t^3 + 2*u^3 + 4*v^3 - 6*t*u*v = 0 ∧
    (u^3-2*v^3)*a = 4*u*v^2-u^2*t-v*t^2 := by
  have he : t = -(u*a+v*a^2) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ht])
  rw [he]
  constructor
  · linear_combination -(a^3*v^3 + 3*a^2*u*v^2 + 3*a*u^2*v + u^3 + 2*v^3)*ha
  · linear_combination (2*u*v^2 + a*v^3)*ha

theorem eliminant {R : Type*} [CommRing R] (t u v : R) :
    (4*u*v^2-u^2*t-v*t^2)^3 - 2*(u^3-2*v^3)^3 =
    (t^3+2*u^3+4*v^3-6*t*u*v) *
    (-t^3*v^3-3*t^2*u^2*v^2+t*(-3*u^4*v+6*u*v^4)-u^6+8*u^3*v^3+4*v^6) := by
  ring

theorem boxSize (P : ℕ) : ∃ H : ℕ, H^3 ≤ 2*P ∧ 2*P < (H+1)^3 := by
  have hex : ∃ n : ℕ, 2*P < (n+1)^3 :=
    ⟨2*P, lt_of_lt_of_le (by omega : 2*P < 2*P+1) (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · simp [h]
  have hh := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  exact le_of_not_gt hh

theorem smallRelation {H p : ℕ} (hp : p.Prime) (hh : H < p) (hbox : p < (H+1)^3)
    (a : ZMod p) :
    ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
      u^3-2*v^3 ≠ 0 ∧ (t : ZMod p)+u*a+v*a^2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f (x : Fin (H+1) × Fin (H+1) × Fin (H+1)) : ZMod p :=
    x.1.val + x.2.1.val*a + x.2.2.val*a^2
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← sq, ← pow_succ]
    exact hbox)
  let t : ℤ := (x.1.val : ℤ) - y.1.val
  let u : ℤ := (x.2.1.val : ℤ) - y.2.1.val
  let v : ℤ := (x.2.2.val : ℤ) - y.2.2.val
  have hr : (t : ZMod p)+u*a+v*a^2 = 0 := by
    unfold t u v
    push_cast
    unfold f at he
    linear_combination he
  refine ⟨t,u,v,by unfold t; rw [abs_le]; omega,by unfold u; rw [abs_le]; omega,by unfold v; rw [abs_le]; omega,?_,hr⟩
  intro hzero
  obtain ⟨hu,hv⟩ := noCube u v (sub_eq_zero.mp hzero)
  simp [hu,hv] at hr
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  have ht : t = 0 := by
    by_contra hne'
    have ht' := Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hd)
    have ht0 : |t| ≤ (H : ℤ) := by unfold t; rw [abs_le]; omega
    omega
  unfold u at hu
  unfold v at hv
  unfold t at ht
  apply hne
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem cover {P H X : ℕ} (hP : 2 ≤ P) (hH : H^3 ≤ 2*P) (hbox : 2*P < (H+1)^3)
    {ε : ℝ} (he : 0 < ε) (hX : ⌊2*ε*P⌋₊ ≤ X) :
    ({p : ℕ | p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard ≤ ({p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard +
      (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard + ({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard) := by
  let S : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3}
  let R : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)}
  let A : Set ℕ := {p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  let B : Set ℕ := {p : ℕ | p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  have hs : B ⊆ A ∪ (S ∪ R) := by
    rintro p ⟨hp,hpr,hmod,a,ha,hcut⟩
    by_cases hl : p ≤ P
    · exact Or.inl ⟨hl,hpr,hmod,a,ha,hcut⟩
    have : NeZero p := ⟨hpr.ne_zero⟩
    have hh : H < p := by
      by_contra! hle
      have hl2 : 2 < p := by omega
      have hpow := Nat.pow_le_pow_left hle 3
      nlinarith [show 2*p < p^3 by nlinarith]
    obtain ⟨t,u,v,ht,hu,hv,hq,hr⟩ := smallRelation hpr hh (hp.trans_lt hbox) a
    right
    by_cases hd : (p : ℤ) ∣ u^3-2*v^3
    · exact Or.inl ⟨by omega,hp,hpr,u,v,hu,hv,hq,hd⟩
    obtain ⟨hf,hb⟩ := normIdentity (t : ZMod p) u v a ha hr
    have hf0 : t^3+2*u^3+4*v^3-6*t*u*v ≠ 0 := by
      intro heq
      have hk := eliminant t u v
      rw [heq, zero_mul] at hk
      exact hq (noCube _ _ (sub_eq_zero.mp hk)).2
    refine Or.inr ⟨by omega,hp,hpr,hmod,t,u,v,ht,hu,hv,hf0,?_,hd,a.val,?_,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hf
    · by_contra! hz
      have haz : a = 0 := by
        apply ZMod.val_injective p
        rw [ZMod.val_zero]
        omega
      have heq : (2 : ZMod p) = 0 := by simpa [haz] using ha.symm
      have hx := ZMod.val_ofNat_of_lt (n := p) (a := 2) (by omega)
      rw [heq,ZMod.val_zero] at hx
      exact (by decide : (0 : ℕ) ≠ 2) hx
    · refine le_trans (Nat.le_floor (hcut.trans ?_)) hX
      have hpr' : (p : ℝ) ≤ 2*P := by exact_mod_cast hp
      linarith [mul_le_mul_of_nonneg_left hpr' he.le]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_eq_zero]
      exact hb
  have hfin : (A ∪ (S ∪ R)).Finite := (Set.finite_le_nat (2*P)).subset (by
    rintro p (h|h|h)
    · exact h.1.trans (by omega)
    · exact h.2.1
    · exact h.2.1)
  exact (Set.ncard_le_ncard hs hfin).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_union_le _ _) _))

-- Use the saving only after multiplying the estimate by log P.
theorem regularBound (h : H2) : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ P H : ℕ, N ≤ P →
    H^3 ≤ 2*P → ∃ X : ℕ, ⌊2*ε*P⌋₊ ≤ X ∧
      (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard : ℝ) * log P ≤ (P : ℝ)/512 := by
  obtain ⟨C,c,hC,hc,N,h⟩ := h
  have hpos : 0 < C := by linarith
  let ε : ℝ := 1/(2048*C)
  have he : 0 < ε := by unfold ε; positivity
  have hce : 2048*C*ε = 1 := by unfold ε; field_simp
  have hsmall : 2*ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hC he.le]
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(2*ε))
  have hs := (isLittleO_log_rpow_atTop hc).bound (show (0 : ℝ) < 2*ε by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs)
  refine ⟨ε,he,max 2 (max N (max L K)),?_⟩
  intro P H hP hH
  have hp : 1 < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hp0 : 0 < (P : ℝ) := by linarith
  have hl := log_pos hp
  let X := ⌊2*ε*P⌋₊
  have hxl : 1 ≤ X := by
    apply Nat.le_floor
    have hlt := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hL
    have hlp : (L : ℝ) ≤ P := by exact_mod_cast (show L ≤ P by omega)
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlp he.le]
  have hxf : (X : ℝ) ≤ 2*ε*P := Nat.floor_le (by positivity)
  have hxu : X ≤ P := by
    have hi : (X : ℝ) ≤ P := hxf.trans (by simpa using mul_le_mul_of_nonneg_right hsmall hp0.le)
    exact_mod_cast hi
  refine ⟨X,le_rfl,?_⟩
  have hb : log P ≤ 2*ε*(P : ℝ)^c := by
    have hh : ‖log P‖ ≤ 2*ε*‖(P : ℝ)^c‖ := hK P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,
      abs_of_pos (Real.rpow_pos_of_pos hp0 _)] at hh
  have hpow : (P : ℝ)^(1-c)*log P ≤ 2*ε*P := by
    apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp0.le (1-c))).trans
    rw [← mul_assoc, mul_comm _ (2*ε), mul_assoc, ← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_right (h P H X (by omega) hH hxl hxu) hl.le
  apply hh.trans
  rw [mul_assoc C, add_mul, div_mul_cancel₀ _ hl.ne']
  calc
    _ ≤ C * (2*ε*P + 2*ε*P) := mul_le_mul_of_nonneg_left (add_le_add hxf hpow) hpos.le
    _ = (P : ℝ)/512 := by linear_combination (P : ℝ)/512 * hce

theorem main : H1 → H2 → OMA.R_mo_474015_R1.H2 := by
  rintro ⟨N,hN⟩ hreg
  obtain ⟨ε,he,L,hL⟩ := regularBound hreg
  refine ⟨ε,he,?_⟩
  let B (P : ℕ) := ({p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard
  apply doublingDensity (B := B) (N := max 2 (max N L))
  intro P hP
  obtain ⟨H,hH,hbox⟩ := boxSize P
  obtain ⟨X,hX,hr⟩ := hL P H (by omega) hH
  have hs := hN P H (by omega) hH
  have hi : (B (2*P) : ℝ) ≤ B P +
      ((({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) + ({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard) := by
    exact_mod_cast cover (by omega : 2 ≤ P) hH hbox he hX
  have hi' := mul_le_mul_of_nonneg_right hi (Real.log_natCast_nonneg P)
  linarith only [hi',hs,hr]

end OMA.R_mo_474015_R1_H2_R1
end


-- Module Directions
section
/-!
Linear conditions from an integer family of cubic directions.
qtyan0721 with OpenAI Codex, 30 December 2026.
No estimate of exponential sums is assumed in this file.
-/
namespace DirectionalCubic

def W {R : Type*} [CommRing R] (i w v : R) :=
  w^3+6*i*w*v^2+2*(i^3-2)*v^3

def A {R : Type*} [CommRing R] (i t u v : R) :=
  i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
    i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2

def F {R : Type*} [CommRing R] (t u v : R) := t^3+2*u^3+4*v^3-6*t*u*v

theorem indexForm {R : Type*} [CommRing R] (i w v : R) :
    (2*v-i*w)^3 - 2*(w+i^2*v)^3 = -(i^3+2)*W i w v := by
  unfold W
  ring

theorem anisotropic {i w v : ℤ} (hi : 0 ≤ i) : W i w v = 0 ↔ w = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hD : i^3+2 ≠ 0 := by positivity
    have hz := indexForm i w v
    rw [h, mul_zero] at hz
    obtain ⟨h1,h2⟩ := OMA.R_mo_474015_R1_H2_R1.noCube _ _ (sub_eq_zero.mp hz)
    have hv : v = 0 := by
      apply (mul_eq_zero.mp (show (i^3+2)*v = 0 by linear_combination h1 + i*h2)).resolve_left hD
    exact ⟨by simpa [hv] using h2, hv⟩
  · rintro ⟨rfl,rfl⟩
    simp [W]

theorem axis (i j a : ℤ) :
    W i (j*a-i*a) 0 = (j-i)^3*a^3 := by unfold W; ring

theorem unCube {p : ℕ} [Fact p.Prime] (hp : p%3=2) (x : ZMod p) :
    (x^3)^(2*(p/3)+1) = x := by
  rw [← pow_mul, show 3*(2*(p/3)+1)= (p-1)*2+1 by omega, pow_succ, pow_mul]
  by_cases hx : x = 0
  · simp [hx]
  rw [ZMod.pow_card_sub_one_eq_one hx,one_pow,one_mul]

theorem slope {p : ℕ} [Fact p.Prime] (hp : p%3=2) (i : ZMod p) (hi : i^3+2 ≠ 0) :
    let r := (2 : ZMod p)^(2*(p/3)+1)
    ∀ w v : ZMod p, W i w v = 0 ↔ w = (r^2-i*r)*v := by
  intro r w v
  have hr : r^3 = 2 := by
    dsimp [r]
    rw [← pow_mul,Nat.mul_comm,pow_mul,unCube hp]
  have hir : i+r ≠ 0 := by
    intro h
    have hh : i = -r := eq_neg_of_add_eq_zero_left h
    apply hi
    rw [hh,show (-r)^3 = -(r^3) by ring,hr]
    ring
  have hlin : 2*v-i*w - r*(w+i^2*v) = -(i+r)*(w-(r^2-i*r)*v) := by
    linear_combination -v*hr
  have he := indexForm i w v
  constructor
  · intro h
    rw [h,mul_zero] at he
    have hu : 2*v-i*w = r*(w+i^2*v) := by
      have hh := congrArg (fun z : ZMod p => z^(2*(p/3)+1)) (sub_eq_zero.mp he)
      rw [unCube hp, mul_pow, unCube hp] at hh
      exact hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hlin.symm.trans (sub_eq_zero.mpr hu))).resolve_left
      (neg_ne_zero.mpr hir))
  · intro hw
    have hu : 2*v-i*w = r*(w+i^2*v) :=
      sub_eq_zero.mp (hlin.trans (by rw [hw, sub_self, mul_zero]))
    apply (mul_eq_zero.mp (show -(i^3+2)*W i w v = 0 from he.symm.trans ?_)).resolve_left
      (neg_ne_zero.mpr hi)
    rw [hu,mul_pow,hr,sub_self]

/-- Shared primes still give two independent conditions. -/
theorem sharedSurjective {K : Type*} [Field K] (i j z z' v a b : K) (hne : i ≠ j) :
    ∃! y : K × K, y.1-i*y.2-z*v = a ∧ y.1-j*y.2-z'*v = b := by
  let u := (b-a+(z'-z)*v)/(i-j)
  have hu : (i-j)*u = b-a+(z'-z)*v := mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
  refine ⟨(a+i*u+z*v,u), ⟨by dsimp; ring, by dsimp; linear_combination hu⟩, ?_⟩
  rintro ⟨t,s⟩ ⟨h1,h2⟩
  dsimp only at h1 h2
  have hs : s = u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h2 - h1 - hu
  subst s
  exact Prod.ext (by dsimp; linear_combination h1) rfl

theorem reciprocalIdentity {R : Type*} [CommRing R] (i t u v : R) :
    A i t u v * (u*(t-i*u+i^2*v)+i*v*(t-i*u)-2*v^2)
      - (t-i*u+i^2*v)^2 * F t u v =
    W i (t-i*u) v * (i*t*u-2*i*v^2-t^2+2*u*v) := by
  unfold F W A
  ring

/-- Applies over the whole CRT ring ZMod q, with no division by nonunits. -/
theorem poleEquation {R : Type*} [CommRing R] {i t u v g m b : R}
    (hw : W i (t-i*u) v = 0) (hg : IsUnit g) (hf : F t u v = g*m)
    (hb : g*b+A i t u v = 0) :
    b * (u*(t-i*u+i^2*v)+i*v*(t-i*u)-2*v^2) = -m * (t-i*u+i^2*v)^2 := by
  have he := reciprocalIdentity i t u v
  rw [hw,zero_mul,hf,eq_neg_of_add_eq_zero_right hb] at he
  apply hg.mul_right_inj.mp
  linear_combination -he

theorem poleUnit {R : Type*} [CommRing R] {b L m V : R} (hm : IsUnit m) (hv : IsUnit V)
    (h : b*L = -m * V^2) : IsUnit L ∧ ∀ z : R, L*z = 1 → b = -m * V^2 * z := by
  have hl : IsUnit (b*L) := h.symm ▸ hm.neg.mul (hv.pow 2)
  refine ⟨isUnit_of_mul_isUnit_right hl,?_⟩
  intro z hz
  rw [← h,mul_assoc,hz, mul_one]

end DirectionalCubic
end


-- Module Pencil
section
-- qtyan0721 with OpenAI Codex (GPT-6). Inspired by the variable generators
-- in Entin and ChatGPT 6.3 Astra, Hexagon 2612.04302v2, Sections 4-8.
-- We use the short directions i + cubeRoot(2) and a binary cubic on each quotient.
-- No assumption about prime distribution in the input shell is used by this reduction.
namespace OMA.R_mo_474015_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

-- For W_i the coefficient W is constant on each line in direction (i,1,0).
-- Its numerator A_i transfers the old inverse residue by the displayed identity.
set_option maxHeartbeats 2800000 in
theorem transferIdentity (i t u v : ℤ) :
    let W := (t-i*u)^3 + 6*i*(t-i*u)*v^2 + 2*(i^3-2)*v^3
    let A := i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
    W*(4*u*v^2-u^2*t-v*t^2)-A*(u^3-2*v^3) =
      (t^3+2*u^3+4*v^3-6*t*u*v) *
      (-3*i^2*u^2*v+3*i*t*u*v+i*u^3-2*i*v^3-t^2*v-t*u^2-2*u*v^2) := by
  dsimp only
  ring

set_option maxHeartbeats 2800000 in
theorem inverseTransfer {p n : ℕ} {F Q B W A y : ℤ}
    (hp : p.Prime) (hf : (p : ℤ) ∣ F) (hq : ¬(p : ℤ) ∣ Q)
    (hb : (p : ℤ) ∣ Q*n-B) (he : W*B-A*Q = F*y) :
    (p : ℤ) ∣ W*n-A := by
  have hd : (p : ℤ) ∣ Q*(W*n-A) := by
    rw [show Q*(W*n-A) = W*(Q*n-B)+F*y by linear_combination he]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hf _)
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hq

set_option maxHeartbeats 2800000 in
theorem normSize {t u v : ℤ} {P H : ℕ} (hH : H^3 ≤ 2*P)
    (ht : |t| ≤ (H : ℤ)) (hu : |u| ≤ (H : ℤ)) (hv : |v| ≤ (H : ℤ)) :
    |t^3+2*u^3+4*v^3-6*t*u*v| ≤ (26:ℤ)*P := by
  have h : (H : ℤ)^3 ≤ 2*P := by exact_mod_cast hH
  have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  have h2 := pow_le_pow_left₀ (abs_nonneg u) hu 3
  have h3 := pow_le_pow_left₀ (abs_nonneg v) hv 3
  have h4 := mul_le_mul (mul_le_mul ht hu (abs_nonneg _) (by positivity)) hv
    (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  have ha := abs_add_le (t^3+2*u^3) (4*v^3)
  have hb := abs_add_le (t^3) (2*u^3)
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℤ)<2),
    abs_of_pos (by norm_num : (0:ℤ)<4), abs_of_pos (by norm_num : (0:ℤ)<6)] at ha hb ⊢
  linarith only [h,h1,h2,h3,h4,ha,hb]

set_option maxHeartbeats 2800000 in
theorem uniqueLargePrime {P p q : ℕ} {F : ℤ} (hP : 26 ≤ P)
    (hp : p.Prime) (hp' : P < p) (hq : q.Prime) (hq' : P < q)
    (hf : F ≠ 0) (hs : |F| ≤ 26*(P:ℤ))
    (hd : (p:ℤ) ∣ F) (he : (q:ℤ) ∣ F) : p=q := by
  by_contra h
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr h
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hf)
    (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp he))
  rw [← Int.natCast_natAbs] at hs
  have hb : F.natAbs ≤ 26*P := by exact_mod_cast hs
  have hc : 26*P < p*q := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P (show 26 ≤ p by omega))
      (Nat.mul_lt_mul_of_pos_left hq' hp.pos)
  omega

-- Strictly fewer than p times the known divisor prevents a singular modulus.
set_option maxHeartbeats 2800000 in
theorem coprimeTag {P p d : ℕ} {W : ℤ}
    (hp : p.Prime) (hP : P < p) (hd : d < P)
    (h0 : W ≠ 0) (hw : (d:ℤ) ∣ W) (hsize : W.natAbs < P*d) :
    p.Coprime W.natAbs := by
  obtain ⟨k,hk⟩ := Int.natCast_dvd.mp hw
  rw [hk] at hsize ⊢
  have hpos : 0 < d*k := hk ▸ Int.natAbs_pos.mpr h0
  rw [Nat.mul_comm P] at hsize
  have hk' : k < P := Nat.lt_of_mul_lt_mul_left hsize
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) h
    omega
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos) h
    omega

set_option maxHeartbeats 2800000 in
theorem stripWitness {p n P X : ℕ} {W A : ℤ}
    (hP : P < p) (hn : n ≤ X) (hd : (p:ℤ) ∣ W*n-A) :
    ∃ b : ℤ, W ∣ (p:ℤ)*b+A ∧ (P:ℤ)*|b| ≤ |W| * X+|A| := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,⟨n,by linarith⟩,?_⟩
  have h1 := mul_le_mul_of_nonneg_right (show (P:ℤ) ≤ p by exact_mod_cast hP.le) (abs_nonneg b)
  have h2 := abs_sub (W*(n:ℤ)) A
  rw [hb,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),
    abs_of_nonneg (Int.natCast_nonneg n)] at h2
  exact h1.trans (h2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (n:ℤ) ≤ X) (abs_nonneg W)) le_rfl))

set_option maxHeartbeats 2800000 in
theorem smallMultiplier {p P : ℕ} {F : ℤ}
    (hP : P < p) (h0 : F ≠ 0) (hf : (p:ℤ) ∣ F) (hs : |F| ≤ 26*(P:ℤ)) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ 26 ∧ F = (p:ℤ)*m := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m, by intro h; simp [hm,h] at h0, ?_, hm⟩
  rw [hm,abs_mul,abs_of_nonneg (Int.natCast_nonneg p)] at hs
  have h : (P:ℤ) < p := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ (by omega : (0:ℤ) < p)
  linarith

set_option maxHeartbeats 2800000 in
theorem scaleExists (H : ℕ) (h : 1 ≤ H) :
    ∃ K : ℕ, 1 ≤ K ∧ K^160 ≤ H ∧ H < (K+1)^160 := by
  have large (m : ℕ) (hm : m ≠ 0) : H < (H+1)^m :=
    (Nat.lt_succ_self H).trans_le (Nat.le_self_pow hm (H+1))
  have hz : ∃ k : ℕ, H < (k+1)^160 := ⟨H,large 160 (by decide)⟩
  let K := Nat.find hz
  have hK : H < (K+1)^160 := Nat.find_spec hz
  have hk : K ≠ 0 := by
    intro he
    rw [he,Nat.zero_add,one_pow] at hK
    omega
  have hh := Nat.find_min hz (show K-1 < K by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
  exact ⟨K,by omega,le_of_not_gt hh,hK⟩


-- Count incidences without a factor equal to the number of directions.
set_option maxHeartbeats 2800000 in
theorem incidence {β : Type} [DecidableEq β] (T : Finset β) (I : Finset ℕ)
    (tag hit : ℕ → β → Prop) (R : Set ℕ) (f : ℕ → β)
    (hf : ∀ p ∈ R, f p ∈ T) (hinj : Set.InjOn f R)
    (hh : ∀ p ∈ R, ∀ i ∈ I, tag i (f p) → hit i (f p))
    {a b : ℝ} (hI : 0 < I.card)
    (ha : (((T.filter fun x => 100000000 * (I.filter fun i => tag i x).card < I.card).card : ℕ) : ℝ) ≤ a)
    (hb : ∀ i ∈ I, ((T.filter fun x => tag i x ∧ hit i x).card : ℝ) ≤ b) :
    (R.ncard : ℝ) ≤ a + 100000000 * b := by
  classical
  let L := T.filter fun x => 100000000 * (I.filter fun i => tag i x).card < I.card
  let G := T.filter fun x => I.card ≤ 100000000 * (I.filter fun i => tag i x).card ∧
    ∀ i ∈ I, tag i x → hit i x
  have hcard : R.ncard ≤ L.card + G.card := by
    have sub : ∀ p ∈ R, f p ∈ (↑(L ∪ G) : Set β) := by
      intro p hp
      apply mem_coe.mpr
      apply mem_union.mpr
      rcases lt_or_ge (100000000 * (I.filter fun i => tag i (f p)).card) I.card with h|h
      · exact Or.inl (mem_filter.mpr ⟨hf p hp,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hf p hp,h,hh p hp⟩)
    have h := Set.ncard_le_ncard_of_injOn f sub hinj (finite_toSet _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans (card_union_le _ _)
  have hc : (G.card : ℝ) * I.card ≤ (100000000:ℝ) * (I.card * b) := by
    calc
      _ = ∑ _x ∈ G, (I.card : ℝ) := by simp
      _ ≤ ∑ x ∈ G, (100000000:ℝ) * (∑ i ∈ I, if tag i x then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [sum_boole]
        exact_mod_cast (mem_filter.mp hx).2.1
      _ = 100000000 * ∑ i ∈ I, ∑ x ∈ G, if tag i x then (1:ℝ) else 0 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
      _ ≤ 100000000 * ∑ _i ∈ I, b := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro i hi
        rw [sum_boole]
        refine le_trans ?_ (hb i hi)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hg,ht⟩ := mem_filter.mp hx
        obtain ⟨hx',-,hu⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨hx',ht,hu i hi ht⟩
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : (G.card : ℝ) ≤ 100000000 * b := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hI : (0:ℝ) < I.card)
    linarith only [hc]
  exact (show (R.ncard : ℝ) ≤ (L.card : ℝ) + G.card by exact_mod_cast hcard).trans
    (add_le_add ha hg)


-- A purely geometric exception estimate in the whole box. The prime factors
-- r,s describe two linear congruences, not a prime value of the norm.
set_option maxHeartbeats 2800000 in
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
  2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  ((T.filter fun x => 100000000 * (I.filter fun j => tag j x).card < I.card).card : ℝ)
    ≤ C * (P : ℝ)^(1-(1/500:ℝ))

-- One direction at a time. Only small divisors of g are excluded.
-- There is no primality test on g, no unknown root, and no average over j.
set_option maxHeartbeats 2800000 in
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ P H K X : ℕ, N ≤ P → H^3 ≤ 2*P →
  2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 → 1 ≤ X → X ≤ P →
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  let F := fun (x : ℤ × ℤ × ℤ) =>
    x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2
  let A := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let t := x.1
    let u := x.2.1
    let v := x.2.2
    i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
  let hit := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ (g : ℕ) (m b : ℤ), P < g ∧ g ≤ 2*P ∧
      (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
      m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W j x).natAbs ∧
      W j x ∣ (g:ℤ)*b+A j x ∧ (P:ℤ)*|b| ≤ |W j x| * X + |A j x|
  ∀ j ∈ I, ((T.filter fun x => tag j x ∧ hit j x).card : ℝ)
    ≤ C * ((X:ℝ)/Real.log P + (P : ℝ)^(1-(1/500:ℝ)))


set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.R_mo_474015_R1_H2_R1.H2 := by
  rintro ⟨C,hC,N,hN⟩ ⟨D,hD,L,hL⟩
  refine ⟨C+100000000*D, 1/500, by linarith, by norm_num, max 26 (max N L), ?_⟩
  intro P H₀ X hP hH₀ hx hX
  have hp26 : 26 ≤ P := by omega
  obtain ⟨H,hH,hbox⟩ := OMA.R_mo_474015_R1_H2_R1.boxSize P
  have hpos : 1 ≤ H := by
    by_contra! h
    rw [show H = 0 by omega] at hbox
    norm_num at hbox
    omega
  have hle : (H₀ : ℤ) ≤ H := by
    have h : H₀ ≤ H := by
      by_contra! hh
      have := pow_le_pow_left₀ (Nat.zero_le (H+1)) (show H+1 ≤ H₀ by omega) 3
      omega
    exact_mod_cast h
  obtain ⟨K,hk,hK,hK'⟩ := scaleExists H hpos
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  let F := fun (x : ℤ × ℤ × ℤ) =>
    x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2
  let A := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let t := x.1
    let u := x.2.1
    let v := x.2.2
    i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
  let hit := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ (g : ℕ) (m b : ℤ), P < g ∧ g ≤ 2*P ∧
      (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
      m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W j x).natAbs ∧
      W j x ∣ (g:ℤ)*b+A j x ∧ (P:ℤ)*|b| ≤ |W j x| * X + |A j x|
  let R : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H₀ : ℤ) ∧ |u| ≤ (H₀ : ℤ) ∧ |v| ≤ (H₀ : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)}
  have pick : ∀ p ∈ R, ∃ x : ℤ × ℤ × ℤ, x ∈ T ∧
      F x ≠ 0 ∧ |F x| ≤ 26*(P:ℤ) ∧ (p:ℤ) ∣ F x ∧
      ∀ j ∈ I, tag j x → hit j x := by
    rintro p ⟨hp, hp2, hpr, -, t,u,v, ht,hu,hv,h0,hf,hq,n,-,hn,hb⟩
    have hs := normSize hH₀ ht hu hv
    have hB : (t,u,v) ∈ T := by
      exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (ht.trans hle)),
        mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (hu.trans hle)),
          mem_Icc.mpr (abs_le.mp (hv.trans hle))⟩⟩
    refine ⟨(t,u,v),hB,h0,hs,hf,?_⟩
    rintro j _ ⟨r,s,-,-,-,-,-,-,-,-,hrs,hw,hd,hsz⟩
    have hinv : (p:ℤ) ∣ W j (t,u,v)*n-A j (t,u,v) :=
      inverseTransfer hpr hf hq hb (transferIdentity (j:ℤ) t u v)
    obtain ⟨b, hdiv,hbnd⟩ := stripWitness hp hn hinv
    obtain ⟨m,hm0,hm,he⟩ := smallMultiplier hp h0 hf hs
    refine ⟨p,m,b,hp,hp2,?_,hm0,hm,he,coprimeTag hpr hp hrs hw hd hsz,hdiv,hbnd⟩
    intro d h2 h200 hdp
    have hdP := (Nat.le_self_pow (show (200:ℕ) ≠ 0 by decide) d).trans h200
    rcases hpr.eq_one_or_self_of_dvd d hdp with he'|he' <;> omega
  choose! f h using pick
  have inj : Set.InjOn f R := by
    intro p hp q hq he
    have hh := (h q hq).2.2.2.1
    rw [← he] at hh
    exact uniqueLargePrime hp26 hp.2.2.1 hp.1 hq.2.2.1 hq.1 (h p hp).2.1
      (h p hp).2.2.1 (h p hp).2.2.2.1 hh
  have hi : 0 < I.card := by
    unfold I
    rw [Nat.card_Ioc]
    omega
  have hbound := incidence T I tag hit R f (fun p hp => (h p hp).1) inj
    (fun p hp => (h p hp).2.2.2.2) hi
    (hN P H K (by omega) hH hbox hk hK hK')
    (hL P H K X (by omega) hH hbox hk hK hK' hx hX)
  have hn : (0:ℝ) ≤ (X:ℝ)/Real.log P :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  refine hbound.trans ?_
  linarith only [mul_nonneg (show 0 ≤ C by linarith) hn]

end OMA.R_mo_474015_R1_H2_R1_H2_R1
end


-- Module Variance
section
/- A finite form of the thin set lemma for the cubic directions.
   qtyan0721, with OpenAI Codex.  The pair bound is one-sided. -/
namespace CubicVariance
open Finset
open scoped Classical
variable {α β : Type*}

theorem thin (T : Finset α) (I : Finset β) (hI : 0 < I.card)
    (M : β → α → ℝ) (tag : β → α → Prop) (μ : ℝ) (hm : 1/40000 ≤ μ) (hm' : μ ≤ 1)
    (bounded : ∀ i ∈ I, ∀ x ∈ T, 0 ≤ M i x ∧ M i x ≤ 16)
    (supp : ∀ i ∈ I, ∀ x ∈ T, ¬tag i x → M i x = 0)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ x ∈ T, (M i x - μ)*(M j x - μ) ≤ (T.card:ℝ) / I.card) :
    (I.card:ℝ) * (T.filter (fun x => 100000000*(I.filter (fun i => tag i x)).card < I.card)).card
      ≤ 257 * 50000^2 * T.card := by
  let C := fun i x => M i x - μ
  let E := T.filter (fun x => 100000000*(I.filter (fun i => tag i x)).card < I.card)
  have hk : 0 < (I.card:ℝ) := by exact_mod_cast hI
  have hdiv : (I.card:ℝ) * ((T.card:ℝ) / I.card) = T.card := by field_simp
  have hpair : ∀ i ∈ I, ∀ j ∈ I,
      ∑ x ∈ T, C i x * C j x ≤
        (if i = j then (256:ℝ)*T.card else 0) + (T.card:ℝ)/I.card := by
    intro i hi j hj
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _x ∈ T, (256:ℝ) := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hl, hr⟩ := bounded i hi x hx
          dsimp [C]
          nlinarith [mul_nonneg (show 0 ≤ 16-(M i x - μ) by linarith)
            (show 0 ≤ 16+(M i x - μ) by linarith)]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_comm]
          exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add]
      exact cross i hi j hj h
  have hu : ∑ x ∈ T, (∑ i ∈ I, C i x)^2 ≤ I.card * (257 * (T.card:ℝ)) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ T, C i x * C j x := by
        simp_rw [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ ≤ ∑ i ∈ I, ∑ j ∈ I,
          ((if i = j then (256:ℝ)*T.card else 0) + (T.card:ℝ)/I.card) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j hj => hpair i hi j hj))
      _ = ∑ _i ∈ I, (257 * (T.card:ℝ)) := by
        apply sum_congr rfl
        intro i hi
        simp [sum_add_distrib,hi,hdiv]
        linarith
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hlow : ∀ x ∈ E, ((I.card:ℝ)/50000)^2 ≤ (∑ i ∈ I, C i x)^2 := by
    intro x hx
    obtain ⟨hx, ht⟩ := mem_filter.mp hx
    have ht' : 100000000 * ((I.filter (fun i => tag i x)).card:ℝ) < I.card := by
      exact_mod_cast ht
    have hs : ∑ i ∈ I, M i x ≤ (I.filter (fun i => tag i x)).card * (16:ℝ) := by
      calc
        _ ≤ ∑ i ∈ I, (if tag i x then (16:ℝ) else 0) := by
          apply sum_le_sum
          intro i hi
          split
          · exact (bounded i hi x hx).2
          · rename_i h
            exact (supp i hi x hx h).le
        _ = _ := by rw [← sum_filter, sum_const,nsmul_eq_mul]
    have hd : ∑ i ∈ I, C i x ≤ -(I.card:ℝ)/50000 := by
      dsimp [C]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hm hk.le]
    nlinarith [sq_nonneg ((∑ i ∈ I, C i x) + (I.card:ℝ)/50000),
      mul_le_mul_of_nonneg_right hd hk.le]
  have hmain : (E.card:ℝ)*((I.card:ℝ)/50000)^2 ≤ I.card * (257 * (T.card:ℝ)) := by
    calc
      _ = ∑ _x ∈ E, ((I.card:ℝ)/50000)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (∑ i ∈ I, C i x)^2 := sum_le_sum hlow
      _ ≤ ∑ x ∈ T, (∑ i ∈ I, C i x)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hu
  change (I.card:ℝ) * E.card ≤ _
  apply le_of_mul_le_mul_left _ hk
  linarith only [hmain]

end CubicVariance
end


-- Module Moments
section
/-! For the first geometric hypothesis it suffices to count, in the full box,
a single divisor condition from below and a pair from above.
One can even cap multiplicities and avoid heights below the asymptotic range.
qtyan0721, with OpenAI Codex, 30 December 2026. -/
namespace DirectionalCount
open Finset
open scoped Classical
open OMA.R_mo_474015_R1_H2_R1_H2_R1

abbrev Pt := ℤ × ℤ × ℤ

set_option maxHeartbeats 2800000 in
noncomputable def box (H : ℕ) :=
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  B ×ˢ B ×ˢ B

set_option maxHeartbeats 2800000 in
def W (j : ℕ) (x : Pt) :=
  let i : ℤ := j
  let w := x.1-i*x.2.1
  w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3

set_option maxHeartbeats 2800000 in
def pass (P H j : ℕ) (x : Pt) (r s : ℕ) : Prop :=
  r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
    H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
    r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)

set_option maxHeartbeats 2800000 in
def tag (P H j : ℕ) (x : Pt) := ∃ r s : ℕ, pass P H j x r s

set_option maxHeartbeats 2800000 in
noncomputable def mult (P H j : ℕ) (x : Pt) : ℝ :=
  ↑(min 16 (((range P) ×ˢ (range P)).filter (fun z => pass P H j x z.1 z.2)).card)

set_option maxHeartbeats 2800000 in
theorem support (P H j : ℕ) (x : Pt) (h : ¬tag P H j x) : mult P H j x = 0 := by
  have he : (((range P) ×ˢ (range P)).filter (fun z => pass P H j x z.1 z.2)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact h ⟨z.1,z.2,(mem_filter.mp hz).2⟩
  unfold mult
  rw [he]
  simp

set_option maxHeartbeats 2800000 in
theorem box_bound (H P : ℕ) (h : 1 ≤ H) (h' : H^3 ≤ 2*P) :
    (box H).card ≤ 54 * P := by
  have hc : (Icc (-(H:ℤ)) (H:ℤ)).card ≤ 3*H := by
    rw [Int.card_Icc]
    omega
  unfold box
  simp only [card_product]
  calc
    _ ≤ 3*H * (3*H * (3*H)) := Nat.mul_le_mul hc (Nat.mul_le_mul hc hc)
    _ = 27*H^3 := by ring
    _ ≤ _ := by omega

set_option maxHeartbeats 2800000 in
theorem scale (P H K : ℕ) (hp : 2*P < (H+1)^3) (hk : 1 ≤ K)
    (hb : H < (K+1)^160) :
    (P:ℝ)^(1/500:ℝ) ≤ 2*K := by
  have hn : P ≤ (2*K)^500 := by
    calc
      _ ≤ (H+1)^3 := by omega
      _ ≤ ((K+1)^160)^3 := Nat.pow_le_pow_left hb 3
      _ = (K+1)^480 := by rw [← pow_mul]
      _ ≤ (2*K)^480 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : (P:ℝ) ≤ (2*(K:ℝ))^500 := by exact_mod_cast hn
  apply (Real.rpow_le_rpow (Nat.cast_nonneg P) hr (by norm_num : (0:ℝ) ≤ 1/500)).trans
  have hx := Real.pow_rpow_inv_natCast (x := 2*(K:ℝ)) (by positivity) (n:=500) (by decide)
  norm_num only [Nat.cast_ofNat] at hx
  exact hx.le

set_option maxHeartbeats 2800000 in
def LatticeMoments : Prop :=
  ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
  2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
  let T := box H
  let I := Finset.Ioc K (2*K)
  let v := (T.card:ℝ)
  let M := mult P H
  ∃ μ : ℝ, 1/40000 ≤ μ ∧ μ ≤ 1 ∧
    (∀ i ∈ I, μ*v - (v / K) / 4 ≤ ∑ x ∈ T, M i x) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ x ∈ T, M i x * M j x ≤ μ^2*v + (v / K) / 2)

set_option maxHeartbeats 2800000 in
theorem centered {T : Finset Pt} {f g : Pt → ℝ} {μ b : ℝ}
    (hμ : 0 ≤ μ) (h1 : μ ≤ 1) (hb : 0 ≤ b)
    (hf : μ*T.card - b/4 ≤ ∑ x ∈ T, f x)
    (hg : μ*T.card - b/4 ≤ ∑ x ∈ T, g x)
    (hfg : ∑ x ∈ T, f x*g x ≤ μ^2*T.card + b/2) :
    ∑ x ∈ T, (f x-μ)*(g x-μ) ≤ b := by
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum]
  rw [sum_const,nsmul_eq_mul]
  linarith only [hfg,mul_le_mul_of_nonneg_left hf hμ,
    mul_le_mul_of_nonneg_left hg hμ,mul_le_mul_of_nonneg_right h1 hb]

set_option maxHeartbeats 2800000 in
theorem geometric (hm : LatticeMoments) : H1 := by
  obtain ⟨N,hm⟩ := hm
  refine ⟨257 * 50000^2 * 54 * 2, by norm_num, N+1, ?_⟩
  intro P H K hN hH hp hk ha hb
  let T := box H
  let I := Finset.Ioc K (2*K)
  have hI : I.card = K := by unfold I; rw [Nat.card_Ioc]; omega
  have hi : 0 < I.card := by omega
  obtain ⟨μ,hμ,h1,hs,hd⟩ := hm P H K (by omega) hH hp hk ha hb
  have hμ' : 0 ≤ μ := by linarith only [hμ]
  have hv := CubicVariance.thin T I hi (mult P H) (tag P H) μ hμ h1
    (fun i _ x _ => by
      unfold mult
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast (min_le_left 16 _)⟩)
    (fun i _ x _ => support P H i x)
    (fun i hi j hj hne => by
      rw [hI]
      exact centered hμ' h1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hs i hi) (hs j hj) (hd i hi j hj hne))
  rw [hI] at hv
  have hP : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsmall : 1 ≤ H := le_trans (Nat.one_le_pow _ _ hk) ha
  have hc : (T.card:ℝ) ≤ 54*P := by exact_mod_cast box_bound H P hsmall hH
  have he : (P:ℝ) = (P:ℝ)^(1/500:ℝ) * (P:ℝ)^(1-(1/500:ℝ)) := by
    rw [← Real.rpow_add hP,add_sub_cancel, Real.rpow_one]
  have hu : (P:ℝ) ≤ 2*K * (P:ℝ)^(1-(1/500:ℝ)) :=
    he.le.trans (mul_le_mul_of_nonneg_right (scale P H K hp hk hb) (Real.rpow_nonneg hP.le _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by exact_mod_cast hk)
  change (K:ℝ) * (T.filter (fun x => 100000000*(I.filter (fun j => tag P H j x)).card < I.card)).card ≤ _
  rw [hI]
  linarith only [hv,hc,hu]

end DirectionalCount
end


-- Module Params
section
/- Geometry of the actual cubic pencil. All thresholds are existential. -/
namespace ShortPencil
open Finset BoxImage PrimeBands
open scoped Classical
noncomputable section
abbrev IX := ℕ × ℕ
abbrev W := DirectionalCount.W
abbrev Dirs (K : ℕ) := Ioc K (2*K)
structure Data (P H K : ℕ) (U V : Finset ℕ) : Prop where
  pool : Pool H U V
  large : (2^200)^3 ≤ K
  lo : K^160 ≤ H
  hi : H < (K+1)^160
  top : H^3 ≤ 2*P

variable {P H K : ℕ} {U V : Finset ℕ}

set_option maxHeartbeats 2800000 in
theorem Data.positive (d : Data P H K U V) : 1 ≤ K := le_trans (by decide) d.large

set_option maxHeartbeats 2800000 in
theorem Data.positiveH (d : Data P H K U V) : 1 ≤ H :=
  le_trans (Nat.one_le_pow _ _ d.positive) d.lo

set_option maxHeartbeats 2800000 in
theorem Data.high (d : Data P H K U V) : H ≤ (2*K)^160 :=
  d.hi.le.trans (Nat.pow_le_pow_left (by have := d.positive; omega) _)

set_option maxHeartbeats 2800000 in
theorem Data.bigPrime (d : Data P H K U V) {r : ℕ} (h : r ∈ U ∨ r ∈ V) :
    r.Prime ∧ r%3=2 ∧ K^100 < r := by
  have h1 : good r ∧ H^72 < r^100 := by
    rcases h with hr|hr
    · exact ⟨(d.pool.1 r hr).1,(d.pool.1 r hr).2.1⟩
    · exact ⟨(d.pool.2.1 r hr).1,lt_of_le_of_lt
        (Nat.pow_le_pow_right d.positiveH (by decide : 72 ≤ 73)) (d.pool.2.1 r hr).2.1⟩
  refine ⟨h1.1.1,h1.1.2,?_⟩
  by_contra! hh
  apply not_lt_of_ge _ h1.2
  calc
    r^100 ≤ (K^100)^100 := Nat.pow_le_pow_left hh _
    _ ≤ (K^160)^72 := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right d.positive (by decide)
    _ ≤ H^72 := Nat.pow_le_pow_left d.lo _

set_option maxHeartbeats 2800000 in
theorem Data.sep (d : Data P H K U V) {r s : ℕ} (hr : r ∈ U) (hs : s ∈ V) :
    r < s := by
  by_contra! h
  exact (d.pool.2.1 s hs).2.1.not_ge ((Nat.pow_le_pow_left h 100).trans (d.pool.1 r hr).2.2)

set_option maxHeartbeats 2800000 in
theorem Data.leftP (d : Data P H K U V) {r s : ℕ} (hr : r ∈ U) (hs : s ∈ V) :
    r*s < P := by
  have hm : r*s ≤ H^2 := by
    by_contra! h
    apply not_lt_of_ge _ (Nat.pow_lt_pow_left h (by decide : (100:ℕ) ≠ 0))
    rw [mul_pow,←pow_mul]
    exact (Nat.mul_le_mul (d.pool.1 r hr).2.2 (d.pool.2.1 s hs).2.2).trans
      (by rw [←pow_add]; exact Nat.pow_le_pow_right d.positiveH (by decide))
  have h3 : 3 ≤ H := le_trans (by decide : 3 ≤ (2^200)^3)
    (d.large.trans ((Nat.le_self_pow (by decide : (160:ℕ)≠0) K).trans d.lo))
  apply lt_of_le_of_lt hm
  have : 2*H^2 < H^3 := by
    rw [show H^3 = H*H^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right h3 (by have := d.positiveH; positivity)
  have := d.top
  omega

set_option maxHeartbeats 2800000 in
theorem sizeRange (T : Finset ℕ) (b : ℕ)
    (h : ∀ t ∈ T, 0 < t ∧ t^100 ≤ b) : T.card^100 ≤ b := by
  by_cases ht : T.Nonempty
  · let m := T.max' ht
    have hc : T.card ≤ m := by
      have hs : T ⊆ Ioc 0 m := fun t hh => mem_Ioc.mpr ⟨(h _ hh).1,le_max' T _ hh⟩
      simpa using card_le_card hs
    exact (Nat.pow_le_pow_left hc _).trans (h m (max'_mem _ ht)).2
  · simp [not_nonempty_iff_eq_empty.mp ht]

set_option maxHeartbeats 2800000 in
theorem Data.size (d : Data P H K U V) : (U ×ˢ V).card^2 ≤ (smallR K)^3 := by
  have ha := sizeRange U (H^73) (fun t ht => ⟨(d.pool.1 t ht).1.1.pos,(d.pool.1 t ht).2.2⟩)
  have hb := sizeRange V (H^74) (fun t ht => ⟨(d.pool.2.1 t ht).1.1.pos,(d.pool.2.1 t ht).2.2⟩)
  have hp := d.positive
  by_contra! h
  have ht := Nat.pow_lt_pow_left h (by decide : (100:ℕ)≠0)
  rw [card_product,←pow_mul (U.card*V.card),show 2*100=100*2 by decide,pow_mul (U.card*V.card) 100 2,
    mul_pow] at ht
  apply not_lt_of_ge _ ht
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 2).trans
  rw [←pow_add,←pow_mul]
  apply (Nat.pow_le_pow_left d.high _).trans
  unfold smallR
  rw [←pow_mul,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

set_option maxHeartbeats 2800000 in
theorem sizeW {i : ℕ} {x : Pt} (hk : 1 ≤ K) (hi : i ∈ Dirs K) (hx : x ∈ B H) :
    (W i x).natAbs ≤ 1000*K^3*H^3 := by
  let w := x.1-(i:ℤ)*x.2.1
  have hi' : (i:ℤ) ≤ 2*K := by exact_mod_cast (mem_Ioc.mp hi).2
  have hk' : (1:ℤ) ≤ K := by exact_mod_cast hk
  have ht := abs_le.mpr (inside.mp hx).1
  have hu := abs_le.mpr (inside.mp hx).2.1
  have hv := abs_le.mpr (inside.mp hx).2.2
  have hw : |w| ≤ 3*K*(H:ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hh : (H:ℤ) ≤ K*(H:ℤ) := by nlinarith [Int.natCast_nonneg H]
    linarith [mul_le_mul hi' hu (abs_nonneg _) (by positivity)]
  have hi3 : |(i:ℤ)^3-2| ≤ 10*(K:ℤ)^3 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ i^3),abs_of_pos (by norm_num : (0:ℤ) < 2)]
    linarith [pow_le_pow_left₀ (Int.natCast_nonneg _) hi' 3,
      pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) hk' 3]
  have hK3 : (K:ℤ)^2 ≤ (K:ℤ)^3 := pow_le_pow_right₀ hk' (by decide)
  have hn : |W i x| ≤ 1000*(K:ℤ)^3*(H:ℤ)^3 := by
    change |w^3+6*(i:ℤ)*w*x.2.2^2+2*((i:ℤ)^3-2)*x.2.2^3| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_pow,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<6),
       abs_of_nonneg (Int.natCast_nonneg _),abs_pow,abs_mul,abs_mul,
       abs_of_pos (by norm_num : (0:ℤ)<2),abs_pow]
    have hv2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hv3 := pow_le_pow_left₀ (abs_nonneg _) hv 3
    have ha := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℤ)≤6))
      hw (abs_nonneg _) (by positivity)) hv2 (by positivity) (by positivity)
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0:ℤ)≤2))
      hv3 (by positivity) (by positivity)
    linarith only [ha,hb,pow_le_pow_left₀ (abs_nonneg _) hw 3,
      mul_le_mul_of_nonneg_right hK3 (by positivity : (0:ℤ) ≤ (H:ℤ)^3),
      show 0 ≤ (K:ℤ)^3*(H:ℤ)^3 by positivity]
  rw [← Int.natCast_natAbs] at hn
  exact_mod_cast hn

set_option maxHeartbeats 2800000 in
theorem Data.shorten (d : Data P H K U V) {i : ℕ} {x : Pt}
    (hi : i ∈ Dirs K) (hx : x ∈ B H) : (W i x).natAbs < (K^100)^5 := by
  have hp := d.positive
  have hl : 1000*(2^160)^3 ≤ K := le_trans (by decide) d.large
  refine lt_of_le_of_lt ((sizeW hp hi hx).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.high 3))) ?_
  calc
    _ = (1000*(2^160)^3)*K^483 := by rw [mul_pow]; ring
    _ ≤ K*K^483 := Nat.mul_le_mul_right _ hl
    _ < _ := by
      rw [←pow_mul,show K*K^483 = K^484 by ring]
      exact Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide) d.large) (by decide)

set_option maxHeartbeats 2800000 in
theorem Data.tiny (d : Data P H K U V) {i : ℕ} {x : Pt} {r s : ℕ}
    (hi : i ∈ Dirs K) (hx : x ∈ B H) (hr : r ∈ U) (hs : s ∈ V) :
    (W i x).natAbs < P*(r*s) := by
  have hp : 0 < P := by have h0 := Nat.one_le_pow 3 H d.positiveH; have := d.top; omega
  have hk : 2000 < K := lt_of_lt_of_le (by decide) d.large
  have ht : 2000*K^3 < r := by
    apply lt_trans _ (d.bigPrime (Or.inl hr)).2.2
    calc
      _ < K*K^3 := Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ = K^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hs' := (d.pool.2.1 s hs).1.1.pos
  apply lt_of_le_of_lt ((sizeW d.positive hi hx).trans (Nat.mul_le_mul_left _ d.top))
  rw [show 1000*K^3*(2*P) = P*(2000*K^3) by ring]
  exact Nat.mul_lt_mul_of_pos_left (ht.trans_le (Nat.le_mul_of_pos_right r hs')) hp

end
end ShortPencil
end


-- Module Width
section
namespace CosRoute
open BoxImage Finset
open scoped Classical
noncomputable section
abbrev A (i : ℕ) (x : Pt) := DirectionalCubic.A (i:ℤ) x.1 x.2.1 x.2.2
abbrev F (x : Pt) := DirectionalCubic.F x.1 x.2.1 x.2.2
abbrev W := DirectionalCount.W
abbrev tag := DirectionalCount.tag
variable {P H K i : ℕ} {x : Pt}

set_option maxHeartbeats 2800000 in
theorem sizeA (hk : 1 ≤ K) (hi : i ∈ ShortPencil.Dirs K) (hx : x ∈ B H) :
    |A i x| ≤ 120*(K:ℤ)^3*H^3 := by
  have hi' : |(i:ℤ)| ≤ 2*K := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (mem_Ioc.mp hi).2
  have hk' : (1:ℤ) ≤ K := by exact_mod_cast hk
  have ht := abs_le.mpr (inside.mp hx).1
  have hu := abs_le.mpr (inside.mp hx).2.1
  have hv := abs_le.mpr (inside.mp hx).2.2
  let t := x.1
  let u := x.2.1
  let v := x.2.2
  have h1 : |t^2*v+t*u^2-4*u*v^2| ≤ 6*(H:ℤ)^3 := by
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul, abs_pow, show |(4:ℤ)|=4 by decide]
    calc
      _ ≤ (H:ℤ)^2*H+H*(H:ℤ)^2+4*H*(H:ℤ)^2 := by unfold t u v; gcongr
      _ = _ := by ring
  have h2 : |-3*t^2*u+6*u^2*v| ≤ 9*(H:ℤ)^3 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow,show |(-3:ℤ)|=3 by decide,show |(6:ℤ)|=6 by decide]
    calc
      _ ≤ 3*(H:ℤ)^2*H+6*(H:ℤ)^2*H := by unfold t u v; gcongr
      _ = _ := by ring
  have h3 : |2*t^3-2*u^3-4*v^3| ≤ 8*(H:ℤ)^3 := by
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    simp only [abs_mul,abs_pow,show |(2:ℤ)|=2 by decide,show |(4:ℤ)|=4 by decide]
    calc
      _ ≤ 2*(H:ℤ)^3+2*(H:ℤ)^3+4*(H:ℤ)^3 := by unfold t u v; gcongr
      _ = _ := by ring
  have h4 : |-4*t^2*v+2*t*u^2+4*u*v^2| ≤ 10*(H:ℤ)^3 := by
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul,abs_pow,show |(2:ℤ)|=2 by decide,show |(4:ℤ)|=4 by decide,
      show |(-4:ℤ)|=4 by decide]
    calc
      _ ≤ 4*(H:ℤ)^2*H+2*H*(H:ℤ)^2+4*H*(H:ℤ)^2 := by unfold t u v; gcongr
      _ = _ := by ring
  have he : A i x = (i:ℤ)^3*(t^2*v+t*u^2-4*u*v^2)+(i:ℤ)^2*(-3*t^2*u+6*u^2*v)
      +i*(2*t^3-2*u^3-4*v^3)+(-4*t^2*v+2*t*u^2+4*u*v^2) := by
    unfold A DirectionalCubic.A t u v
    ring
  rw [he]
  have hmain := abs_add_le ((i:ℤ)^3*(t^2*v+t*u^2-4*u*v^2)+(i:ℤ)^2*(-3*t^2*u+6*u^2*v)
      +i*(2*t^3-2*u^3-4*v^3)) (-4*t^2*v+2*t*u^2+4*u*v^2)
  apply hmain.trans
  apply (add_le_add (abs_add_le _ _) h4).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  rw [abs_mul,abs_pow,abs_mul,abs_pow,abs_mul (i:ℤ)]
  calc
    _ ≤ (2*(K:ℤ))^3*(6*H^3)+(2*(K:ℤ))^2*(9*H^3)+2*(K:ℤ)*(8*H^3)+10*H^3 := by gcongr
    _ ≤ _ := by
      have h5 : (0:ℤ) ≤ (H:ℤ)^3 := by positivity
      have h6 : (1:ℤ) ≤ (K:ℤ)^3 := one_le_pow₀ hk'
      have h7 : (K:ℤ)^2 ≤ (K:ℤ)^3 := pow_le_pow_right₀ hk' (by decide)
      have h8 : (K:ℤ) ≤ (K:ℤ)^3 := by simpa using pow_le_pow_right₀ hk' (show 1 ≤ 3 by decide)
      linarith only [mul_le_mul_of_nonneg_right h7 h5, mul_le_mul_of_nonneg_right h8 h5,
        mul_le_mul_of_nonneg_right h6 h5,h5]

set_option maxHeartbeats 2800000 in
theorem width (hk : 240 ≤ K) (hi : i ∈ ShortPencil.Dirs K) (hx : x ∈ B H)
    (ht : H^3 ≤ 2*P) (ha : K^160 ≤ H) (hg : tag P H i x) :
    W i x ≠ 0 ∧ |A i x| * (K:ℤ) ≤ |W i x| * P := by
  obtain ⟨r,s,_,_,hs,_,hr,_,_,_,_,hn,hw,_⟩ := hg
  have hk' : 1 ≤ K := by omega
  have hh : K^100 < r := by
    by_contra! h
    apply not_lt_of_ge _ hr
    calc
      r^100 ≤ (K^100)^100 := Nat.pow_le_pow_left h _
      _ ≤ (K^160)^72 := by rw [←pow_mul,←pow_mul]; exact Nat.pow_le_pow_right hk' (by decide)
      _ ≤ H^72 := Nat.pow_le_pow_left ha _
  have hdiv : ((r*s:ℕ):ℤ) ≤ |W i x| :=
    Int.le_of_dvd (abs_pos.mpr hn) (by
      rcases le_total 0 (W i x) with h|h
      · rw [abs_of_nonneg h]; exact hw
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr hw)
  have hcmp : 240*K^4 ≤ r*s := by
    calc
      _ ≤ K*K^4 := Nat.mul_le_mul_right _ hk
      _ = K^5 := by ring
      _ ≤ K^100 := Nat.pow_le_pow_right hk' (by decide)
      _ ≤ r*s := hh.le.trans (Nat.le_mul_of_pos_right r hs.pos)
  have hcmp' : 240*(K:ℤ)^4 ≤ |W i x| :=
    le_trans (by exact_mod_cast hcmp) hdiv
  have ht' : (H:ℤ)^3 ≤ 2*P := by exact_mod_cast ht
  refine ⟨hn,(mul_le_mul_of_nonneg_right (sizeA hk' hi hx) (Int.natCast_nonneg _)).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hcmp' (Int.natCast_nonneg P),
    mul_le_mul_of_nonneg_left ht' (by positivity : (0:ℤ) ≤ (K:ℤ)^4)]

end
end CosRoute
end


-- Module Osc
section
namespace CosRoute
open BoxImage Finset Real
open scoped Classical
noncomputable section
variable {P H K i : ℕ} {x : Pt}

set_option maxHeartbeats 2800000 in
def admissible (P i : ℕ) (x : Pt) (b : ℤ) : Prop :=
  ∃ (g : ℕ) (m : ℤ), P < g ∧ g ≤ 2*P ∧
  (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
  m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W i x).natAbs ∧
  W i x ∣ (g:ℤ)*b+A i x

set_option maxHeartbeats 2800000 in
def small (P i X : ℕ) (x : Pt) : Prop :=
  ∃ (g : ℕ) (m b : ℤ), P < g ∧ g ≤ 2*P ∧
  (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
  m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W i x).natAbs ∧
  W i x ∣ (g:ℤ)*b+A i x ∧ (P:ℤ)*|b| ≤ |W i x| * X + |A i x|

set_option maxHeartbeats 2800000 in
def Cover (P H i : ℕ) (w f : Pt → ℝ) : Prop :=
  ∀ x ∈ B H, tag P H i x → ∀ b : ℤ, admissible P i x b →
    1 ≤ w x ∧ |f x| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)|

set_option maxHeartbeats 2800000 in
/-- The weights and angles are chosen once, before any X is specified. -/
def MomentBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
    2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
    ∀ i ∈ ShortPencil.Dirs K, ∃ w f : Pt → ℝ, Cover P H i w f ∧
      CosWindow.Upper (B H) w f K (C*P / log P) (C * (P:ℝ)^(1-1/500:ℝ))

set_option maxHeartbeats 2800000 in
theorem near {w f : Pt → ℝ} (hu : Cover P H i w f)
    (hp : 0 < P) (hk : 240 ≤ K) (hi : i ∈ ShortPencil.Dirs K) (hx : x ∈ B H)
    (ht : H^3 ≤ 2*P) (ha : K^160 ≤ H) {X : ℕ} (hc : tag P H i x ∧ small P i X x) :
    1 ≤ w x ∧ |f x| ≤ 8*((X:ℝ)/P+1/(K:ℝ)) := by
  obtain ⟨hg,g,m,b,hl,hr,hd,hm,hm',hf,hco,hb,hs⟩ := hc
  obtain ⟨h1,h2⟩ := hu x hx hg b ⟨g,m,hl,hr,hd,hm,hm',hf,hco,hb⟩
  obtain ⟨hn,ha'⟩ := width hk hi hx ht ha hg
  have he : |(A i x:ℝ)| * K ≤ |(W i x:ℝ)| * P := by exact_mod_cast ha'
  have hs' : (P:ℝ)*|(b:ℝ)| ≤ |(W i x:ℝ)| * X+|(A i x:ℝ)| := by exact_mod_cast hs
  have hw : 0 < |(W i x:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp' : 0 < (P:ℝ) := by positivity
  refine ⟨h1,?_⟩
  field_simp
  apply le_of_mul_le_mul_right _ hw
  linarith only [mul_le_mul_of_nonneg_right hs' hk'.le,he,
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hp'.le hk'.le)]

set_option maxHeartbeats 2800000 in
theorem logLow (hp : 2 ≤ P) : 1/2 ≤ log (P:ℝ) := by
  have hh : (2:ℝ) ≤ P := by exact_mod_cast hp
  have ht : (P:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  have h := Real.log_le_sub_one_of_pos (show 0 < (P:ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  linarith

set_option maxHeartbeats 2800000 in
theorem cost {C : ℝ} (hc : 1 ≤ C) {X : ℕ} (hp : 2 ≤ P) (hk : 1 ≤ K)
    (h : 2*P < (H+1)^3) (hb : H < (K+1)^160) :
    16*((X:ℝ)/P+1/(K:ℝ))*(C*P/log P)+2*(C*(P:ℝ)^(1-1/500:ℝ)) ≤
    66*C*((X:ℝ)/log P+(P:ℝ)^(1-1/500:ℝ)) := by
  have hc' : 0 < C := by linarith
  have hp' : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hl := logLow hp
  have hl' : 0 < log P := by linarith
  let Z := (P:ℝ)^(1-1/500:ℝ)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have he : (P:ℝ) = (P:ℝ)^(1/500:ℝ) * Z := by
    unfold Z
    rw [← Real.rpow_add hp',add_sub_cancel,Real.rpow_one]
  have hu := he.le.trans (mul_le_mul_of_nonneg_right (DirectionalCount.scale P H K h hk hb) hz)
  have ht : (P:ℝ) / K / log P ≤ 4 * Z := by
    apply (div_le_iff₀ hl').mpr
    apply (div_le_iff₀ hk').mpr
    linarith only [hu,mul_le_mul_of_nonneg_right hl (mul_nonneg hz hk'.le)]
  have heq : 16*((X:ℝ)/P+1/(K:ℝ))*(C*P/log P) =
      16*C*((X:ℝ)/log P+(P:ℝ)/K/log P) := by field_simp
  rw [heq]
  change 16*C*((X:ℝ)/log P+(P:ℝ)/K/log P)+2*(C*Z) ≤ 66*C*((X:ℝ)/log P+Z)
  linarith only [mul_le_mul_of_nonneg_left ht hc'.le,mul_nonneg hc'.le (div_nonneg (Nat.cast_nonneg X) hl'.le)]

set_option maxHeartbeats 2800000 in
theorem sieveFromCos (h : MomentBound) : OMA.R_mo_474015_R1_H2_R1_H2_R1.H2 := by
  obtain ⟨C,hc,N,h⟩ := h
  let Q : ℕ := 240^160
  refine ⟨66*C, by linarith, max N (Q^3+2),?_⟩
  intro P H K X hP ht hp hk ha hb hx hX
  dsimp only
  intro i hi
  have hp' : 2 ≤ P := by omega
  have hq : Q ≤ H := by
    by_contra! hh
    have hu := Nat.pow_le_pow_left hh 3
    change (H+1)^3 ≤ Q^3 at hu
    omega
  have hk' : 240 ≤ K := by
    by_contra! hh
    exact hb.not_ge ((Nat.pow_le_pow_left hh 160).trans hq)
  obtain ⟨w,f,hu,hw⟩ := h P H K (by omega) ht hp hk ha hb i hi
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast hk
  have hnn : 0 ≤ (X:ℝ)/P := div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg P)
  have hδ : 0 < (X:ℝ)/P+1/(K:ℝ) := add_pos_of_nonneg_of_pos hnn (one_div_pos.mpr hk0)
  have hK : 1 ≤ (K:ℝ)*((X:ℝ)/P+1/(K:ℝ)) := by
    rw [mul_add,mul_one_div,div_self hk0.ne']
    exact le_add_of_nonneg_left (mul_nonneg hk0.le hnn)
  exact (CosWindow.count hw hδ hK (fun x => tag P H i x ∧ small P i X x)
    (fun _ hx' h' => near hu (by omega) hk' hi hx' ht ha h')).trans (cost hc hp' hk hp hb)

end
end CosRoute
end


-- Module Rows
section
namespace ShortPencil
open Finset BoxImage
open scoped Classical
noncomputable section
variable {P H K : ℕ} {U V : Finset ℕ}

def lin (p i : ℕ) : Pt →+ ZMod p :=
  let r := (2:ZMod p)^(2*(p/3)+1)
  { toFun := fun x => (x.1:ZMod p) - i*(x.2.1:ZMod p) - (r^2-i*r)*(x.2.2:ZMod p)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
      ring }

abbrev Cod (a : IX) := ZMod a.1 × ZMod a.2
def row (i : ℕ) (a : IX) : Pt →+ Cod a := (lin a.1 i).prod (lin a.2 i)

def both (i j : ℕ) (a : IX × IX) : Pt →+ Cod a.1 × Cod a.2 :=
  (row i a.1).prod (row j a.2)

theorem Data.largeSlope (d : Data P H K U V) {i p : ℕ} (hi : i ∈ Dirs K)
    (hp : p ∈ U ∨ p ∈ V) : i^3+2 < p := by
  apply lt_trans _ (d.bigPrime hp).2.2
  have hu := (mem_Ioc.mp hi).2
  have hk : 12 ≤ K := le_trans (by decide) d.large
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right d.positive (by decide : 4 ≤ 100))
  have he : (2*K)^3+2 < K^4 := by
    have ht := Nat.mul_le_mul_right (K^3) hk
    have hh := Nat.one_le_pow 3 K d.positive
    linarith
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_left hu 3) _) he

theorem Data.linear (d : Data P H K U V) {i p : ℕ} (hi : i ∈ Dirs K)
    (hp : p ∈ U ∨ p ∈ V) (x : Pt) :
    lin p i x = 0 ↔ p ∣ (W i x).natAbs := by
  let _ : Fact p.Prime := ⟨(d.bigPrime hp).1⟩
  have hu : (i:ZMod p)^3+2 ≠ 0 := by
    have h : ¬p ∣ i^3+2 := Nat.not_dvd_of_pos_of_lt (by positivity) (d.largeSlope hi hp)
    have hc := mt (ZMod.natCast_eq_zero_iff _ p).mp h
    push_cast at hc
    exact hc
  rw [← Int.natAbs_natCast p,Int.natAbs_dvd_natAbs,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [W,DirectionalCount.W,lin,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  push_cast
  rw [sub_eq_zero]
  exact (DirectionalCubic.slope (d.bigPrime hp).2.1 _ hu _ _).symm

theorem crtLift {r s : ℕ} [NeZero r] [NeZero s] (h : r.Coprime s)
    (x : ZMod r) (y : ZMod s) : ∃ t : ℤ, (t:ZMod r) = x ∧ (t:ZMod s) = y := by
  let e := ZMod.chineseRemainder h
  let w := e.symm (x,y)
  have he : e (w.val : ZMod (r*s)) = (x,y) := by
    rw [ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  rw [map_natCast] at he
  refine ⟨w.val,?_⟩
  push_cast
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem Data.lift (d : Data P H K U V) {a : IX} (ha : a ∈ U ×ˢ V)
    (x : ZMod a.1) (y : ZMod a.2) : ∃ t : ℤ, (t:ZMod a.1) = x ∧ (t:ZMod a.2) = y := by
  obtain ⟨h1,h2⟩ := mem_product.mp ha
  have hr := (d.pool.1 _ h1).1.1
  have hs := (d.pool.2.1 _ h2).1.1
  let _ : NeZero a.1 := ⟨hr.ne_zero⟩
  let _ : NeZero a.2 := ⟨hs.ne_zero⟩
  exact crtLift ((Nat.coprime_primes hr hs).mpr (d.sep h1 h2).ne) x y

theorem Data.single (d : Data P H K U V) (i : ℕ) {a : IX} (ha : a ∈ U ×ˢ V) :
    Function.Surjective (row i a) := by
  rintro ⟨x,y⟩
  obtain ⟨t,hx,hy⟩ := d.lift ha x y
  exact ⟨(t,0,0),by simp [row,lin,hx,hy]⟩

theorem Data.solve (d : Data P H K U V) {i j p : ℕ} (hi : i ∈ Dirs K) (hj : j ∈ Dirs K)
    (hn : i ≠ j) (hp : p ∈ U ∨ p ∈ V) (t : ℤ) (x : ZMod p) :
    ∃ a : ZMod p, (t:ZMod p) + i*a-j*a = x := by
  let _ : Fact p.Prime := ⟨(d.bigPrime hp).1⟩
  have hi' : i < p := lt_of_le_of_lt (Nat.le_self_pow (by decide : (3:ℕ)≠0) i)
    (by have := d.largeSlope hi hp; omega)
  have hj' : j < p := lt_of_le_of_lt (Nat.le_self_pow (by decide : (3:ℕ)≠0) j)
    (by have := d.largeSlope hj hp; omega)
  have h : (i:ZMod p) - j ≠ 0 := by
    intro h
    have hw := congrArg ZMod.val (sub_eq_zero.mp h)
    rw [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] at hw
    exact hn hw
  refine ⟨(x-t)/(i-j),?_⟩
  have he := mul_div_cancel₀ (x-(t:ZMod p)) h
  linear_combination he

theorem Data.pair (d : Data P H K U V) {i j : ℕ} (hi : i ∈ Dirs K) (hj : j ∈ Dirs K)
    (hn : i ≠ j) {a : IX × IX} (ha : a ∈ (U ×ˢ V) ×ˢ (U ×ˢ V)) :
    Function.Surjective (both i j a) := by
  obtain ⟨hA,hB⟩ := mem_product.mp ha
  obtain ⟨hb,hb'⟩ := mem_product.mp hB
  rintro ⟨⟨x,y⟩,⟨w,z⟩⟩
  obtain ⟨t,hx,hy⟩ := d.lift hA x y
  obtain ⟨c,hc⟩ := d.solve hi hj hn (Or.inl hb) t w
  obtain ⟨e,he⟩ := d.solve hi hj hn (Or.inr hb') t z
  obtain ⟨u,hu,hv⟩ := d.lift hB c e
  refine ⟨(t+i*u,u,0),?_⟩
  simp only [both,row,lin,AddMonoidHom.prod_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_zero,mul_zero,sub_zero,
    add_sub_cancel_right,hx,hy,hu,hv,hc,he]

end
end ShortPencil
end


-- Module LocalCount
section
namespace ShortPencil
open Finset BoxImage
open scoped Classical
noncomputable section
variable {P H K : ℕ} {U V : Finset ℕ}

def hit (D : Finset IX) (i : ℕ) (x : Pt) := D.filter (fun a => row i a x = 0)
def raw (D : Finset IX) (i : ℕ) (x : Pt) : ℝ := (hit D i x).card
def mult (D : Finset IX) (i : ℕ) (x : Pt) : ℝ :=
  if W i x = 0 then 0 else raw D i x
def line (i : ℕ) (x : Pt) : ℝ := if W i x = 0 then 1 else 0

theorem doubleSum {ι : Type} {C : ι → Type} [∀ a, AddCommGroup (C a)]
    (D : Finset ι) (f : (a : ι) → Pt →+ C a) (M : ℕ) :
    ∑ a ∈ D, pop (f a) M =
      ∑ x ∈ B M, (((D.filter fun a => f a x = 0).card):ℝ) := by
  have he {α : Type} (S : Finset α) (p : α → Prop) :
      ((S.filter p).card:ℝ) = ∑ x ∈ S, if p x then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [pop,kerB,he]
  rw [sum_comm]

theorem first (D : Finset IX) (i M : ℕ) :
    ∑ a ∈ D, pop (row i a) M = ∑ x ∈ B M, raw D i x := by
  rw [doubleSum D (row i) M]
  apply sum_congr rfl
  intro x _
  unfold raw
  refine congrArg (fun T : Finset IX => (T.card:ℝ)) ?_
  ext a
  simp [hit]

theorem second (D : Finset IX) (i j M : ℕ) :
    ∑ a ∈ D ×ˢ D, pop (both i j a) M =
      ∑ x ∈ B M, raw D i x * raw D j x := by
  rw [doubleSum (D ×ˢ D) (both i j) M]
  apply sum_congr rfl
  intro x _
  unfold raw
  rw [← Nat.cast_mul, ← card_product]
  refine congrArg (fun T : Finset (IX × IX) => (T.card:ℝ)) ?_
  ext a
  simp [hit,both,Prod.ext_iff]
  tauto

theorem few {z : ℕ} (hk : 1 ≤ K) (hz : 0 < z) (hu : z < (K^100)^5)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ K^100 < p) :
    (T.filter (fun p => p ∣ z)).card ≤ 4 := by
  let S := T.filter (fun p => p ∣ z)
  have h1 := prod_primes_dvd (s:=S) z
    (fun p hp => (hT p (mem_filter.mp hp).1).1.prime) (fun p hp => (mem_filter.mp hp).2)
  by_contra! h
  have h2 : (K^100)^5 ≤ ∏ p ∈ S, p := by
    calc
      _ ≤ (K^100)^S.card := Nat.pow_le_pow_right (Nat.one_le_pow 100 _ hk) h
      _ = ∏ _p ∈ S, K^100 := (prod_const _).symm
      _ ≤ _ := prod_le_prod' (fun p hp => (hT p (mem_filter.mp hp).1).2.le)
  exact hu.not_ge (h2.trans (Nat.le_of_dvd hz h1))

theorem Data.onRow (d : Data P H K U V) {i : ℕ} {x : Pt} (hi : i ∈ Dirs K)
    {a : IX} (ha : a ∈ hit (U ×ˢ V) i x) :
    a.1 ∣ (W i x).natAbs ∧ a.2 ∣ (W i x).natAbs := by
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  obtain ⟨hr,hs⟩ := mem_product.mp ha
  exact ⟨(d.linear hi (Or.inl hr) x).mp (congrArg Prod.fst hb),
    (d.linear hi (Or.inr hs) x).mp (congrArg Prod.snd hb)⟩

theorem Data.count (d : Data P H K U V) {i : ℕ} {x : Pt} (hi : i ∈ Dirs K) (hx : x ∈ B H)
    (hn : W i x ≠ 0) : raw (U ×ˢ V) i x ≤ 16 := by
  let z := (W i x).natAbs
  have hb := few d.positive (Int.natAbs_pos.mpr hn) (d.shorten hi hx)
  have h1 := hb U (fun p hp => ⟨(d.bigPrime (Or.inl hp)).1,(d.bigPrime (Or.inl hp)).2.2⟩)
  have h2 := hb V (fun p hp => ⟨(d.bigPrime (Or.inr hp)).1,(d.bigPrime (Or.inr hp)).2.2⟩)
  have hs : hit (U ×ˢ V) i x ⊆ U.filter (fun p => p ∣ z) ×ˢ V.filter (fun p => p ∣ z) := by
    intro a ha
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp ha).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,(d.onRow hi ha).1⟩,
      mem_filter.mpr ⟨hs,(d.onRow hi ha).2⟩⟩
  have hc := card_le_card hs
  rw [card_product] at hc
  unfold raw
  exact_mod_cast hc.trans (Nat.mul_le_mul h1 h2)

theorem Data.valid (d : Data P H K U V) {i : ℕ} {x : Pt} (hi : i ∈ Dirs K) (hx : x ∈ B H)
    (hn : ¬DirectionalCount.tag P H i x) : mult (U ×ˢ V) i x = 0 := by
  unfold mult
  split
  · rfl
  rename_i hw
  have hem : hit (U ×ˢ V) i x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨r,s⟩ ha
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨h1,h2⟩ := d.onRow hi ha
    obtain ⟨⟨hp,hm⟩,h3,h4⟩ := d.pool.1 r hr
    obtain ⟨⟨hp',hm'⟩,h5,h6⟩ := d.pool.2.1 s hs
    have hdiv : r*s ∣ (W i x).natAbs :=
      ((Nat.coprime_primes hp hp').mpr (d.sep hr hs).ne).mul_dvd_of_dvd_of_dvd h1 h2
    exact hn ⟨r,s,hp,hm,hp',hm',h3,h4,h5,h6,d.leftP hr hs,hw,
      Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact hdiv),d.tiny hi hx hr hs⟩
  simp [raw,hem]

theorem axis {i : ℕ} {x : Pt} (h : W i x = 0) :
    x.1 = i*x.2.1 ∧ x.2.2 = 0 := by
  have hh := (DirectionalCubic.anisotropic (i:=(i:ℤ)) (w:=x.1-i*x.2.1)
    (v:=x.2.2) (Int.natCast_nonneg _)).mp h
  exact ⟨sub_eq_zero.mp hh.1,hh.2⟩

theorem axisPair {i j : ℕ} (hn : i ≠ j) {x : Pt} (h : W i x = 0) (h' : W j x = 0) :
    x = 0 := by
  obtain ⟨h1,h2⟩ := axis h
  have h3 : ((i:ℤ)-j)*x.2.1 = 0 := by rw [sub_mul,← h1,← (axis h').1,sub_self]
  have hu := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn))
  rw [hu,mul_zero] at h1
  exact Prod.ext h1 (Prod.ext hu h2)

theorem lineSum (i T : ℕ) : (∑ x ∈ B T, line i x) ≤ 2*(T:ℝ)+1 := by
  have h : ((B T).filter (fun x => W i x = 0)).card ≤ (Icc (-(T:ℤ)) (T:ℤ)).card := by
    apply card_le_card_of_injOn (fun x : Pt => x.2.1)
    · intro x hx
      exact mem_Icc.mpr (inside.mp (mem_filter.mp hx).1).2.1
    · intro x hx y hy he
      obtain ⟨hx1,hx2⟩ := axis (mem_filter.mp hx).2
      obtain ⟨hy1,hy2⟩ := axis (mem_filter.mp hy).2
      change x.2.1 = y.2.1 at he
      exact Prod.ext (by rw [hx1,hy1,he]) (Prod.ext he (hx2.trans hy2.symm))
  have he : (Icc (-(T:ℤ)) (T:ℤ)).card = 2*T+1 := by rw [Int.card_Icc]; omega
  rw [he] at h
  unfold line
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

end
end ShortPencil
end


-- Module Small
section
namespace ShortPencil
open Finset BoxImage
open scoped Classical
noncomputable section
variable {P H K : ℕ} {U V : Finset ℕ}

set_option maxHeartbeats 2800000 in
theorem Data.ysize (d : Data P H K U V) :
    1 ≤ smallR K ∧ 8*K*smallR K ≤ H ∧ smallR K+smallR K ≤ H ∧
      (U ×ˢ V).card ≤ (smallR K)^2 := by
  have hp := d.positive
  have hy : 1 ≤ smallR K := by unfold smallR; exact Nat.one_le_pow _ _ (by omega)
  have h1 : 8*K*smallR K ≤ H := by
    apply le_trans _ (boundary d.large d.lo).1
    unfold radius smallR
    linarith [show 0 ≤ K*(2*K)^157 by positivity]
  have h2 : smallR K + smallR K ≤ H := by nlinarith
  refine ⟨hy,h1,h2,?_⟩
  by_contra! hu
  have hl := Nat.pow_lt_pow_left hu (by decide : (2:ℕ)≠0)
  rw [← pow_mul] at hl
  exact hl.not_ge (d.size.trans (Nat.pow_le_pow_right hy (by decide)))

set_option maxHeartbeats 2800000 in
theorem rawLe (D : Finset IX) (i : ℕ) (x : Pt) : raw D i x ≤ D.card := by
  unfold raw hit
  exact_mod_cast card_filter_le _ _

set_option maxHeartbeats 2800000 in
theorem Data.multBound (d : Data P H K U V) {i : ℕ} {x : Pt}
    (hi : i ∈ Dirs K) (hx : x ∈ B H) : 0 ≤ mult (U ×ˢ V) i x ∧ mult (U ×ˢ V) i x ≤ 16 := by
  unfold mult
  split
  · constructor <;> norm_num
  · exact ⟨Nat.cast_nonneg _, d.count hi hx (by assumption)⟩

set_option maxHeartbeats 2800000 in
theorem drop (D : Finset IX) (i : ℕ) (x : Pt) :
    raw D i x ≤ mult D i x + line i x * D.card := by
  unfold mult line
  split
  · simpa using rawLe D i x
  · simp

set_option maxHeartbeats 2800000 in
theorem Data.point (d : Data P H K U V) {i j : ℕ} (hi : i ∈ Dirs K) (hj : j ∈ Dirs K)
    (hn : i ≠ j) {x : Pt} (hx : x ∈ B H) :
    let D := U ×ˢ V
    raw D i x * raw D j x ≤ 256 + 16*line i x*D.card + 16*line j x*D.card +
      if x = 0 then (D.card:ℝ)^2 else 0 := by
  dsimp only [line]
  have hu := rawLe (U ×ˢ V) i x
  have hv := rawLe (U ×ˢ V) j x
  have h0 : 0 ≤ raw (U ×ˢ V) j x := Nat.cast_nonneg _
  have h1 : 0 ≤ raw (U ×ˢ V) i x := Nat.cast_nonneg _
  have hz : (0:ℝ) ≤ if x = 0 then ((U ×ˢ V).card:ℝ)^2 else 0 := by split <;> positivity
  by_cases ha : W i x = 0
  · rw [if_pos ha]
    by_cases hb : W j x = 0
    · rw [if_pos hb,if_pos (axisPair hn ha hb)]
      nlinarith only [mul_le_mul hu hv h0 (Nat.cast_nonneg _),Nat.cast_nonneg (α:=ℝ) (U ×ˢ V).card]
    · rw [if_neg hb]
      linarith only [hz,mul_le_mul hu (d.count hj hx hb) h0 (Nat.cast_nonneg _)]
  · rw [if_neg ha]
    by_cases hb : W j x = 0
    · rw [if_pos hb]
      linarith only [hz,mul_le_mul (d.count hi hx ha) hv h0 (by norm_num)]
    · rw [if_neg hb]
      linarith only [hz,mul_le_mul (d.count hi hx ha) (d.count hj hx hb) h0 (by norm_num)]

set_option maxHeartbeats 2800000 in
theorem Data.smallSingle (d : Data P H K U V) {i : ℕ} (hi : i ∈ Dirs K) :
    (∑ a ∈ U ×ˢ V, pop (row i a) (smallR K + smallR K)) ≤ 10000 * volR (smallR K) := by
  let Y := smallR K
  let T := Y+Y
  let D := U ×ˢ V
  obtain ⟨hy,_,ht,hd⟩ := d.ysize
  have he : (D.card:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast hd
  have hv : (∑ x ∈ B T, raw D i x) ≤ ∑ x ∈ B T, (16 + line i x*D.card) :=
    sum_le_sum fun x hx => (drop D i x).trans
      (add_le_add_left (d.multBound hi (Bmono ht hx)).2 _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hv
  have hb := mul_le_mul (lineSum i T) he (Nat.cast_nonneg _) (by positivity)
  rw [first]
  apply hv.trans
  apply (add_le_add_right hb _).trans
  unfold volR
  rw [vol,vol]
  unfold T Y
  push_cast
  linarith only [show (0:ℝ) ≤ smallR K by positivity, sq_nonneg (smallR K:ℝ),
    show 0 ≤ (smallR K:ℝ)^3 by positivity]

set_option maxHeartbeats 2800000 in
theorem Data.smallPair (d : Data P H K U V) {i j : ℕ}
    (hi : i ∈ Dirs K) (hj : j ∈ Dirs K) (hn : i ≠ j) :
    let D := U ×ˢ V
    (∑ a ∈ D ×ˢ D, pop (both i j a) (smallR K + smallR K)) ≤ 10000 * volR (smallR K) := by
  let Y := smallR K
  let T := Y+Y
  let D := U ×ˢ V
  obtain ⟨hy,_,ht,hd⟩ := d.ysize
  have he : (D.card:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast hd
  have hs : (D.card:ℝ)^2 ≤ (Y:ℝ)^3 := by exact_mod_cast d.size
  have hv : (∑ x ∈ B T, raw D i x * raw D j x) ≤
      ∑ x ∈ B T, (256 + 16*line i x*D.card + 16*line j x*D.card +
        if x = 0 then (D.card:ℝ)^2 else 0) :=
    sum_le_sum fun _ hx => d.point hi hj hn (Bmono ht hx)
  have hz : (∑ x ∈ B T, if x = 0 then (D.card:ℝ)^2 else 0) = (D.card:ℝ)^2 := by
    rw [sum_ite_eq', if_pos (show (0:Pt) ∈ B T from inside.mpr (by simp))]
  simp only [sum_add_distrib,hz,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at hv
  have e1 := mul_le_mul (lineSum i T) he (Nat.cast_nonneg _) (by positivity)
  have e2 := mul_le_mul (lineSum j T) he (Nat.cast_nonneg _) (by positivity)
  dsimp only
  rw [second]
  apply hv.trans
  unfold volR
  rw [vol,vol]
  unfold T Y at *
  push_cast at *
  linarith only [e1,e2,hs,show (0:ℝ) ≤ smallR K by positivity, sq_nonneg (smallR K:ℝ),
    show 0 ≤ (smallR K:ℝ)^3 by positivity]

set_option maxHeartbeats 2800000 in
theorem Data.loss (d : Data P H K U V) (i : ℕ) :
    (∑ x ∈ B H, raw (U ×ˢ V) i x) ≤
      (∑ x ∈ B H, mult (U ×ˢ V) i x) + volR H/K/8 := by
  let D := U ×ˢ V
  have hs := sum_le_sum (s:=B H) (fun x _ => drop D i x)
  rw [sum_add_distrib,←sum_mul] at hs
  apply hs.trans
  apply add_le_add_right
  obtain ⟨hy,ht,h2,hc⟩ := d.ysize
  have hv : 8*K*D.card ≤ H^2 := by
    calc
      _ ≤ 8*K*(smallR K)^2 := Nat.mul_le_mul_left _ hc
      _ = 8*K*smallR K * smallR K := by ring
      _ ≤ H*H := Nat.mul_le_mul ht (by omega)
      _ = _ := by ring
  have hk : (0:ℝ) < K := by exact_mod_cast d.positive
  have he : 8*(K:ℝ)*D.card ≤ (H:ℝ)^2 := by exact_mod_cast hv
  apply (mul_le_mul_of_nonneg_right (lineSum i H) (Nat.cast_nonneg D.card)).trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),le_div_iff₀ hk]
  unfold volR
  rw [vol]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2*H+1),
    show (0:ℝ) ≤ H by positivity, sq_nonneg (H:ℝ),show 0 ≤ (H:ℝ)^3 by positivity]

end
end ShortPencil
end


-- Module SparseVariance
section
/- A lower-mass finite form of the thin set lemma for the cubic directions.
   qtyan0721, with OpenAI Codex.  The pair bound is one-sided. -/
namespace SparseVariance
open Finset
open scoped Classical
variable {α β : Type*}

theorem thin (T : Finset α) (I : Finset β) (hI : 0 < I.card)
    (M : β → α → ℝ) (tag : β → α → Prop) (μ : ℝ) (hm : 1/1000000 ≤ μ) (hm' : μ ≤ 1)
    (bounded : ∀ i ∈ I, ∀ x ∈ T, 0 ≤ M i x ∧ M i x ≤ 16)
    (supp : ∀ i ∈ I, ∀ x ∈ T, ¬tag i x → M i x = 0)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ x ∈ T, (M i x - μ)*(M j x - μ) ≤ (T.card:ℝ) / I.card) :
    (I.card:ℝ) * (T.filter (fun x => 100000000*(I.filter (fun i => tag i x)).card < I.card)).card
      ≤ 257 * 2000000^2 * T.card := by
  let C := fun i x => M i x - μ
  let E := T.filter (fun x => 100000000*(I.filter (fun i => tag i x)).card < I.card)
  have hk : 0 < (I.card:ℝ) := by exact_mod_cast hI
  have hdiv : (I.card:ℝ) * ((T.card:ℝ) / I.card) = T.card := by field_simp
  have hpair : ∀ i ∈ I, ∀ j ∈ I,
      ∑ x ∈ T, C i x * C j x ≤
        (if i = j then (256:ℝ)*T.card else 0) + (T.card:ℝ)/I.card := by
    intro i hi j hj
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _x ∈ T, (256:ℝ) := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hl, hr⟩ := bounded i hi x hx
          dsimp [C]
          nlinarith [mul_nonneg (show 0 ≤ 16-(M i x - μ) by linarith)
            (show 0 ≤ 16+(M i x - μ) by linarith)]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_comm]
          exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add]
      exact cross i hi j hj h
  have hu : ∑ x ∈ T, (∑ i ∈ I, C i x)^2 ≤ I.card * (257 * (T.card:ℝ)) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ T, C i x * C j x := by
        simp_rw [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ ≤ ∑ i ∈ I, ∑ j ∈ I,
          ((if i = j then (256:ℝ)*T.card else 0) + (T.card:ℝ)/I.card) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j hj => hpair i hi j hj))
      _ = ∑ _i ∈ I, (257 * (T.card:ℝ)) := by
        apply sum_congr rfl
        intro i hi
        simp [sum_add_distrib,hi,hdiv]
        linarith
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hlow : ∀ x ∈ E, ((I.card:ℝ)/2000000)^2 ≤ (∑ i ∈ I, C i x)^2 := by
    intro x hx
    obtain ⟨hx, ht⟩ := mem_filter.mp hx
    have ht' : 100000000 * ((I.filter (fun i => tag i x)).card:ℝ) < I.card := by
      exact_mod_cast ht
    have hs : ∑ i ∈ I, M i x ≤ (I.filter (fun i => tag i x)).card * (16:ℝ) := by
      calc
        _ ≤ ∑ i ∈ I, (if tag i x then (16:ℝ) else 0) := by
          apply sum_le_sum
          intro i hi
          split
          · exact (bounded i hi x hx).2
          · rename_i h
            exact (supp i hi x hx h).le
        _ = _ := by rw [← sum_filter, sum_const,nsmul_eq_mul]
    have hd : ∑ i ∈ I, C i x ≤ -(I.card:ℝ)/2000000 := by
      dsimp [C]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hm hk.le]
    nlinarith [sq_nonneg ((∑ i ∈ I, C i x) + (I.card:ℝ)/2000000),
      mul_le_mul_of_nonneg_right hd hk.le]
  have hmain : (E.card:ℝ)*((I.card:ℝ)/2000000)^2 ≤ I.card * (257 * (T.card:ℝ)) := by
    calc
      _ = ∑ _x ∈ E, ((I.card:ℝ)/2000000)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (∑ i ∈ I, C i x)^2 := sum_le_sum hlow
      _ ≤ ∑ x ∈ T, (∑ i ∈ I, C i x)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hu
  change (I.card:ℝ) * E.card ≤ _
  apply le_of_mul_le_mul_left _ hk
  linarith only [hmain]

end SparseVariance
end


-- Module Geometry
section
namespace ShortPencil
open Finset BoxImage
open scoped Classical
noncomputable section
variable {P H K : ℕ} {U V : Finset ℕ}
set_option maxHeartbeats 2800000 in
def density (a : IX) : ℝ := (a.1:ℝ)⁻¹ * (a.2:ℝ)⁻¹
set_option maxHeartbeats 2800000 in
def μ (U V : Finset ℕ) : ℝ := PrimeBands.mass U * PrimeBands.mass V

set_option maxHeartbeats 2800000 in
theorem mean (U V : Finset ℕ) : ∑ a ∈ U ×ˢ V, density a = μ U V := by
  unfold μ PrimeBands.mass density
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

set_option maxHeartbeats 2800000 in
theorem pairMean (U V : Finset ℕ) :
    ∑ a ∈ (U ×ˢ V) ×ˢ (U ×ˢ V), density a.1 * density a.2 = μ U V ^ 2 := by
  rw [sum_product,← mean, sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

set_option maxHeartbeats 2800000 in
theorem Data.fst (d : Data P H K U V) {i : ℕ} (hi : i ∈ Dirs K) :
    μ U V * volR H - volR H / K / 4 ≤
    ∑ x ∈ B H, mult (U ×ˢ V) i x := by
  have ht := summary d.large d.lo (U ×ˢ V) density (fun a => pop (row i a) H)
    (fun a => pop (row i a) (smallR K+smallR K)) (by rw [mean]; exact d.pool.2.2.2)
    (d.smallSingle hi) (by
      intro a ha
      obtain ⟨hr,hs⟩ := mem_product.mp ha
      let _ : NeZero a.1 := ⟨(d.pool.1 _ hr).1.1.ne_zero⟩
      let _ : NeZero a.2 := ⟨(d.pool.2.1 _ hs).1.1.ne_zero⟩
      have h0 := sharp (row i a) (d.single i ha) d.large d.lo
      simpa only [BoxImage.mass,Cod,Fintype.card_prod,ZMod.card,Nat.cast_mul,
        mul_inv,density] using h0)
  rw [mean,first] at ht
  linarith only [ht.1,d.loss i]

set_option maxHeartbeats 2800000 in
theorem Data.snd (d : Data P H K U V) {i j : ℕ} (hi : i ∈ Dirs K) (hj : j ∈ Dirs K)
    (hn : i ≠ j) :
    ∑ x ∈ B H, mult (U ×ˢ V) i x * mult (U ×ˢ V) j x ≤
      μ U V ^ 2 * volR H + volR H / K / 2 := by
  have hu : μ U V^2 ≤ 1 := by
    have ha : 1/1000000 ≤ μ U V := d.pool.2.2.1
    have hb : μ U V ≤ 1 := d.pool.2.2.2
    nlinarith
  let D := U ×ˢ V
  have ht := summary d.large d.lo (D ×ˢ D) (fun a => density a.1*density a.2)
    (fun a => pop (both i j a) H) (fun a => pop (both i j a) (smallR K+smallR K))
    (by unfold D; rw [pairMean]; exact hu) (d.smallPair hi hj hn) (by
      intro a ha
      obtain ⟨h1,h2⟩ := mem_product.mp ha
      obtain ⟨hr,hs⟩ := mem_product.mp h1
      obtain ⟨hr',hs'⟩ := mem_product.mp h2
      let _ : NeZero a.1.1 := ⟨(d.pool.1 _ hr).1.1.ne_zero⟩
      let _ : NeZero a.1.2 := ⟨(d.pool.2.1 _ hs).1.1.ne_zero⟩
      let _ : NeZero a.2.1 := ⟨(d.pool.1 _ hr').1.1.ne_zero⟩
      let _ : NeZero a.2.2 := ⟨(d.pool.2.1 _ hs').1.1.ne_zero⟩
      have h0 := sharp (both i j a) (d.pair hi hj hn ha) d.large d.lo
      simpa only [BoxImage.mass,Cod,Fintype.card_prod,ZMod.card,Nat.cast_mul,
        mul_inv,density] using h0)
  unfold D at ht
  rw [pairMean,second] at ht
  have he (i : ℕ) (x : Pt) : mult (U ×ˢ V) i x ≤ raw (U ×ˢ V) i x := by
    unfold mult
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  apply le_trans (sum_le_sum (s:=B H) (fun x hx =>
    mul_le_mul (he i x) (he j x) (d.multBound hj hx).1 (Nat.cast_nonneg _)))
  have hv : 0 ≤ volR H / K := div_nonneg (volpos _).le (Nat.cast_nonneg _)
  linarith only [ht.2,hv]

set_option maxHeartbeats 2800000 in
theorem Data.thin (d : Data P H K U V) :
    (K:ℝ) * ((B H).filter (fun x =>
      100000000*((Dirs K).filter (fun i => DirectionalCount.tag P H i x)).card < (Dirs K).card)).card
    ≤ 257 * 2000000^2 * (B H).card := by
  have hI : (Dirs K).card = K := by simp only [Dirs,Nat.card_Ioc]; omega
  have hp := d.positive
  have h0 : 1/1000000 ≤ μ U V := d.pool.2.2.1
  have h1 : μ U V ≤ 1 := d.pool.2.2.2
  have hx := SparseVariance.thin (B H) (Dirs K) (by omega) (mult (U ×ˢ V))
    (DirectionalCount.tag P H) (μ U V) h0 h1 (fun _ hi _ hx => d.multBound hi hx)
    (fun _ hi _ hx => d.valid hi hx) (by
      intro i hi j hj hn
      rw [hI]
      exact DirectionalCount.centered (by linarith only [h0] : 0 ≤ μ U V)
        h1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (d.fst hi) (d.fst hj) (d.snd hi hj hn))
  rw [hI] at hx ⊢
  exact hx

set_option maxHeartbeats 2800000 in
/-- The entire first hypothesis of the proposed directional reduction.
No geometric estimate, asymptotic assumption or PNT hypothesis is an argument. -/
theorem geometric : OMA.R_mo_474015_R1_H2_R1_H2_R1.H1 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp PrimeBands.pools
  let Q : ℕ := max N (((2^200)^3)^160)
  refine ⟨257 * 2000000^2 * 54 * 2, by norm_num, Q^3+1, ?_⟩
  intro P H K hP hH hp hk ha hb
  have hq : Q ≤ H := by
    by_contra! hh
    have ht := Nat.pow_le_pow_left hh 3
    change (H+1)^3 ≤ Q^3 at ht
    omega
  have h0 : (2^200)^3 ≤ K := by
    by_contra! hh
    have ht := Nat.pow_le_pow_left hh 160
    exact hb.not_ge (ht.trans ((le_max_right N _).trans hq))
  obtain ⟨U,V,hv⟩ := hN H ((le_max_left _ _).trans hq)
  have d : Data P H K U V := ⟨hv,h0,ha,hb,hH⟩
  have hx := d.thin
  have hpos : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hc : ((B H).card:ℝ) ≤ 54*P := by
    exact_mod_cast (show (B H).card ≤ 54*P from DirectionalCount.box_bound H P d.positiveH hH)
  have he : (P:ℝ) = (P:ℝ)^(1/500:ℝ) * (P:ℝ)^(1-(1/500:ℝ)) := by
    rw [← Real.rpow_add hpos,add_sub_cancel, Real.rpow_one]
  have hu : (P:ℝ) ≤ 2*K * (P:ℝ)^(1-(1/500:ℝ)) :=
    he.le.trans (mul_le_mul_of_nonneg_right (DirectionalCount.scale P H K hp hk hb)
      (Real.rpow_nonneg hpos.le _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by exact_mod_cast hk)
  apply hx.trans
  linarith only [hc,hu]

end
end ShortPencil
end


-- Module RegularStep
section
namespace OMA.R_mo_474015_R1_H2_R1

def Entin : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ P X : ℕ, 2 ≤ P → 1 ≤ X → X ≤ P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
      (p : ℤ) ∣ (n : ℤ)^3 - 2} : Set ℕ).ncard : ℝ) ≤
        C * ((X : ℝ) / Real.log P + (P : ℝ) ^ (1 - c))

theorem entin_to_H2 (h : Entin) : H2 := by
  obtain ⟨C,c,_,hc,h⟩ := h
  refine ⟨max 1 C, c, le_max_left _ _, hc, 2, ?_⟩
  intro P H X hP _ hX hXP
  have h0 : 0 ≤ (X : ℝ) / Real.log P + (P : ℝ) ^ (1 - c) :=
    add_nonneg (div_nonneg (Nat.cast_nonneg X) (Real.log_natCast_nonneg P))
      (Real.rpow_nonneg (Nat.cast_nonneg P) _)
  refine le_trans ?_ ((h P X hP hX hXP).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) h0))
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_ ((Set.finite_le_nat (2*P)).subset ?_)
  · rintro p ⟨hp, hp', hprime, _, t,u,v, _,_,_,_,hF,hQ,n,hn,hnX,hB⟩
    refine ⟨hp, hp', hprime, n, hn, hnX, ?_⟩
    have hE : (p : ℤ) ∣ (4*u*v^2-u^2*t-v*t^2)^3 - 2*(u^3-2*v^3)^3 := by
      rw [eliminant]
      exact dvd_mul_of_dvd_left hF _
    have hd := dvd_add (dvd_trans hB (sub_dvd_pow_sub_pow _ _ 3)) hE
    rw [sub_add_sub_cancel, mul_pow, mul_comm (2 : ℤ) ((u^3-2*v^3)^3), ← mul_sub] at hd
    have hpr := Nat.prime_iff_prime_int.mp hprime
    exact (hpr.dvd_or_dvd hd).resolve_left (fun hq => hQ (hpr.dvd_of_dvd_pow hq))
  · exact fun _ hp => hp.2.1

end OMA.R_mo_474015_R1_H2_R1
end


-- Module SingularStep
section
-- Proof of mo-474015.R1.H2.R1.H1 by @qtyan0721 with OpenAI Codex (GPT-6).
-- A nonzero value D = u^3 - 2v^3 has |D| ≤ 6P so p > P implies |D|/p < 6.
-- Thus at most six images per pair suffice, giving O(P^(2/3)) exceptions.

theorem MO474015.singular : OMA.R_mo_474015_R1_H2_R1.H1 := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).bound
    (show (0 : ℝ) < 1/76800 by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog)
  refine ⟨max N 1, ?_⟩
  intro P H hP hH
  let Y := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3}
  let B := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let f : (ℤ × ℤ) × ℕ → ℕ := fun w => (w.1.1^3 - 2*w.1.2^3).natAbs / w.2
  have hsub : Y ⊆ ↑(((B ×ˢ B) ×ˢ Finset.range 6).image f) := by
    rintro p ⟨hp, _, _, u, v, hu, hv, hne, hd⟩
    have hD : (u^3 - 2*v^3).natAbs ≤ 6*P := by
      have h1 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      have h2 := pow_le_pow_left₀ (abs_nonneg v) hv 3
      have h3 : (H : ℤ)^3 ≤ 2*(P : ℤ) := by exact_mod_cast hH
      have h4 := abs_sub (u^3) (2*v^3)
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at h4
      have h5 : |u^3 - 2*v^3| ≤ 6*(P : ℤ) := by linarith
      rw [← Int.natCast_natAbs] at h5
      exact_mod_cast h5
    have hdiv := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : k ≠ 0 := by
      intro he
      rw [he, mul_zero] at hk
      exact (Int.natAbs_ne_zero.mpr hne) hk
    have hk6 : k < 6 := by
      by_contra! he
      have hb := Nat.mul_le_mul_left p he
      omega
    apply Finset.mem_image.mpr
    refine ⟨((u,v),k), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hu), Finset.mem_Icc.mpr (abs_le.mp hv)⟩,
      Finset.mem_range.mpr hk6⟩, ?_⟩
    exact (Nat.eq_div_of_mul_eq_left hk0 hk.symm).symm
  have hB : B.card = 2*H+1 := by
    unfold B
    rw [Int.card_Icc]
    omega
  have hcard : Y.ncard ≤ (2*H+1)^2*6 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, hB, sq]
  let t := (P : ℝ) ^ (1/3 : ℝ)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hP1 (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have ht3 : t^3 = (P : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hHt : (H : ℝ) ≤ 2*t := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    have h3 : (H : ℝ)^3 ≤ 2*(P : ℝ) := by exact_mod_cast hH
    linarith
  have hY : (Y.ncard : ℝ) ≤ (5*t)^2*6 := by
    have hc : (Y.ncard : ℝ) ≤ (2*(H : ℝ)+1)^2*6 := by exact_mod_cast hcard
    exact hc.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num))
  have hl : Real.log P ≤ 1/76800*t := by
    have hl' : ‖Real.log P‖ ≤ 1/76800*‖t‖ := hN P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg ht0] at hl'
  calc
    (Y.ncard : ℝ)*Real.log P ≤ (5*t)^2*6*(1/76800*t) :=
      mul_le_mul hY hl (Real.log_natCast_nonneg _) (by positivity)
    _ = (P : ℝ)/512 := by linarith
end


-- Module Original
section
-- qtyan0721 with AI assistance. Entin is a premise, not an axiom.
open Polynomial OMA.R_mo_474015_R1_H2_R1

theorem MO474015.fromRegular (h : OMA.R_mo_474015_R1_H2_R1.H2) :
    OMA.R_mo_474015_R1.H2 :=
  OMA.R_mo_474015_R1_H2_R1.main MO474015.singular h

theorem MO474015.fromEntin (h : Entin) :
    ∃ ε : ℝ, 0 < ε ∧
      {p : ℕ | p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ∧
        ∀ a : ZMod p, a ^ 3 = 2 → ε * (p : ℝ) < (a.val : ℝ)}.Infinite :=
  OMA.R_mo_474015_R1.main OMA.lowerBoundH1 (MO474015.fromRegular (entin_to_H2 h))


-- The original declaration occurs only in the type. Its proof is never used.
theorem MO474015.exactTarget (h : Entin) : type_of% @OMA.S_mo_474015.main :=
  MO474015.fromEntin h
end


-- Module Link
section
namespace MO474015

open OMA.R_mo_474015_R1_H2_R1_H2_R1

/-- Only the two new estimates remain. The previous H1 and singular exceptions
are actual proofs, and the original declaration is used only in the type. -/
theorem fromDirections (geom : H1) (sieve : H2) : type_of% @OMA.S_mo_474015.main :=
  OMA.R_mo_474015_R1.main OMA.lowerBoundH1
    (fromRegular (OMA.R_mo_474015_R1_H2_R1_H2_R1.main geom sieve))

end MO474015
end


-- Module Rates
section
/-! The full dyadic strength of the regular estimate. A uniform threshold
for each density below 1/6. Adapted from our singular step and PR 407522.
qtyan0721 with OpenAI Codex (GPT-6). -/
namespace MO474015.Rates
open Real Filter OMA.R_mo_474015_R1_H2_R1

theorem singularRate {δ : ℝ} (hd : 0 < δ) :
  ∃ N : ℕ, ∀ P H : ℕ, N ≤ P → H^3 ≤ 2*P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) * Real.log P ≤ δ * (P : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).bound
    (show (0 : ℝ) < δ/150 by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog)
  refine ⟨max N 1, ?_⟩
  intro P H hP hH
  let Y := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3}
  let B := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let f : (ℤ × ℤ) × ℕ → ℕ := fun w => (w.1.1^3 - 2*w.1.2^3).natAbs / w.2
  have hsub : Y ⊆ ↑(((B ×ˢ B) ×ˢ Finset.range 6).image f) := by
    rintro p ⟨hp, _, _, u, v, hu, hv, hne, hd⟩
    have hD : (u^3 - 2*v^3).natAbs ≤ 6*P := by
      have h1 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      have h2 := pow_le_pow_left₀ (abs_nonneg v) hv 3
      have h3 : (H : ℤ)^3 ≤ 2*(P : ℤ) := by exact_mod_cast hH
      have h4 := abs_sub (u^3) (2*v^3)
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at h4
      have h5 : |u^3 - 2*v^3| ≤ 6*(P : ℤ) := by linarith
      rw [← Int.natCast_natAbs] at h5
      exact_mod_cast h5
    have hdiv := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : k ≠ 0 := by
      intro he
      rw [he, mul_zero] at hk
      exact (Int.natAbs_ne_zero.mpr hne) hk
    have hk6 : k < 6 := by
      by_contra! he
      have hb := Nat.mul_le_mul_left p he
      omega
    apply Finset.mem_image.mpr
    refine ⟨((u,v),k), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hu), Finset.mem_Icc.mpr (abs_le.mp hv)⟩,
      Finset.mem_range.mpr hk6⟩, ?_⟩
    exact (Nat.eq_div_of_mul_eq_left hk0 hk.symm).symm
  have hB : B.card = 2*H+1 := by
    unfold B
    rw [Int.card_Icc]
    omega
  have hcard : Y.ncard ≤ (2*H+1)^2*6 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, hB, sq]
  let t := (P : ℝ) ^ (1/3 : ℝ)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hP1 (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have ht3 : t^3 = (P : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hHt : (H : ℝ) ≤ 2*t := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    have h3 : (H : ℝ)^3 ≤ 2*(P : ℝ) := by exact_mod_cast hH
    linarith
  have hY : (Y.ncard : ℝ) ≤ (5*t)^2*6 := by
    have hc : (Y.ncard : ℝ) ≤ (2*(H : ℝ)+1)^2*6 := by exact_mod_cast hcard
    exact hc.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num))
  have hl : Real.log P ≤ δ/150*t := by
    have hl' : ‖Real.log P‖ ≤ δ/150*‖t‖ := hN P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg ht0] at hl'
  calc
    (Y.ncard : ℝ)*Real.log P ≤ (5*t)^2*6*(δ/150*t) :=
      mul_le_mul hY hl (Real.log_natCast_nonneg _) (by positivity)
    _ = δ * (P : ℝ) := by rw [← ht3]; ring


theorem regularRate {δ : ℝ} (hd : 0 < δ) (hl1 : δ ≤ 1) (h : H2) : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ P H : ℕ, N ≤ P →
    H^3 ≤ 2*P → ∃ X : ℕ, ⌊2*ε*P⌋₊ ≤ X ∧
      (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard : ℝ) * log P ≤ δ * (P : ℝ) := by
  obtain ⟨C,c,hC,hc,N,h⟩ := h
  have hpos : 0 < C := by linarith
  let ε : ℝ := δ/(4*C)
  have he : 0 < ε := by unfold ε; positivity
  have hce : 4*C*ε = δ := by unfold ε; field_simp
  have hsmall : 2*ε ≤ 1 := by linarith only [hl1,hce,mul_le_mul_of_nonneg_right hC he.le,he]
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(2*ε))
  have hs := (isLittleO_log_rpow_atTop hc).bound (show (0 : ℝ) < 2*ε by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs)
  refine ⟨ε,he,max 2 (max N (max L K)),?_⟩
  intro P H hP hH
  have hp : 1 < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hp0 : 0 < (P : ℝ) := by linarith
  have hl := log_pos hp
  let X := ⌊2*ε*P⌋₊
  have hxl : 1 ≤ X := by
    apply Nat.le_floor
    have hlt := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hL
    have hlp : (L : ℝ) ≤ P := by exact_mod_cast (show L ≤ P by omega)
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlp he.le]
  have hxf : (X : ℝ) ≤ 2*ε*P := Nat.floor_le (by positivity)
  have hxu : X ≤ P := by
    have hi : (X : ℝ) ≤ P := hxf.trans (by simpa using mul_le_mul_of_nonneg_right hsmall hp0.le)
    exact_mod_cast hi
  refine ⟨X,le_rfl,?_⟩
  have hb : log P ≤ 2*ε*(P : ℝ)^c := by
    have hh : ‖log P‖ ≤ 2*ε*‖(P : ℝ)^c‖ := hK P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,
      abs_of_pos (Real.rpow_pos_of_pos hp0 _)] at hh
  have hpow : (P : ℝ)^(1-c)*log P ≤ 2*ε*P := by
    apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp0.le (1-c))).trans
    rw [← mul_assoc, mul_comm _ (2*ε), mul_assoc, ← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_right (h P H X (by omega) hH hxl hxu) hl.le
  apply hh.trans
  rw [mul_assoc C, add_mul, div_mul_cancel₀ _ hl.ne']
  calc
    _ ≤ C * (2*ε*P + 2*ε*P) := mul_le_mul_of_nonneg_left (add_le_add hxf hpow) hpos.le
    _ = δ * (P : ℝ) := by linear_combination (P : ℝ) * hce

def bad (ε : ℝ) (P : ℕ) := ({p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ)

theorem badRate (h : H2) {δ : ℝ} (hd : 0 < δ) (hl1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
       ((bad ε (2*P)).ncard : ℝ) * log P ≤ (bad ε P).ncard * log P + 2*δ*P := by
  obtain ⟨N,hN⟩ := singularRate hd
  obtain ⟨ε,he,L,hL⟩ := regularRate hd hl1 h
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (max N L))] with P hP
  obtain ⟨H,hH,hbox⟩ := boxSize P
  obtain ⟨X,hX,hr⟩ := hL P H (by omega) hH
  have hs := hN P H (by omega) hH
  have hi : ((bad ε (2*P)).ncard : ℝ) ≤ (bad ε P).ncard +
      ((({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) + ({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard) := by
    exact_mod_cast cover (by omega : 2 ≤ P) hH hbox he hX
  have hi' := mul_le_mul_of_nonneg_right hi (Real.log_natCast_nonneg P)
  linarith only [hi',hs,hr]


end MO474015.Rates
end


-- Module Dyadic
section
/-!
Dyadic splitting with sharp lower constant. qtyan0721, AI-assisted.
The initial character decomposition through T is adapted from #221785
(see PreviouslyProved.lean for full credits). The dyadic extraction
and fixed-threshold theorems below are additional results.
-/

namespace MO474015.Dyadic
open Filter Real Finset OMA OMA.AngularRing OMA.CubicChar OMA.CubicFinal Polynomial
open scoped Topology

def splitSet (n : ℕ) : Set ℕ :=
  {p | n < p ∧ p ≤ 2*n ∧ p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits}

/-- Unconditional. No assumption on the small roots or on Chebotarev. -/
theorem sharpLower (k : ℝ) (hk : k < 1/6) :
    ∀ᶠ n : ℕ in atTop, k * n < ((splitSet n).ncard : ℝ) * Real.log n := by
  classical
  let P (N : ℕ) := (range N).filter fun p => p.Prime ∧ p % 3 = 1
  let Q (N : ℕ) := (P N).filter fun p => tab (red (AngularArithmetic.fac p)) = some 0
  have hQ (N : ℕ) : ∑ p ∈ Q N, Real.log p =
      (∑ p ∈ P N, Real.log p + 2 * ∑ p ∈ P N, Real.log p * Real.cos (ang 1 p))/3 := by
    calc ∑ p ∈ Q N, Real.log p
        = ∑ p ∈ P N, Real.log p * ((1 + 2*Real.cos (ang 1 p))/3) := by
          rw [sum_filter]
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨-, hpr, hm⟩ := mem_filter.mp hp
          rw [weight p hpr hm]
          split_ifs <;> simp
      _ = _ := by
          rw [mul_sum, ← sum_add_distrib, sum_div]
          refine sum_congr rfl fun p _ => ?_
          ring
  have T1 : Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p)/N) atTop (𝓝 (1/2:ℝ)) := OMA.splitMass
  have T2 : Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p * Real.cos (ang 1 p))/N) atTop (𝓝 0) :=
    OMA.cubicModes 1 (by norm_num)
  have T : Tendsto (fun N : ℕ => (∑ p ∈ Q N, Real.log p)/N) atTop (𝓝 (1/6:ℝ)) := by
    have h := (T1.add (T2.const_mul 2)).div_const 3
    have e : (1/2 + 2*0)/3 = (1/6:ℝ) := by norm_num
    rw [e] at h
    refine h.congr fun N => ?_
    rw [hQ]; ring
  let d : ℝ := (1/6 - k)/6
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((T.eventually
    (lt_mem_nhds (by linarith : 1/6 - d < (1/6:ℝ)))).and
    (T.eventually (gt_mem_nhds (by linarith : (1/6:ℝ) < 1/6 + d))))
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 3,
      ht.eventually (eventually_ge_atTop (k*Real.log 2/d))] with n hn hn3 hnlarge
  have hp : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlo := (hM (2*n+1) (by omega)).1
  have hhi := (hM (n+1) (by omega)).2
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < ↑(2*n+1 : ℕ))] at hlo
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < ↑(n+1 : ℕ))] at hhi
  let U := Q (2*n+1) \ Q (n+1)
  have hsubQ : Q (n+1) ⊆ Q (2*n+1) := by
    intro p h
    simp only [Q,P,mem_filter,mem_range] at h ⊢
    exact ⟨⟨by omega, h.1.2⟩, h.2⟩
  have hU : (∑ p ∈ U, Real.log p) + (∑ p ∈ Q (n+1), Real.log p) =
      ∑ p ∈ Q (2*n+1), Real.log p := Finset.sum_sdiff hsubQ
  have hsub : (↑U : Set ℕ) ⊆ splitSet n := by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (Finset.mem_coe.mp h)
    obtain ⟨hp1,hc⟩ := mem_filter.mp h1
    obtain ⟨hr,hpr,hm⟩ := mem_filter.mp hp1
    have hup := mem_range.mp hr
    have hlow : n < p := by
      by_contra! hg
      exact h2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,hm⟩,hc⟩)
    have : Fact p.Prime := ⟨hpr⟩
    refine ⟨hlow, by omega,hpr,(OMA.R_mo_474015_R1.splits_X_cube_sub_two_iff hpr
      (by omega)).mpr ⟨hm,?_⟩⟩
    exact OMA.CubicRec.cube_of_unit_class hm (AngularArithmetic.fac p) (AngularSplit.specified hpr hm) hc
  have hcard : U.card ≤ (splitSet n).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub ((Set.finite_le_nat (2*n)).subset fun p h => h.2.1)
  have hsum : ∑ p ∈ U, Real.log p ≤ ((splitSet n).ncard : ℝ) * Real.log (2*n) := by
    have ha := Finset.sum_le_card_nsmul U (fun p => Real.log p) (Real.log (2*n)) (by
      intro p hp'
      have hpr := hsub (Finset.mem_coe.mpr hp')
      exact Real.log_le_log (by exact_mod_cast hpr.2.2.1.pos) (by exact_mod_cast hpr.2.1))
    rw [nsmul_eq_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (Real.log_nonneg (by linarith)))
  have hlow : (1/6-5*d)*n < ((splitSet n).ncard : ℝ)*Real.log (2*n) := by
    push_cast at hlo hhi
    linarith only [hlo,hhi,hU,hsum,mul_pos hd (sub_pos.mpr hp)]
  have hlarge := (div_le_iff₀ hd).mp hnlarge
  have hscale : k * Real.log (2*n) ≤ (1/6-5*d)*Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    dsimp [d] at *
    linarith only [hlarge]
  apply lt_of_mul_lt_mul_right _ (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*n))
  linarith only [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_lt_mul_of_pos_right hlow (Real.log_pos hp)]


def good (ε : ℝ) : Set ℕ := {p | p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ∧
    ∀ a : ZMod p, a^3 = 2 → ε * (p : ℝ) < (a.val : ℝ)}

def pairs (ε : ℝ) (n : ℕ) : Set (ℕ × ℕ) :=
  {w | n < w.1 ∧ w.1 ≤ 2*n ∧ w.1.Prime ∧ w.1 % 3 = 1 ∧
    ∃ a : ZMod w.1, a^3 = 2 ∧ a.val = w.2 ∧ (w.2 : ℝ) ≤ ε * (w.1 : ℝ)}

def shell (ε : ℝ) (n : ℕ) : Set ℕ := Set.Ioc n (2*n) ∩ good ε

/-- A single fixed interval for the prime-root pairs is sufficient. -/
def ArcBound (ε B : ℝ) : Prop :=
  ∀ t : ℝ, B < t → ∀ᶠ n : ℕ in atTop,
    ((pairs ε n).ncard : ℝ) * Real.log n ≤ t * n

theorem coverPairs (ε : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    (splitSet n).ncard ≤ (shell ε n).ncard + (pairs ε n).ncard := by
  have hfin : (pairs ε n).Finite := by
    apply ((Set.finite_le_nat (2*n)).prod (Set.finite_le_nat (2*n))).subset
    rintro ⟨p,b⟩ ⟨_,hu,hpr,_,a,_,ha,_⟩
    have : NeZero p := ⟨hpr.ne_zero⟩
    exact ⟨hu, by change a.val = b at ha; change b ≤ 2*n; rw [← ha]; exact (ZMod.val_lt a).le.trans hu⟩
  have hsfin : (shell ε n).Finite := (Set.finite_Ioc n (2*n)).subset Set.inter_subset_left
  have hsub : splitSet n ⊆ shell ε n ∪ Prod.fst '' pairs ε n := by
    rintro p ⟨h0,h1,h2,h3⟩
    by_cases h : ∀ a : ZMod p, a^3 = 2 → ε * (p : ℝ) < (a.val : ℝ)
    · exact Or.inl ⟨⟨h0,h1⟩,h2,h3,h⟩
    push Not at h
    obtain ⟨a,ha,hsmall⟩ := h
    have hm := ((OMA.R_mo_474015_R1.splits_X_cube_sub_two_iff h2 (by omega)).mp h3).1
    exact Or.inr ⟨(p,a.val),⟨h0,h1,h2,hm,a,ha,rfl,hsmall⟩,rfl⟩
  exact (Set.ncard_le_ncard hsub (hsfin.union (hfin.image _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hfin) _))

theorem lowerGood {ε B : ℝ} (h : ArcBound ε B) {r : ℝ} (hr : r < 1/6-B) :
    ∀ᶠ n : ℕ in atTop, r * n < ((shell ε n).ncard : ℝ) * Real.log n := by
  let t := (1/6-r+B)/2
  filter_upwards [sharpLower (r+t) (by dsimp [t]; linarith),
    h t (by dsimp [t]; linarith), eventually_ge_atTop 3] with n h1 h2 hn
  have h3 : ((splitSet n).ncard : ℝ) ≤ (shell ε n).ncard + ((pairs ε n).ncard : ℝ) :=
    by exact_mod_cast coverPairs ε n hn
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg n)]

theorem infiniteGood {ε B : ℝ} (h : ArcBound ε B) (hb : B < 1/6) : (good ε).Infinite := by
  intro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨n,hn,hn'⟩ := ((lowerGood h (r:=0) (by linarith)).and (eventually_ge_atTop M)).exists
  have he : shell ε n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨hp,_⟩,hg⟩
    exact (not_lt_of_ge ((hM hg).trans hn')) hp
  simp [he] at hn

theorem oneOver75 (h : ArcBound (1/75) (12*(1/75))) :
    (good (1/75)).Infinite ∧ ∀ r : ℝ, r < 1/150 →
    ∀ᶠ n : ℕ in atTop, r * n < ((shell (1/75) n).ncard : ℝ) * Real.log n := by
  exact ⟨infiniteGood h (by norm_num),fun _ hr => lowerGood h (by linarith)⟩

theorem exactFixed (h : ArcBound (1/75) (12*(1/75))) :
    type_of% @OMA.S_mo_474015.main :=
  ⟨1/75, by norm_num, (oneOver75 h).1⟩


end MO474015.Dyadic
end


-- Module Density
section
/-! Density upgrade for the new reduction. qtyan0721, AI-assisted.
The two analytic inputs are explicit arguments, as in FinalRoute.lean. -/
namespace MO474015.Rates
open Real Filter MO474015.Dyadic

theorem coverShell (ε : ℝ) (P : ℕ) (hP : 3 ≤ P) :
    (splitSet P).ncard + (bad ε P).ncard ≤ (shell ε P).ncard + (bad ε (2*P)).ncard := by
  have h0 : (splitSet P).Finite := (Set.finite_le_nat (2*P)).subset (fun _ h => h.2.1)
  have h1 : (bad ε P).Finite := (Set.finite_le_nat P).subset (fun _ h => h.1)
  have h2 : (shell ε P).Finite := (Set.finite_Ioc P (2*P)).subset Set.inter_subset_left
  have h3 : (bad ε (2*P)).Finite := (Set.finite_le_nat (2*P)).subset (fun _ h => h.1)
  have hd : Disjoint (splitSet P) (bad ε P) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge hb.1) ha.1
  have hs : splitSet P ∪ bad ε P ⊆ shell ε P ∪ bad ε (2*P) := by
    rintro p (⟨hl,hu,hpr,hsp⟩|⟨hu,hpr,hm,hr⟩)
    · by_cases h : ∀ a : ZMod p, a^3 = 2 → ε * (p : ℝ) < (a.val : ℝ)
      · exact Or.inl ⟨⟨hl,hu⟩,hpr,hsp,h⟩
      push Not at h
      have hm := ((OMA.R_mo_474015_R1.splits_X_cube_sub_two_iff hpr (by omega)).mp hsp).1
      exact Or.inr ⟨hu,hpr,hm,h⟩
    · exact Or.inr ⟨by omega,hpr,hm,hr⟩
  rw [← Set.ncard_union_eq hd h0 h1]
  exact (Set.ncard_le_ncard hs (h2.union h3)).trans (Set.ncard_union_le _ _)

/-- For any density target strictly below 1/6 one fixed threshold works
in every sufficiently large doubling interval. -/
theorem almostAll (h : OMA.R_mo_474015_R1_H2_R1.H2) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((shell ε P).ncard : ℝ) * Real.log P := by
  let δ : ℝ := min 1 ((1/6-r)/4)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hl : r + 2*δ < 1/6 := by
    have hu : δ ≤ (1/6-r)/4 := min_le_right _ _
    linarith only [hu,hr]
  obtain ⟨ε,he,hb⟩ := badRate h hd (min_le_left _ _)
  refine ⟨ε,he,?_⟩
  filter_upwards [sharpLower _ hl,hb,eventually_ge_atTop 3] with P hs hb hP
  have hc : ((splitSet P).ncard : ℝ) + (bad ε P).ncard ≤
      ((shell ε P).ncard : ℝ) + (bad ε (2*P)).ncard := by exact_mod_cast coverShell ε P hP
  linarith only [hs,hb,mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg P)]

theorem densityFromMoments (counts : DirectionalCount.LatticeMoments)
    (sieve : OMA.R_mo_474015_R1_H2_R1_H2_R1.H2) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((shell ε P).ncard : ℝ) * Real.log P :=
  almostAll (OMA.R_mo_474015_R1_H2_R1_H2_R1.main (DirectionalCount.geometric counts) sieve) r hr

end MO474015.Rates
end


-- Module Bridge
section
namespace ShortPencil
open Filter MO474015.Dyadic OMA.R_mo_474015_R1_H2_R1_H2_R1

/-- The sole remaining input along this route is the sifted count. -/
theorem fromSieve (sieve : H2) : type_of% @OMA.S_mo_474015.main :=
  MO474015.fromDirections geometric sieve

/-- The same estimate implies the stronger shell conclusion. -/
theorem many (sieve : H2) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((shell ε P).ncard : ℝ) * Real.log P :=
  MO474015.Rates.almostAll (OMA.R_mo_474015_R1_H2_R1_H2_R1.main geometric sieve) r hr

end ShortPencil
end


-- Module WindowEnd
section
namespace CosRoute
open Filter MO474015.Dyadic
theorem limitFromMoments (h : MomentBound) : type_of% @OMA.S_mo_474015.main :=
  ShortPencil.fromSieve (sieveFromCos h)
theorem densityFromMoments (h : MomentBound) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((shell ε P).ncard : ℝ) * Real.log P :=
  ShortPencil.many (sieveFromCos h) r hr

end CosRoute
end


-- Module NormPack
section
/- Uniform packing at every divisor scale for the pure cubic norm.
   qtyan0721 with OpenAI Codex. -/
namespace NormPacking
open BoxImage Finset OMA.R_mo_474015_R1_H2_R1
open scoped Classical

def N (x : Pt) := x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2

theorem anisotropic {x : Pt} (h : N x = 0) : x = 0 := by
  rcases x with ⟨t,u,v⟩
  change t^3+2*u^3+4*v^3-6*t*u*v = 0 at h
  have he := eliminant t u v
  rw [h,zero_mul] at he
  have hu := (noCube _ _ (sub_eq_zero.mp he)).2
  obtain ⟨rfl,rfl⟩ := noCube u v (sub_eq_zero.mp hu)
  simp at h
  subst t
  rfl

theorem bound {x : Pt} {H : ℕ} (h : x ∈ B H) : |N x| ≤ 13*(H:ℤ)^3 := by
  have ht := abs_le.mpr (inside.mp h).1
  have hu := abs_le.mpr (inside.mp h).2.1
  have hv := abs_le.mpr (inside.mp h).2.2
  unfold N
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  simp only [abs_mul,abs_pow,show |(2:ℤ)|=2 by decide,show |(4:ℤ)|=4 by decide,
    show |(6:ℤ)|=6 by decide]
  calc
    _ ≤ (H:ℤ)^3+2*(H:ℤ)^3+4*(H:ℤ)^3+6*(H:ℤ)*H*H := by gcongr
    _ = _ := by ring

theorem radius {d H : ℕ} (hd : 0 < d) (h : d ≤ 13*H^3) :
    ∃ t : ℕ, t ≤ H ∧ 13*(t+t)^3 < d ∧ d ≤ 104*(B t).card := by
  have hex : ∃ k : ℕ, d ≤ 13*(k+k)^3 :=
    ⟨H,h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  let k := Nat.find hex
  have h0 : d ≤ 13*(k+k)^3 := Nat.find_spec hex
  have hk : k ≤ H := Nat.find_min' hex (h.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _)))
  have hp : 0 < k := by
    by_contra! hh
    have hz : k = 0 := by omega
    rw [hz] at h0
    norm_num at h0
    omega
  refine ⟨k-1,by omega,lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega)),?_⟩
  rw [vol]
  calc
    d ≤ 13*(k+k)^3 := h0
    _ = 104*k^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem separated {x : Pt} {d t : ℕ} (h : 13*t^3 < d) (hx : x ∈ B t)
    (hd : (d:ℤ) ∣ N x) : x = 0 := by
  by_contra hn
  have hy : N x ≠ 0 := fun h0 => hn (anisotropic h0)
  have ht : (d:ℤ) ≤ |N x| := Int.le_of_dvd (abs_pos.mpr hy) (by
    rcases le_total 0 (N x) with ht|ht
    · rw [abs_of_nonneg ht]; exact hd
    · rw [abs_of_nonpos ht]; exact dvd_neg.mpr hd)
  exact h.not_ge (by exact_mod_cast ht.trans (bound hx))

theorem pack {d H : ℕ} (hd : 0 < d) (hh : d ≤ 13*H^3)
    (S : Finset Pt) (hs : S ⊆ B H) (hc : ∀ x ∈ S, ∀ y ∈ S, (d:ℤ) ∣ N (x-y)) :
    S.card*d ≤ 13000*H^3 := by
  obtain ⟨t,ht,hl,hu⟩ := radius hd hh
  have hp : 1 ≤ H := by
    by_contra! hh'
    have : H = 0 := by omega
    rw [this] at hh
    norm_num at hh
    omega
  have he : S.card*(B t).card ≤ (B (H+t)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p : Pt × Pt => p.1 + p.2)
    · rintro ⟨x,u⟩ h
      obtain ⟨hx,hu'⟩ := mem_product.mp h
      exact Badd (hs hx) hu'
    · rintro ⟨x,u⟩ h ⟨y,v⟩ h' e
      obtain ⟨hx,hu'⟩ := mem_product.mp h
      obtain ⟨hy,hv'⟩ := mem_product.mp h'
      change x + u = y + v at e
      have hf : x - y = v - u := sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm y v))
      have hxy : x = y := sub_eq_zero.mp (separated hl (hf.symm ▸ Bsub hv' hu') (hc x hx y hy))
      subst y
      exact Prod.ext rfl (add_left_cancel e)
  rw [vol (H+t)] at he
  calc
    _ ≤ S.card*(104*(B t).card) := Nat.mul_le_mul_left _ hu
    _ = 104*(S.card*(B t).card) := by ring
    _ ≤ 104*((2*(H+t)+1)^3) := Nat.mul_le_mul_left _ he
    _ ≤ 104*((5*H)^3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 13000*H^3 := by ring

def eval (d : ℕ) (r : ZMod d) (x : Pt) : ZMod d :=
  x.1+(x.2.1:ZMod d)*r+(x.2.2:ZMod d)*r^2

theorem rootClass {d H : ℕ} (hd : 0 < d) (hh : d ≤ 13*H^3)
    {r : ZMod d} (hr : r^3 = 2) (z : ZMod d) :
    ((B H).filter (fun x => eval d r x = z)).card*d ≤ 13000*H^3 := by
  apply pack hd hh _ (filter_subset _ _)
  intro x hx y hy
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  let e := x-y
  have he : eval d r e = 0 := by
    have : eval d r e = eval d r x - eval d r y := by
      simp only [eval,e,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]; ring
    rw [this,hx',hy',sub_self]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (N e : ZMod d) = 0
  unfold N
  push_cast
  exact (normIdentity _ _ _ r hr he).1

end NormPacking
end


-- Module NormLocal
section
/- Elementary local algebra. The three possibilities are content, a point on
   a root plane with a nonvanishing cofactor, and a singular line. -/
namespace NormPacking
open BoxImage OMA.R_mo_474015_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 2800000 in
def L {R : Type*} [CommRing R] (a t u v : R) := t+a*u+a^2*v
set_option maxHeartbeats 2800000 in
def D {R : Type*} [CommRing R] (a t u v : R) :=
  (t-a^2*v)^2-a*(t-a^2*v)*(u-a*v)+a^2*(u-a*v)^2

set_option maxHeartbeats 2800000 in
theorem ld {R : Type*} [CommRing R] (a t u v : R) :
    L a t u v * D a t u v - (t^3+2*u^3+4*v^3-6*t*u*v) =
    (a^3-2)*(a^3*v^3-3*t*u*v+u^3+2*v^3) := by unfold L D; ring

set_option maxHeartbeats 2800000 in
theorem cofactor {R : Type*} [CommRing R] {a t u v : R} (h : L a t u v = 0) :
    D a t u v = 3*a^2*(u^2+a*u*v+a^2*v^2) := by
  have he : t = -(a*u+a^2*v) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←add_assoc]
    exact h
  rw [he]
  unfold D;ring

set_option maxHeartbeats 2800000 in
theorem classify {R : Type*} [Field R] (h2 : (2:R) ≠ 0) (h3 : (3:R) ≠ 0)
    {t u v : R} (h : t^3+2*u^3+4*v^3-6*t*u*v=0) :
    (t=0 ∧ u=0 ∧ v=0) ∨ ∃ a : R, a^3=2 ∧
      ((t=a^2*v ∧ u=a*v) ∨ (L a t u v=0 ∧ D a t u v≠0)) := by
  by_cases hz : u^3-2*v^3=0
  · by_cases hv : v=0
    · subst v
      simp at hz
      subst u
      simp at h
      exact Or.inl ⟨h,rfl,rfl⟩
    let a := u/v
    have ha : a^3=2 := by unfold a; rw [div_pow]; exact (div_eq_iff (by positivity)).mpr (sub_eq_zero.mp hz)
    have hu : u = a*v := (div_mul_cancel₀ u hv).symm
    have h0 : a ≠ 0 := fun he => h2 (by simpa [he] using ha.symm)
    have he : (t-a^2*v)^2*(t+2*a^2*v)=0 := by
      rw [hu] at h
      linear_combination h + (2*a^3*v^3+2*v^3-3*a*t*v^2)*ha
    refine Or.inr ⟨a,ha,?_⟩
    rcases mul_eq_zero.mp he with e|e
    · exact Or.inl ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp e),hu⟩
    have he' : L a t u v = 0 := by unfold L; rw [hu]; linear_combination e
    right
    refine ⟨he',?_⟩
    rw [cofactor he',hu,show (a*v)^2+a*(a*v)*v+a^2*v^2=3*a^2*v^2 by ring]
    exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h0))
      (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h0)) (pow_ne_zero _ hv))
  · let Q := u^3-2*v^3
    let b := 4*u*v^2-u^2*t-v*t^2
    let a := b/Q
    have hq : Q ≠ 0 := hz
    have hb := eliminant t u v
    rw [h,zero_mul] at hb
    have ha : a^3=2 := by
      unfold a; rw [div_pow]; exact (div_eq_iff (pow_ne_zero _ hq)).mpr (sub_eq_zero.mp hb)
    have h0 : a ≠ 0 := fun he => h2 (by simpa [he] using ha.symm)
    have he : L a t u v = 0 := by
      unfold L a
      field_simp
      unfold Q b
      linear_combination (t*v^3+2*u^2*v^2)*h
    have he' : u^2+a*u*v+a^2*v^2 ≠ 0 := by
      intro e
      apply hz
      linear_combination (u-a*v)*e + v^3*ha
    exact Or.inr ⟨a,ha,Or.inr ⟨he,by rw [cofactor he]; exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h0)) he'⟩⟩

variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 2800000 in
theorem non23 (hp : 5 ≤ p) : (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 := by
  have hz {n : ℕ} (hn : 0 < n) (h : n < p) : (n:ZMod p) ≠ 0 := by
    intro he
    have ht := congrArg ZMod.val he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.val_zero] at ht
    omega
  constructor
  · simpa using hz (n:=2) (by decide) (by omega)
  · simpa using hz (n:=3) (by decide) (by omega)

set_option maxHeartbeats 2800000 in
theorem liftRoot (hp : 5 ≤ p) (r : ZMod p) (hr : r^3=2) :
    ∃ a : ℤ, (a:ZMod p)=r ∧ (p:ℤ)^2 ∣ a^3-2 := by
  let b : ℤ := r.val
  have hb : (b:ZMod p)=r := by simp [b]
  have hd : (p:ℤ) ∣ b^3-2 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb,hr,sub_self]
  obtain ⟨c,hc⟩ := hd
  have hr' : r ≠ 0 := fun e => (non23 hp).1 (by simpa [e] using hr.symm)
  let k : ℤ := ((-(c:ZMod p))/(3*r^2)).val
  have hk : (p:ℤ) ∣ c+3*b^2*k := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hx : (k:ZMod p) = (-(c:ZMod p))/(3*r^2) := by simp [k]
    rw [hb,hx,mul_div_cancel₀ _ (mul_ne_zero (non23 hp).2 (pow_ne_zero _ hr')),add_neg_cancel]
  obtain ⟨z,hz⟩ := hk
  refine ⟨b+p*k,?_,z+3*b*k^2+p*k^3,?_⟩
  · push_cast; rw [CharP.cast_eq_zero (ZMod p) p,zero_mul,add_zero,hb]
  · linear_combination hc + (p:ℤ)*hz

end NormPacking
end


-- Module Square
section
namespace NormPacking
open BoxImage Finset Polynomial
open scoped Classical
noncomputable section

set_option maxHeartbeats 2800000 in
def content (p : ℕ) (x : Pt) : Prop :=
  (p:ℤ) ∣ x.1 ∧ (p:ℤ) ∣ x.2.1 ∧ (p:ℤ) ∣ x.2.2
set_option maxHeartbeats 2800000 in
def axis (p : ℕ) (a : ℤ) (x : Pt) : Prop :=
  (p:ℤ) ∣ x.1-a^2*x.2.2 ∧ (p:ℤ) ∣ x.2.1-a*x.2.2
set_option maxHeartbeats 2800000 in
def plane (p : ℕ) (a : ℤ) (x : Pt) : Prop :=
  (p:ℤ)^2 ∣ L a x.1 x.2.1 x.2.2
set_option maxHeartbeats 2800000 in
def roots (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).filter fun r => r^3 = 2

variable {p H : ℕ} {a : ℤ} {x y : Pt}
set_option maxHeartbeats 2800000 in
theorem contentDvd (hx : content p x) (hy : content p y) : (p:ℤ)^2 ∣ N (x-y) := by
  obtain ⟨i,hi⟩ := dvd_sub hx.1 hy.1
  obtain ⟨j,hj⟩ := dvd_sub hx.2.1 hy.2.1
  obtain ⟨k,hk⟩ := dvd_sub hx.2.2 hy.2.2
  simp only [N,Prod.fst_sub,Prod.snd_sub,hi,hj,hk]
  exact ⟨p*(i^3+2*j^3+4*k^3-6*i*j*k), by ring⟩

set_option maxHeartbeats 2800000 in
theorem fromLD (ha : (p:ℤ)^2 ∣ a^3-2)
    (he : (p:ℤ)^2 ∣ L a x.1 x.2.1 x.2.2 * D a x.1 x.2.1 x.2.2) :
    (p:ℤ)^2 ∣ N x := by
  have h := dvd_mul_of_dvd_left ha (a^3*x.2.2^3-3*x.1*x.2.1*x.2.2+x.2.1^3+2*x.2.2^3)
  rw [←ld] at h
  simpa only [sub_sub_cancel,N] using dvd_sub he h

set_option maxHeartbeats 2800000 in
theorem axisDvd (ha : (p:ℤ)^2 ∣ a^3-2) (hx : axis p a x) (hy : axis p a y) :
    (p:ℤ)^2 ∣ N (x-y) := by
  apply fromLD ha
  apply dvd_mul_of_dvd_right
  obtain ⟨i,hi⟩ := dvd_sub hx.1 hy.1
  obtain ⟨j,hj⟩ := dvd_sub hx.2 hy.2
  simp only [D,Prod.fst_sub,Prod.snd_sub]
  rw [show x.1-y.1-a^2*(x.2.2-y.2.2) = p*i by linear_combination hi,
    show x.2.1-y.2.1-a*(x.2.2-y.2.2) = p*j by linear_combination hj]
  exact ⟨i^2-a*i*j+a^2*j^2,by ring⟩

set_option maxHeartbeats 2800000 in
theorem planeDvd (ha : (p:ℤ)^2 ∣ a^3-2) (hx : plane p a x) (hy : plane p a y) :
    (p:ℤ)^2 ∣ N (x-y) := by
  apply fromLD ha
  apply dvd_mul_of_dvd_left
  rw [show L a (x-y).1 (x-y).2.1 (x-y).2.2 =
    L a x.1 x.2.1 x.2.2 - L a y.1 y.2.1 y.2.2 by
      simp only [L,Prod.fst_sub,Prod.snd_sub]; ring]
  exact dvd_sub hx hy

variable [Fact p.Prime]
set_option maxHeartbeats 2800000 in
theorem rootCount (p : ℕ) [Fact p.Prime] : (roots p).card ≤ 3 := by
  let f := (X:Polynomial (ZMod p))^3 - C 2
  have hn : f.natDegree = 3 := natDegree_X_pow_sub_C
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hn; omega
  have he : roots p ⊆ f.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hf,Polynomial.IsRoot.def]
    simpa [f] using (sub_eq_zero.mpr (mem_filter.mp hr).2 : r^3-2=0)
  exact (card_le_card he).trans ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans hn.le))

set_option maxHeartbeats 2800000 in
theorem casesSq (hp : 5 ≤ p) (a : ZMod p → ℤ)
    (ha : ∀ r ∈ roots p, (a r:ZMod p) = r ∧ (p:ℤ)^2 ∣ (a r)^3-2)
    (hx : (p:ℤ)^2 ∣ N x) :
    content p x ∨ ∃ r ∈ roots p, axis p (a r) x ∨ plane p (a r) x := by
  have hn : (N x : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) hx)
  unfold N at hn
  push_cast at hn
  rcases classify (non23 hp).1 (non23 hp).2 hn with h|⟨r,hr,h⟩
  · left; unfold content; simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using h
  have hs : r ∈ roots p := mem_filter.mpr ⟨mem_univ _,hr⟩
  obtain ⟨har,ha2⟩ := ha r hs
  refine Or.inr ⟨r,hs,?_⟩
  rcases h with ⟨ht,hu⟩|⟨_,hd⟩
  · left
    unfold axis
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [har,ht,hu,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  · right
    have hd' : ¬(p:ℤ) ∣ D (a r) x.1 x.2.1 x.2.2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold D; push_cast; rw [har]; exact hd
    apply (Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)).pow_dvd_of_dvd_mul_right 2 hd'
    have hl := dvd_mul_of_dvd_left ha2
      ((a r)^3*x.2.2^3-3*x.1*x.2.1*x.2.2+x.2.1^3+2*x.2.2^3)
    rw [← ld] at hl
    unfold N at hx
    simpa only [sub_add_cancel] using dvd_add hl hx

/- Uniform single-prime square tail, including primes much larger than H. -/
set_option maxHeartbeats 2800000 in
theorem squareBound (hp : 5 ≤ p) (hh : p^2 ≤ 13*H^3) :
    ((B H).filter fun x => (p:ℤ)^2 ∣ N x).card*p^2 ≤ 91000*H^3 := by
  have hp' : 0 < p^2 := Nat.pow_pos (by omega)
  have ht : ∀ r ∈ roots p, ∃ a : ℤ, (a:ZMod p)=r ∧ (p:ℤ)^2 ∣ a^3-2 :=
    fun r hr => liftRoot hp r (mem_filter.mp hr).2
  choose! a ha using ht
  let T := (B H).filter (content p)
  let S := fun r : ZMod p =>
    ((B H).filter (axis p (a r))) ∪ ((B H).filter (plane p (a r)))
  have hc : ((B H).filter fun x => (p:ℤ)^2 ∣ N x) ⊆ T ∪ ((roots p).biUnion S) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rcases casesSq hp a ha he with h|⟨r,hr,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨r,hr,mem_union.mpr ?_⟩
    rcases h with h|h
    · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hx,h⟩)
  have hT : T.card*p^2 ≤ 13000*H^3 := by
    apply pack hp' hh _ (filter_subset _ _)
    intro x hx y hy
    rw [Nat.cast_pow]; exact contentDvd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hsum : ((roots p).biUnion S).card*p^2 ≤ 3*(26000*H^3) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _r ∈ roots p, 26000*H^3 := by
        apply sum_le_sum
        intro r hr
        have hx := (ha r hr).2
        have h1 := pack hp' hh ((B H).filter (axis p (a r))) (filter_subset _ _)
          (by intro x hx' y hy;rw [Nat.cast_pow];exact axisDvd hx (mem_filter.mp hx').2 (mem_filter.mp hy).2)
        have h2 := pack hp' hh ((B H).filter (plane p (a r))) (filter_subset _ _)
          (by intro x hx' y hy;rw [Nat.cast_pow];exact planeDvd hx (mem_filter.mp hx').2 (mem_filter.mp hy).2)
        unfold S
        apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
        rw [add_mul]
        omega
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (rootCount _)
  apply (Nat.mul_le_mul_right _ ((card_le_card hc).trans (card_union_le _ _))).trans
  rw [add_mul]
  omega

end
end NormPacking
end


-- Module Affine
section
namespace NormPacking
open BoxImage Finset
open scoped Classical
noncomputable section
variable {p H M d : ℕ}

def move (M : ℕ) (x : Pt) : Pt :=
  (1+(M:ℤ)*x.1,(M:ℤ)*x.2.1,(M:ℤ)*x.2.2)
theorem moveN (M : ℕ) (x : Pt) :
    N (move M x) = 1 + (M:ℤ)*(3*x.1+3*M*x.1^2-6*M*x.2.1*x.2.2+(M:ℤ)^2*N x) := by
  simp only [move,N]; ring

theorem moveDiff (M : ℕ) (x y : Pt) :
    N (move M x - move M y) = (M:ℤ)^3*N (x-y) := by
  simp only [move,N,Prod.fst_sub,Prod.snd_sub];ring

theorem loosePack (hd : 0 < d) (hH : 1 ≤ H) (S : Finset Pt) (hs : S ⊆ B H)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (d:ℤ) ∣ N (x-y)) :
    S.card*d ≤ d + 104000*H^3 := by
  by_cases hh : d ≤ 13*(H+H)^3
  · have h := pack hd hh S (hs.trans (Bmono (by omega))) hc
    have he : 13000*(H+H)^3=104000*H^3 := by ring
    omega
  · have h : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact sub_eq_zero.mp (separated (lt_of_not_ge hh) (Bsub (hs hx) (hs hy)) (hc x hx y hy))
    exact le_trans (Nat.mul_le_mul_right d h) (by omega)

variable [Fact p.Prime]
theorem down (z : Pt) (hm : ¬p ∣ M) {x y : Pt}
    (hd : (p:ℤ)^2 ∣ N (move M (x+z) - move M (y+z))) : (p:ℤ)^2 ∣ N (x-y) := by
  rw [moveDiff,add_sub_add_right_eq_sub] at hd
  have hpr := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)
  exact hpr.pow_dvd_of_dvd_mul_left 2
    (fun h => hm (Int.natCast_dvd_natCast.mp (hpr.dvd_of_dvd_pow h))) hd

/-- The constant in front of H^3 is uniform in the progression modulus. -/
theorem squareMove (z : Pt) (hp : 5 ≤ p) (hm : ¬p ∣ M) (hH : 1 ≤ H) :
    ((B H).filter fun x => (p:ℤ)^2 ∣ N (move M (x+z))).card*p^2 ≤ 7*p^2+728000*H^3 := by
  have hp' : 0 < p^2 := Nat.pow_pos (by omega)
  have ht : ∀ r ∈ roots p, ∃ a : ℤ, (a:ZMod p)=r ∧ (p:ℤ)^2 ∣ a^3-2 :=
    fun r hr => liftRoot hp r (mem_filter.mp hr).2
  choose! a ha using ht
  let T := (B H).filter (fun x => content p (move M (x+z)))
  let S := fun r : ZMod p =>
    ((B H).filter (fun x => axis p (a r) (move M (x+z)))) ∪ ((B H).filter (fun x => plane p (a r) (move M (x+z))))
  have hc : ((B H).filter fun x => (p:ℤ)^2 ∣ N (move M (x+z))) ⊆ T ∪ ((roots p).biUnion S) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rcases casesSq hp a ha he with h|⟨r,hr,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨r,hr,mem_union.mpr ?_⟩
    rcases h with h|h
    · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hx,h⟩)
  have hT : T.card*p^2 ≤ p^2+104000*H^3 := by
    apply loosePack hp' hH _ (filter_subset _ _)
    intro x hx y hy
    rw [Nat.cast_pow]; apply down z hm; exact contentDvd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hsum : ((roots p).biUnion S).card*p^2 ≤ 3*(2*p^2+208000*H^3) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _r ∈ roots p, (2*p^2+208000*H^3) := by
        apply sum_le_sum
        intro r hr
        have hx := (ha r hr).2
        have h1 := loosePack hp' hH ((B H).filter (fun x => axis p (a r) (move M (x+z)))) (filter_subset _ _)
          (by intro x hx' y hy;rw [Nat.cast_pow];apply down z hm;exact axisDvd hx (mem_filter.mp hx').2 (mem_filter.mp hy).2)
        have h2 := loosePack hp' hH ((B H).filter (fun x => plane p (a r) (move M (x+z)))) (filter_subset _ _)
          (by intro x hx' y hy;rw [Nat.cast_pow];apply down z hm;exact planeDvd hx (mem_filter.mp hx').2 (mem_filter.mp hy).2)
        unfold S
        apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
        rw [add_mul]
        omega
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (rootCount _)
  apply (Nat.mul_le_mul_right _ ((card_le_card hc).trans (card_union_le _ _))).trans
  rw [add_mul]
  omega

end
end NormPacking
end


-- Module Tail
section
namespace NormPacking
open BoxImage Finset
open scoped Classical
noncomputable section
variable {T H M : ℕ}

def bad (T M H : ℕ) (z : Pt) (R : ℕ) :=
  (B H).filter (fun x => ∃ p : ℕ, T < p ∧ p ≤ T+R ∧ p.Prime ∧ (p:ℤ)^2 ∣ N (move M (x+z)))

theorem stepBound (ht : 5 ≤ T) (hM : ∀ p : ℕ, T < p → p.Prime → ¬ p ∣ M)
    (hh : 1 ≤ H) (z : Pt) (R : ℕ) :
    let p := T+R+1
    (bad T M H z (R+1)).card*p^2 ≤ (bad T M H z R).card*p^2+7*p^2+728000*H^3 := by
  let p := T+R+1
  change _*p^2 ≤ _*p^2+7*p^2+728000*H^3
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    have hc : bad T M H z (R+1) ⊆ bad T M H z R ∪
        ((B H).filter (fun x => (p:ℤ)^2 ∣ N (move M (x+z)))) := by
      intro x hx
      obtain ⟨hx,q,hq,hq',hq'',hn⟩ := mem_filter.mp hx
      by_cases he : q = p
      · subst q; exact mem_union_right _ (mem_filter.mpr ⟨hx,hn⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,q,hq,by unfold p at he;omega,hq'',hn⟩)
    have hu := squareMove (p:=p) z (by unfold p;omega) (hM p (by unfold p;omega) hp) hh
    apply (Nat.mul_le_mul_right _ ((card_le_card hc).trans (card_union_le _ _))).trans
    rw [add_mul]
    omega
  · have hc : bad T M H z (R+1) ⊆ bad T M H z R := by
      intro x hx
      obtain ⟨hx,q,hq,hq',hq'',hn⟩ := mem_filter.mp hx
      have he : q ≠ p := fun h => hp (h ▸ hq'')
      exact mem_filter.mpr ⟨hx,q,hq,by unfold p at he;omega,hq'',hn⟩
    exact (Nat.mul_le_mul_right _ (card_le_card hc)).trans (by omega)

theorem telescope {x y n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (hx : x*(n+1)^2 ≤ y*(n+1)^2+7*(n+1)^2+b) :
    x ≤ y+7+b*(1/n-1/(n+1)) := by
  have he : 1/n-1/(n+1) = 1/(n*(n+1)) := by field_simp;ring
  have hl : b/(n+1)^2 ≤ b/(n*(n+1)) := by
    apply div_le_div_of_nonneg_left hb (by positivity)
    nlinarith
  rw [he,mul_one_div]
  apply le_trans _ (add_le_add_right hl (y+7))
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hx]

theorem badBound (ht : 5 ≤ T) (hM : ∀ p : ℕ, T < p → p.Prime → ¬ p ∣ M)
    (hh : 1 ≤ H) (z : Pt) (R : ℕ) :
    ((bad T M H z R).card:ℝ) ≤ 7*R+728000*(H:ℝ)^3*(1/T-1/(T+(R:ℝ))) := by
  induction R with
  | zero =>
    have he : bad T M H z 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,p,hp,hp',_⟩ := mem_filter.mp hx
      omega
    simp [he]
  | succ R ih =>
    have hh' : 0 < (T:ℝ)+R := by exact_mod_cast (show 0 < T+R by omega)
    have e := telescope (x:=((bad T M H z (R+1)).card:ℝ)) (y:=((bad T M H z R).card:ℝ))
      hh' (b:=728000*(H:ℝ)^3) (by positivity) (by exact_mod_cast stepBound ht hM hh z R)
    rw [Nat.cast_succ,←add_assoc (T:ℝ)]
    linarith only [ih,e]

theorem tailBound (ht : 728000 ≤ T) (hM : ∀ p : ℕ, T < p → p.Prime → ¬ p ∣ M)
    (hh : 1 ≤ H) (z : Pt) (R : ℕ) (hr : 7*R ≤ H^3) :
    (bad T M H z R).card ≤ 2*H^3 := by
  have h := badBound (by omega) hM hh z R
  have he : (728000:ℝ) ≤ T := by exact_mod_cast ht
  have hh' : (7:ℝ)*R ≤ (H:ℝ)^3 := by exact_mod_cast hr
  have hn : 728000*(1/(T:ℝ)-1/(T+(R:ℝ))) ≤ 1 := by
    have hl : 728000*(1/(T:ℝ)) ≤ 1 := by
      rw [mul_one_div]; exact (div_le_iff₀ (by linarith : (0:ℝ)<T)).mpr (by linarith)
    linarith only [hl,show (0:ℝ) ≤ 1/(T+(R:ℝ)) by positivity]
  have hu : ((bad T M H z R).card:ℝ) ≤ 2*(H:ℝ)^3 := by
    linarith only [h,hh',mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (H:ℝ)^3)]
  exact_mod_cast hu
end
end NormPacking
end


-- Module Abundant
section
namespace NormPacking
open BoxImage Finset
open scoped Classical
noncomputable section
variable {T H M : ℕ} {x : Pt}

set_option maxHeartbeats 2800000 in
def offset (H : ℕ) : Pt := (6*H,0,0)
set_option maxHeartbeats 2800000 in
def region (M H : ℕ) (x : Pt) := move M (x + offset H)
set_option maxHeartbeats 2800000 in
def clean (T : ℕ) (x : Pt) := ∀ p : ℕ, p.Prime →
    ¬ (p:ℤ)^2 ∣ N x ∧ (p ≤ T → ¬ (p:ℤ) ∣ N x)

set_option maxHeartbeats 2800000 in
theorem window (hm : 1 ≤ M) (hh : 1 ≤ H) (hx : x ∈ B H) :
    region M H x ∈ B (8*(M*H)) ∧
    ((64*(M*H)^3:ℕ):ℤ) ≤ N (region M H x) ∧ N (region M H x) ≤ ((576*(M*H)^3:ℕ):ℤ) := by
  let Y := (M:ℤ)*H
  have hy : 1 ≤ Y := by unfold Y; exact_mod_cast (show 1 ≤ M*H by exact Nat.mul_pos hm hh)
  have hy' : 0 ≤ Y := by omega
  let t := (region M H x).1
  let u := (region M H x).2.1
  let v := (region M H x).2.2
  have h1 := (inside.mp hx).1
  have h2 := abs_le.mpr (inside.mp hx).2.1
  have h3 := abs_le.mpr (inside.mp hx).2.2
  have ht : 5*Y ≤ t ∧ t ≤ 8*Y := by
    simp only [t,region,move,offset,Prod.fst_add,Y]
    unfold Y at hy
    constructor <;> linarith only [hy,mul_le_mul_of_nonneg_left h1.1 (Int.natCast_nonneg M),
      mul_le_mul_of_nonneg_left h1.2 (Int.natCast_nonneg M)]
  have hu : |u| ≤ Y := by
    simp only [u,region,move,offset,Prod.snd_add,Prod.fst_add,add_zero,abs_mul,
      abs_of_nonneg (Int.natCast_nonneg M)]
    exact mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg M)
  have hv : |v| ≤ Y := by
    simp only [v,region,move,offset,Prod.snd_add,add_zero,abs_mul,
      abs_of_nonneg (Int.natCast_nonneg M)]
    exact mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg M)
  have ht' : |t| ≤ 8*Y := abs_le.mpr (by omega)
  have ha : |2*u^3+4*v^3-6*t*u*v| ≤ 54*Y^3 := by
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul,abs_pow,show |(2:ℤ)|=2 by decide,show |(4:ℤ)|=4 by decide,
      show |(6:ℤ)|=6 by decide]
    calc
      _ ≤ 2*Y^3+4*Y^3+6*(8*Y)*Y*Y := by gcongr
      _ = 54*Y^3 := by ring
  refine ⟨inside.mpr ?_,?_⟩
  · push_cast
    change (-(8*Y) ≤ t ∧ t ≤ 8*Y) ∧ (-(8*Y) ≤ u ∧ u ≤ 8*Y) ∧ (-(8*Y) ≤ v ∧ v ≤ 8*Y)
    have := abs_le.mp hu
    have hv' := abs_le.mp hv
    omega
  · push_cast
    change 64*Y^3 ≤ t^3+2*u^3+4*v^3-6*t*u*v ∧ t^3+2*u^3+4*v^3-6*t*u*v ≤ 576*Y^3
    have hb := abs_le.mp ha
    have ht1 := pow_le_pow_left₀ (show 0 ≤ 5*Y by omega) ht.1 3
    have ht2 := pow_le_pow_left₀ (show 0 ≤ t by omega) ht.2 3
    constructor <;> linarith only [hb.1,hb.2,ht1,ht2,show 0 ≤ Y^3 by positivity]

set_option maxHeartbeats 2800000 in
theorem goodOutside (ht : 728000 ≤ T) (hm : 1 ≤ M)
    (hM : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ T)) (hh : 1 ≤ H) (hx : x ∈ B H)
    (he : x ∉ bad T M H (offset H) (24*(M*H)^2)) : clean T (region M H x) := by
  have hy : 1 ≤ M*H := Nat.mul_pos hm hh
  have hn := (window hm hh hx).2
  intro p hp
  have hl : p ≤ T → ¬ (p:ℤ) ∣ N (region M H x) := by
    intro h h'
    rw [region,moveN] at h'
    have hd := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ((hM p hp).mpr h))
      (3*(x+offset H).1+3*M*(x+offset H).1^2-6*M*(x+offset H).2.1*(x+offset H).2.2+
        (M:ℤ)^2*N (x+offset H))
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using dvd_sub h' hd)
  refine ⟨?_,hl⟩
  intro hb
  have hp' : T < p := lt_of_not_ge (fun h => hl h (dvd_trans
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) hb))
  have hpos : 0 < N (region M H x) := lt_of_lt_of_le (by positivity) hn.1
  have he' : p^2 ≤ 576*(M*H)^3 := by exact_mod_cast (Int.le_of_dvd hpos hb).trans hn.2
  have hc : p ≤ 24*(M*H)^2 := by
    by_contra! h
    have hb' := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
    have hu : 576*(M*H)^3 ≤ (24*(M*H)^2)^2 := by
      rw [mul_pow 24,←pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
    exact hb'.not_ge (he'.trans hu)
  exact he (mem_filter.mpr ⟨hx,p,hp',by omega,hp,hb⟩)

set_option maxHeartbeats 2800000 in
/-- A single residue class supplies a positive density of squarefree norms.
The threshold and all constants are explicit. -/
theorem abundance (ht : 728000 ≤ T) (hm : 1 ≤ M)
    (hM : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ T)) (hH : 168*M^2 ≤ H) :
    6*H^3 ≤ ((B H).filter fun x => clean T (region M H x)).card := by
  have hh : 1 ≤ H := by have := Nat.one_le_pow 2 M hm; omega
  have hr : 7*(24*(M*H)^2) ≤ H^3 := by
    calc
      _ = 168*M^2*H^2 := by ring
      _ ≤ H*H^2 := Nat.mul_le_mul_right _ hH
      _ = _ := by ring
  have hb := tailBound ht (M:=M) (fun p hp h => fun e => hp.not_ge ((hM p h).mp e))
    hh (offset H) _ hr
  have hc : B H ⊆ ((B H).filter fun x => clean T (region M H x)) ∪
      bad T M H (offset H) (24*(M*H)^2) := by
    intro y hy
    apply mem_union.mpr
    by_cases he : y ∈ bad T M H (offset H) (24*(M*H)^2)
    · exact Or.inr he
    exact Or.inl (mem_filter.mpr ⟨hy,goodOutside ht hm hM hh hy he⟩)
  have hs := (card_le_card hc).trans (card_union_le _ _)
  have hu : 8*H^3 ≤ (B H).card := by
    rw [vol,show 8*H^3=(2*H)^3 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  rw [show 6*H^3 = 8*H^3 - 2*H^3 by omega,Nat.sub_le_iff_le_add]
  exact (hu.trans hs).trans (Nat.add_le_add_left hb _)

set_option maxHeartbeats 2800000 in
theorem abundantFactorial (ht : 728000 ≤ T) (hH : 168*(Nat.factorial T)^2 ≤ H) :
    6*H^3 ≤ ((B H).filter fun x => clean T (region (Nat.factorial T) H x)).card :=
  abundance ht (Nat.factorial_pos _) (fun _ hp => hp.dvd_factorial) hH

end
end NormPacking
end


-- Module Label
section
namespace NormPacking
open BoxImage Finset
open scoped Classical
noncomputable section
variable {T H M d p : ℕ} {x : Pt}

def opts (p : ℕ) : Finset (ZMod p) :=
  if h : p.Prime then @roots p ⟨h⟩ else ∅
def weight (d : ℕ) := ∏ p ∈ d.primeFactors, (opts p).card
abbrev Labels (d : ℕ) := ∀ p : ↥d.primeFactors, ↥(opts p.val)
theorem cardLabels (d : ℕ) : Fintype.card (Labels d) = weight d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact prod_attach d.primeFactors (fun p => (opts p).card)
theorem optIff (hp : p.Prime) (r : ZMod p) : r ∈ opts p ↔ r^3 = 2 := by
  rw [opts,dif_pos hp]
  let : Fact p.Prime := ⟨hp⟩
  simp [roots]

def assigned (d : ℕ) (x : Pt) (f : Labels d) : Prop :=
  ∀ p : ↥d.primeFactors, eval p.val (f p).val x = 0

theorem choiceAt (hp : p.Prime) (h5 : 5 ≤ p) (hx : (p:ℤ) ∣ N x)
    (hs : ¬ (p:ℤ)^2 ∣ N x) : ∃ r : ↥(opts p), eval p r.val x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  unfold N at hn
  push_cast at hn
  rcases classify (non23 h5).1 (non23 h5).2 hn with h|⟨r,hr,h⟩
  · have h1 : content p x := by
      unfold content
      simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using h
    have h2 : content p 0 := by simp [content]
    exact (hs (by simpa using contentDvd h1 h2)).elim
  rcases h with ⟨ht,hu⟩|⟨hl,_⟩
  · obtain ⟨a,ha,he⟩ := liftRoot h5 r hr
    have h1 : axis p a x := by
      unfold axis
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ha,ht,hu,sub_self,sub_self];exact ⟨rfl,rfl⟩
    have h2 : axis p a 0 := by simp [axis]
    exact (hs (by simpa using axisDvd he h1 h2)).elim
  · refine ⟨⟨r,(optIff hp _).mpr hr⟩,?_⟩
    change (x.1:ZMod p) + (x.2.1:ZMod p)*r+(x.2.2:ZMod p)*r^2 = 0
    unfold L at hl
    rw [mul_comm _ r,mul_comm _ (r^2)]
    exact hl

def ok (T d : ℕ) : Prop := Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → T < p

theorem label (ht : 5 ≤ T) (hs : clean T x) (hd : N x = (d:ℤ)) :
    ok T d ∧ ∃ f : Labels d, assigned d x f := by
  have hsq : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp he
    apply (hs p hp).1
    rw [hd,sq]
    exact_mod_cast he
  have hlarge : ∀ p : ℕ, p.Prime → p ∣ d → T < p := by
    intro p hp hv
    exact lt_of_not_ge fun h => (hs p hp).2 h (hd.symm ▸ Int.natCast_dvd_natCast.mpr hv)
  refine ⟨⟨hsq,hlarge⟩,?_⟩
  have h : ∀ p : ↥d.primeFactors, ∃ r : ↥(opts p.val), eval p.val r.val x = 0 := by
    intro p
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp p.property
    exact choiceAt hp (ht.trans (hlarge _ hp hv).le)
      (by rw [hd];exact Int.natCast_dvd_natCast.mpr hv) (hs _ hp).1
  choose f hf using h
  exact ⟨f,hf⟩

theorem diffDvd {x y : Pt} (hd : Squarefree d) {f : Labels d}
    (hx : assigned d x f) (hy : assigned d y f) : (d:ℤ) ∣ N (x-y) := by
  rw [Int.natCast_dvd]
  by_cases h0 : (N (x-y)).natAbs = 0
  · rw [h0]; exact dvd_zero _
  apply (Nat.prod_primeFactors_of_squarefree hd) ▸
    (show (∏ p ∈ d.primeFactors,p) ∣ (N (x-y)).natAbs from ?_)
  apply (Nat.prod_primeFactors_dvd_iff h0).mpr
  intro p hp
  have hg := Nat.prime_of_mem_primeFactors hp
  refine Nat.mem_primeFactors.mpr ⟨hg,?_,h0⟩
  let i : ↥d.primeFactors := ⟨p,hp⟩
  let r : ZMod p := (f i).val
  have hr : r^3=2 := (optIff hg r).mp (f i).property
  have hu : eval p r (x-y) = 0 := by
    rw [show eval p r (x-y) = eval p r x - eval p r y by
      simp only [eval,Prod.fst_sub,Prod.snd_sub,Int.cast_sub];ring]
    exact sub_eq_zero.mpr ((hx i).trans (hy i).symm)
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold N;push_cast
  exact (OMA.R_mo_474015_R1_H2_R1.normIdentity _ _ _ r hr hu).1

theorem levelCount (ht : 5 ≤ T) (h0 : 0 < d) (h : d ≤ 13*H^3)
    (S : Finset Pt) (hs : S ⊆ B H) (hc : ∀ x ∈ S, clean T x ∧ N x = d) :
    S.card*d ≤ weight d * (13000*H^3) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨x0,hx0⟩ := hne
    have hsq := (label ht (hc x0 hx0).1 (hc x0 hx0).2).1.1
    let F := fun f : Labels d => S.filter (fun x => assigned d x f)
    have hu : S ⊆ univ.biUnion F := by
      intro x hx
      obtain ⟨_,f,hf⟩ := label ht (hc x hx).1 (hc x hx).2
      exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨hx,hf⟩⟩
    apply (Nat.mul_le_mul_right d ((card_le_card hu).trans card_biUnion_le)).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _f : Labels d, 13000*H^3 := by
        refine sum_le_sum fun f _ => pack h0 h _ ((filter_subset _ S).trans hs) ?_
        intro x hx y hy
        exact diffDvd hsq (mem_filter.mp hx).2 (mem_filter.mp hy).2
      _ = _ := by rw [sum_const,card_univ,smul_eq_mul,cardLabels]
  · simp [not_nonempty_iff_eq_empty.mp hne]

end
end NormPacking
end


-- Module Mass
section
namespace NormPacking
open BoxImage Finset
open scoped Classical
noncomputable section
variable {T M H : ℕ}

set_option maxHeartbeats 2800000 in
/-- A root-count lower weight for the Selberg normalizing sum. -/
def g (T d : ℕ) : ℝ := if ok T d then (weight d:ℝ)/d else 0
set_option maxHeartbeats 2800000 in
def G (T D : ℕ) : ℝ := ∑ d ∈ Iic D, g T d

set_option maxHeartbeats 2800000 in
theorem gnonneg (T d : ℕ) : 0 ≤ g T d := by unfold g; split <;> positivity

set_option maxHeartbeats 2800000 in
theorem Gmono {U V : ℕ} (h : U ≤ V) : G T U ≤ G T V := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun _ hd => mem_Iic.mpr ((mem_Iic.mp hd).trans h)
  · exact fun _ _ _ => gnonneg _ _

set_option maxHeartbeats 2800000 in
theorem merge {U V : ℕ} (h : U ≤ V) :
    G T V = G T U + ∑ d ∈ Ioc U V, g T d := by
  have he : Iic V = Iic U ∪ Ioc U V := by ext; simp; omega
  have hdis : Disjoint (Iic U) (Ioc U V) := by
    rw [disjoint_left]
    intro d hd hu; exact (mem_Ioc.mp hu).1.not_ge (mem_Iic.mp hd)
  unfold G
  rw [he,sum_union hdis]

set_option maxHeartbeats 2800000 in
theorem injRegion (hm : 1 ≤ M) (H : ℕ) : Function.Injective (region M H) := by
  have h0 : (M:ℤ) ≠ 0 := by omega
  intro x y he
  simp only [region,move,Prod.mk.injEq,add_right_inj,mul_right_inj' h0] at he
  exact add_right_cancel (b:=offset H) (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))

set_option maxHeartbeats 2800000 in
theorem levelReal {d R : ℕ} (ht : 5 ≤ T) (hd : 0 < d) (hr : d ≤ 13*R^3)
    (S : Finset Pt) (hs : S ⊆ B R) (hc : ∀ x ∈ S, clean T x ∧ N x = d) :
    (S.card:ℝ) ≤ g T d * (13000*(R:ℝ)^3) := by
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hg := (label ht (hc x hx).1 (hc x hx).2).1
    have ha : (S.card:ℝ)*d ≤ weight d * (13000*(R:ℝ)^3) := by
      exact_mod_cast levelCount ht hd hr S hs hc
    rw [g,if_pos hg,div_mul_eq_mul_div]
    exact (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr ha
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact mul_nonneg (gnonneg _ _) (by positivity)

set_option maxHeartbeats 2800000 in
theorem slice (ht : 728000 ≤ T) (hm : 1 ≤ M)
    (hM : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ T)) (hH : 168*M^2 ≤ H)
    (U : ℕ) (hu : U < 64*(M*H)^3) :
    6 ≤ (∑ d ∈ Ioc U (576*(M*H)^3), g T d) * (6656000*(M:ℝ)^3) := by
  let S := ((B H).filter fun x => clean T (region M H x)).image (region M H)
  let I := Ioc U (576*(M*H)^3)
  let R := 8*(M*H)
  have hh : 1 ≤ H := by have := Nat.one_le_pow 2 M hm;omega
  have hs : 6*H^3 ≤ S.card := by
    unfold S
    rw [card_image_of_injective _ (injRegion hm H)]
    exact abundance ht hm hM hH
  have hc : ∀ y ∈ S, y ∈ B R ∧ clean T y ∧ 0 ≤ N y ∧ (N y).natAbs ∈ I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨he,hl,hu'⟩ := window hm hh hx
    have hn : 0 ≤ N (region M H x) := (Int.natCast_nonneg _).trans hl
    refine ⟨he,hp,hn,mem_Ioc.mpr ?_⟩
    omega
  let f := fun x => (N x).natAbs
  have hc' : ((S.card):ℝ) ≤ (∑ d ∈ I, g T d) * (13000*(R:ℝ)^3) := by
    have hf := sum_fiberwise_of_maps_to (s:=S) (t:=I) (g:=f) (fun y h => (hc y h).2.2.2)
      (fun _ => (1:ℝ))
    rw [sum_const,nsmul_eq_mul,mul_one] at hf
    rw [←hf,sum_mul]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
    have hd' : d ≤ 13*R^3 := by
      unfold R
      rw [mul_pow 8]
      linarith only [hd2,show 0 ≤ (M*H)^3 by omega]
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply levelReal (by omega) (by omega) hd' _
    · exact fun y hy => (hc y (mem_filter.mp hy).1).1
    · intro y hy
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have ht' := hc y hy
      unfold f at hy'
      exact ⟨ht'.2.1,by omega⟩
  have he : 6*(H:ℝ)^3 ≤ (∑ d ∈ I, g T d) * (13000*(R:ℝ)^3) :=
    le_trans (by exact_mod_cast hs) hc'
  have hh' : 0 < (H:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ)^3)
  unfold R at he
  push_cast at he
  unfold I at he
  linarith only [he]

end
end NormPacking
end


-- Module Growth
section
/- Lower bound for the squarefree root weight, without a number field
   zeta function, a prime ideal theorem, or a density hypothesis. -/
namespace NormPacking
open BoxImage Finset Filter
open scoped Classical
noncomputable section
variable {T M H : ℕ}

theorem geometricGrowth (ht : 728000 ≤ T) (hm : 1 ≤ M)
    (hM : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ T)) (hH : 168*M^2 ≤ H) (n : ℕ) :
    6*(n:ℝ) ≤ G T (576*(M*H)^3*27^n) * (6656000*(M:ℝ)^3) := by
  have hh : 1 ≤ H := by have := Nat.one_le_pow 2 M hm;omega
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    exact mul_nonneg (sum_nonneg (fun d _ => gnonneg _ _)) (by positivity)
  | succ n ih =>
    let U := 576*(M*H)^3*27^n
    let V := 576*(M*H)^3*27^(n+1)
    let h := H*3^(n+1)
    have hl : 168*M^2 ≤ h := hH.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have he : (M*h)^3 = (M*H)^3*27^(n+1) := by
      unfold h;rw [← mul_assoc,mul_pow,←pow_mul,mul_comm (n+1),pow_mul,show (3:ℕ)^3=27 by decide]
    have he' : V = 576*(M*h)^3 := by rw [he];unfold V; ring
    have hu : U < 64*(M*h)^3 := by
      rw [he,pow_succ 27]
      unfold U
      have hp : 0 < (M*H)^3*27^n := by positivity
      linarith only [hp]
    have hle : U ≤ V := by rw [he']; omega
    have hs := slice ht hm hM hl U hu
    rw [←he'] at hs
    rw [Nat.cast_succ,merge hle]
    change 6*(n:ℝ) ≤ G T U * (6656000*(M:ℝ)^3) at ih
    linarith only [hs,ih]

theorem rootLog (ht : 728000 ≤ T) (hm : 1 ≤ M)
    (hM : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ T)) (D : ℕ)
    (hD : (27*(576*(M*(168*M^2))^3))^2 ≤ D) :
    3*Real.log D ≤ G T D * (6656000*(M:ℝ)^3*Real.log 27) := by
  let A := 576*(M*(168*M^2))^3
  change (27*A)^2 ≤ D at hD
  have ha : 0 < A := by unfold A; positivity
  have he : A ≤ D := by nlinarith
  have h0 : D / A ≠ 0 := (Nat.div_pos he ha).ne'
  let n := Nat.log 27 (D/A)
  have hl : A*27^n ≤ D := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp (Nat.pow_log_le_self 27 h0)
  have hu : D < A*27^(n+1) := by
    have hh : D / A < 27^(n+1) :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 27) h0).mp (Nat.lt_succ_self n)
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp hh
  have h1 := geometricGrowth ht hm hM (H:=168*M^2) le_rfl n
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (Gmono (T:=T) hl) (by positivity))
  have h3 : 0 < Real.log 27 := Real.log_pos (by norm_num)
  have ha' : 0 < (A:ℝ) := by positivity
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (lt_of_lt_of_le ha he)
  have h4 : Real.log ((27*(A:ℝ))^2) ≤ Real.log D := by
    exact Real.log_le_log (by positivity) (by exact_mod_cast hD)
  have h5 : Real.log D ≤ Real.log ((A:ℝ)*27^(n+1)) :=
    Real.log_le_log hd' (by exact_mod_cast hu.le)
  rw [Real.log_pow,Real.log_mul (by norm_num) ha'.ne'] at h4
  rw [Real.log_mul ha'.ne' (by positivity),Real.log_pow] at h5
  push_cast at h4 h5
  linarith only [h4,h5,mul_le_mul_of_nonneg_right h2 h3.le]

theorem normalization (T : ℕ) (ht : 728000 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, c * Real.log D ≤ G T D := by
  let M := Nat.factorial T
  have hm : 1 ≤ M := Nat.factorial_pos _
  let b : ℝ := 6656000*(M:ℝ)^3*Real.log 27
  have hb : 0 < b := by
    have : 0 < Real.log 27 := Real.log_pos (by norm_num)
    unfold b; positivity
  refine ⟨3/b,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((27*(576*(M*(168*M^2))^3))^2)] with D hD
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hb).mpr (rootLog ht hm (fun _ hp => hp.dvd_factorial) D hD)

end
end NormPacking
end


-- Module Planes
section
namespace NormPacking
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) := ZMod p × ZMod p × ZMod p
def E (r : ZMod p) (x : Space p) := x.1+x.2.1*r+x.2.2*r^2
def Z (p : ℕ) [Fact p.Prime] := (univ : Finset (Space p)).filter fun x =>
    x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2=0
def planeSet (r : ZMod p) := (univ : Finset (Space p)).filter fun x => E r x = 0

theorem totalSpace (p : ℕ) [Fact p.Prime] : Fintype.card (Space p) = p^3 := by
  simp only [Space,Fintype.card_prod,ZMod.card];ring
theorem nonfull (p : ℕ) [Fact p.Prime] : (Z p).card < p^3 := by
  rw [←totalSpace,←card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,?_⟩
  intro h
  have hf := (mem_filter.mp (h (mem_univ ((1,0,0) : Space p)))).2
  simp at hf

theorem sizePlane (r : ZMod p) : (planeSet r).card = p^2 := by
  let f := fun z : ZMod p × ZMod p => (-(z.1*r+z.2*r^2),z.1,z.2)
  have hh : planeSet r = univ.image f := by
    ext x;rw [mem_image,planeSet,mem_filter]
    constructor
    · intro h
      have he : x.1 = -(x.2.1*r+x.2.2*r^2) := by
        apply eq_neg_of_add_eq_zero_left
        rw [←add_assoc];exact h.2
      exact ⟨x.2,mem_univ _,Prod.ext he.symm rfl⟩
    · rintro ⟨z,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      simp only [E,f]; ring
  rw [hh,card_image_of_injective _ (show Function.Injective f by
    exact fun x y h => congrArg Prod.snd h),card_univ,Fintype.card_prod,ZMod.card,sq]

theorem meetPlane {r s : ZMod p} (hn : r ≠ s) :
    ((planeSet r) ∩ (planeSet s)).card ≤ p := by
  have hc : (univ : Finset (ZMod p)).card = p := by rw [card_univ,ZMod.card]
  apply le_trans _ hc.le
  apply card_le_card_of_injOn (fun x : Space p => x.2.2)
  · exact fun _ _ => mem_univ _
  rintro ⟨t,u,v⟩ hx ⟨w,y,z⟩ hy he
  change v = z at he
  subst z
  change (t,u,v) ∈ planeSet r ∩ planeSet s at hx
  change (w,y,v) ∈ planeSet r ∩ planeSet s at hy
  obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
  obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
  have hx : t+u*r+v*r^2=0 ∧ t+u*s+v*s^2=0 :=
    ⟨(mem_filter.mp hx1).2,(mem_filter.mp hx2).2⟩
  have hy : w+y*r+v*r^2=0 ∧ w+y*s+v*s^2=0 :=
    ⟨(mem_filter.mp hy1).2,(mem_filter.mp hy2).2⟩
  have hu : u=y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r-s)*(u-y)=0 from ?_)).resolve_left (sub_ne_zero.mpr hn)
    linear_combination hx.1 - hx.2 - hy.1 + hy.2
  subst y
  have ht : t=w := by linear_combination hx.1-hy.1
  subst w; rfl

def indicator (r : ZMod p) (x : Space p) : ℝ := if x ∈ planeSet r then 1 else 0
def mult (p : ℕ) [Fact p.Prime] (x : Space p) := ∑ r ∈ opts p, indicator r x

theorem moments (p : ℕ) [Fact p.Prime] :
    (∑ x : Space p, mult p x) = (opts p).card*(p:ℝ)^2 ∧
    (∑ x : Space p, (mult p x)^2) ≤ (opts p).card*p*((p:ℝ)+(opts p).card) := by
  have h1 (r : ZMod p) : ∑ x : Space p, indicator r x = (p:ℝ)^2 := by
    unfold indicator
    rw [sum_boole]
    simp [sizePlane]
  have h2 (r s : ZMod p) :
      ∑ x : Space p, indicator r x * indicator s x ≤ (if r=s then (p:ℝ)^2 else 0) + p := by
    have he : ∑ x : Space p, indicator r x*indicator s x =
        (((planeSet r) ∩ (planeSet s)).card:ℝ) := by
      have hx (x : Space p) : indicator r x*indicator s x =
          if x ∈ planeSet r ∩ planeSet s then (1:ℝ) else 0 := by
        by_cases h : x ∈ planeSet r <;> by_cases k : x ∈ planeSet s <;> simp [indicator,h,k]
      simp_rw [hx]
      rw [sum_boole,show (univ.filter fun x => x ∈ planeSet r ∩ planeSet s) = planeSet r ∩ planeSet s by ext;simp]
    rw [he]
    by_cases h : r=s
    · subst s;rw [if_pos rfl,inter_self,sizePlane,Nat.cast_pow]; simp
    · rw [if_neg h,zero_add]
      exact_mod_cast meetPlane h
  constructor
  · unfold mult;rw [sum_comm]
    simp [h1]
  unfold mult
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _r ∈ opts p, ((p:ℝ)*p+(opts p).card*p) := by
      apply sum_le_sum
      intro r hr
      rw [sum_comm]
      apply (sum_le_sum (s:=opts p) (fun s _ => h2 r s)).trans
      rw [sum_add_distrib]
      simp [hr,sq]
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem localRatio (p : ℕ) [Fact p.Prime] :
    ((opts p).card:ℝ)/p ≤ (Z p).card/((p:ℝ)^3-(Z p).card) := by
  have hz (x : Space p) (h : x ∉ Z p) : mult p x = 0 := by
    apply sum_eq_zero
    intro r hr
    apply if_neg
    intro he
    have ha := (optIff (Fact.out : p.Prime) r).mp hr
    exact h (mem_filter.mpr ⟨mem_univ _,(OMA.R_mo_474015_R1_H2_R1.normIdentity
        x.1 x.2.1 x.2.2 r ha (mem_filter.mp he).2).1⟩)
  have hu := sum_mul_sq_le_sq_mul_sq (univ : Finset (Space p))
    (fun x => if x ∈ Z p then (1:ℝ) else 0) (mult p)
  have he (x : Space p) : (if x ∈ Z p then (1:ℝ) else 0)*mult p x = mult p x := by
    by_cases h : x ∈ Z p
    · simp [h]
    · simp [h,hz x h]
  have hi (x : Space p) : (if x ∈ Z p then (1:ℝ) else 0)^2 =
      if x ∈ Z p then (1:ℝ) else 0 := by split <;> norm_num
  simp_rw [he,hi] at hu
  rw [sum_boole,(moments p).1] at hu
  have hcard : (univ.filter fun x => x ∈ Z p) = Z p := by ext;simp
  rw [hcard] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left (moments p).2 (Nat.cast_nonneg _))
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : ((Z p).card:ℝ) < (p:ℝ)^3 := by exact_mod_cast nonfull p
  rw [div_le_div_iff₀ hp (sub_pos.mpr ha)]
  by_cases h : (opts p).card = 0
  · simp [h];positivity
  have hr : (0:ℝ) < (opts p).card := by exact_mod_cast Nat.pos_of_ne_zero h
  apply le_of_mul_le_mul_left _ (mul_pos hr hp)
  linarith only [ht]

end
end NormPacking
end


-- Module SieveMass
section
namespace NormPacking
open Finset Filter
open scoped Classical
noncomputable section

/-- The odds of a singular norm, over triples modulo a prime. -/
def eta (p : ℕ) : ℝ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    (Z p).card/((p:ℝ)^3-(Z p).card)
  else 0

def sieveSum (D : ℕ) : ℝ :=
  ∑ d ∈ (Iic D).filter (ok 26), ∏ p ∈ d.primeFactors, eta p

theorem ratio (p : ℕ) (hp : p.Prime) : ((opts p).card:ℝ)/p ≤ eta p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [eta,dif_pos hp]
  exact localRatio p

theorem compareSieve (D : ℕ) : G 728000 D ≤ sieveSum D := by
  unfold G sieveSum
  rw [sum_filter]
  refine sum_le_sum fun d _ => ?_
  by_cases h : ok 728000 d
  · have h26 : ok 26 d :=
      ⟨h.1,fun p hp hpd => lt_trans (by norm_num) (h.2 p hp hpd)⟩
    rw [g,if_pos h,if_pos h26]
    calc
      (weight d:ℝ)/d = ∏ p ∈ d.primeFactors, ((opts p).card:ℝ)/p := by
        rw [prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h.1]
        rfl
      _ ≤ _ := prod_le_prod (fun p _ => by positivity)
        (fun p hp => ratio p (Nat.prime_of_mem_primeFactors hp))
  · rw [g,if_neg h]
    split
    · refine prod_nonneg fun p hp => ?_
      exact le_trans (by positivity) (ratio p (Nat.prime_of_mem_primeFactors hp))
    · exact le_rfl

/-- Logarithmic size of the normalizing sum for the norm sieve. -/
theorem selbergLower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, c * Real.log D ≤ sieveSum D := by
  obtain ⟨c,hc,h⟩ := normalization 728000 le_rfl
  exact ⟨c,hc,h.mono (fun D hD => hD.trans (compareSieve D))⟩

end
end NormPacking
end


-- Module Weights
section
namespace NormTest
open Finset BoxImage NormPacking CosRoute Real
open scoped Classical
noncomputable section

def indices (D : ℕ) := (Iic D).filter (ok 26)
def mass (d : ℕ) := ∏ p ∈ d.primeFactors, eta p
def atom (d : ℕ) (x : Pt) : ℝ :=
  ∏ p ∈ d.primeFactors, if (p:ℤ) ∣ N x then (-1:ℝ) else eta p
def raw (D : ℕ) (x : Pt) := (∑ d ∈ indices D, atom d x)^2
def weight (D : ℕ) (U : Finset Pt) (x : Pt) :=
  if x ∈ U then raw D x / (sieveSum D)^2 else 0

theorem covers {D P i : ℕ} {x : Pt} {b : ℤ}
    (hd : D^200 ≤ P) (h : admissible P i x b) : raw D x = (sieveSum D)^2 := by
  obtain ⟨g,m,_,_,hg,hm,hm',hf,_⟩ := h
  change N x = (g:ℤ)*m at hf
  unfold raw sieveSum
  apply congrArg (fun z : ℝ => z^2)
  apply sum_congr rfl
  intro d hdd
  obtain ⟨hd',hs⟩ := mem_filter.mp hdd
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpr,hp',hd0⟩ := Nat.mem_primeFactors.mp hp
  have hl := hs.2 p hpr hp'
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hp').trans (mem_Iic.mp hd')
  apply if_neg
  intro hv
  rw [hf] at hv
  rcases (Nat.prime_iff_prime_int.mp hpr).dvd_or_dvd hv with h1|h2
  · exact hg p hpr.two_le ((Nat.pow_le_pow_left hle _).trans hd) (Int.natCast_dvd_natCast.mp h1)
  · have := Nat.le_of_dvd (show 0 < m.natAbs by omega) (Int.natCast_dvd.mp h2)
    rw [←Int.natCast_natAbs] at hm'
    omega

theorem expansion (D : ℕ) (S : Finset Pt) (a : Pt → ℝ) :
    ∑ x ∈ S, raw D x * a x =
    ∑ d ∈ indices D, ∑ e ∈ indices D, ∑ x ∈ S, atom d x * atom e x * a x := by
  unfold raw
  simp only [sq, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun d _ => sum_comm)

def Diagonal (C : ℝ) (P H D : ℕ) : Prop :=
  ∀ d ∈ indices D, ∀ e ∈ indices D,
    ∑ x ∈ B H, atom d x * atom e x ≤
      (if d=e then C*P*mass d else 0) + C*P/((D:ℝ)+1)^2

def Oscillatory (C : ℝ) (P K D : ℕ) (U : Finset Pt) (f : Pt → ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ K → ∀ d ∈ indices D, ∀ e ∈ indices D,
    ∑ x ∈ U, atom d x * atom e x * cos (h*f x) ≤
      C * (P:ℝ)^(1-1/500:ℝ) / ((D:ℝ)+1)^2

variable {D P H K : ℕ} {C : ℝ}
theorem pairBudget {z : ℝ} (hz : 0 ≤ z) (D : ℕ) :
    (∑ _d ∈ indices D, ∑ _e ∈ indices D, z/((D:ℝ)+1)^2) ≤ z := by
  have hx : (indices D).card ≤ D+1 := by
    unfold indices
    simpa using (card_filter_le (Iic D) (ok 26))
  have hy : ((indices D).card:ℝ) ≤ (D:ℝ)+1 := by exact_mod_cast hx
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,←sq,←mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm z]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2) hz)

theorem mean (hc : 0 ≤ C) (h : Diagonal C P H D) :
    ∑ x ∈ B H, raw D x ≤ C*P*sieveSum D + C*P := by
  have hx := expansion D (B H) (fun _ => 1)
  simp only [mul_one] at hx
  rw [hx]
  apply (sum_le_sum (fun d hd => sum_le_sum (fun e he => h d hd e he))).trans
  simp only [sum_add_distrib]
  apply add_le_add _ (pairBudget (mul_nonneg hc (Nat.cast_nonneg P)) D)
  have he : sieveSum D = ∑ d ∈ indices D, mass d := rfl
  rw [he,mul_sum]
  refine sum_le_sum fun d hd => ?_
  simp [hd]

theorem weighted (hc : 0 ≤ C) (hs : 1 ≤ sieveSum D) {U : Finset Pt}
    (hu : U ⊆ B H) {f : Pt → ℝ} (h : Oscillatory C P K D U f)
    {j : ℕ} (hj : 1 ≤ j) (hk : j ≤ K) :
    ∑ x ∈ B H, weight D U x * cos (j*f x) ≤ C*(P:ℝ)^(1-1/500:ℝ) := by
  have he : ∑ x ∈ B H, weight D U x * cos (j*f x) =
      (∑ x ∈ U, raw D x * cos (j*f x))/(sieveSum D)^2 := by
    unfold weight
    simp only [ite_mul,zero_mul,div_mul_eq_mul_div]
    rw [←sum_filter,show ((B H).filter fun x => x ∈ U) = U by ext x; simp;exact fun a => hu a,
      sum_div]
  rw [he,expansion]
  have hp : 0 ≤ C*(P:ℝ)^(1-1/500:ℝ) := by positivity
  have hs' : 0 < sieveSum D := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  apply (sum_le_sum (fun d hd => sum_le_sum (fun e he => h j hj hk d hd e he))).trans
  exact (pairBudget hp D).trans (le_mul_of_one_le_right hp (one_le_pow₀ hs))

theorem unweighted (hc : 0 ≤ C) (hs : 1 ≤ sieveSum D) (U : Finset Pt) (h : Diagonal C P H D) :
    ∑ x ∈ B H, weight D U x ≤ 2*C*P/sieveSum D := by
  have hp : 0 < sieveSum D := by linarith
  apply le_trans (b:=∑ x ∈ B H, raw D x/(sieveSum D)^2)
  · apply sum_le_sum
    intro x _
    unfold weight raw
    split
    · exact le_rfl
    · positivity
  rw [←sum_div,div_le_div_iff₀ (by positivity) hp]
  have he : C*P ≤ C*P*sieveSum D := le_mul_of_one_le_right (by positivity) hs
  have h1 : ∑ x ∈ B H, raw D x ≤ 2*C*P*sieveSum D := by linarith only [mean hc h,he]
  exact (mul_le_mul_of_nonneg_right h1 hp.le).trans_eq (by ring)
end
end NormTest
end


-- Module Spread
section
namespace NormTest
open BoxImage Finset NormPacking
open scoped Classical
noncomputable section

theorem spread {A : Type} [AddCommGroup A] [Fintype A] (π : Pt → A)
    (ha : ∀ x y, π (x+y) = π x + π y) {m : ℕ}
    (hs : ∀ a, ∃ y ∈ B m, π y = a) (H : ℕ) (g : A → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (Fintype.card A:ℝ) * (∑ x ∈ B H, g (π x)) ≤ ((B (H+m)).card:ℝ) * ∑ a, g a := by
  choose rep hr using hs
  let f := fun z : Pt × A => (z.1 + rep z.2, π z.1)
  let T := B H ×ˢ (univ : Finset A)
  have hf : Set.InjOn f T := by
    rintro ⟨x,a⟩ _ ⟨y,b⟩ _ e
    have he : x+rep a = y+rep b := congrArg Prod.fst e
    have he' : π x = π y := congrArg Prod.snd e
    have hh := congrArg π he
    rw [ha,ha,he',(hr a).2,(hr b).2] at hh
    have := add_left_cancel hh
    subst b
    exact Prod.ext (add_right_cancel he) rfl
  have ht : T.image f ⊆ B (H+m) ×ˢ univ := by
    intro y hy
    obtain ⟨⟨x,a⟩,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨Badd (mem_product.mp hx).1 (hr _).1,mem_univ _⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun z : Pt × A => g z.2) ht (fun z _ _ => hg z.2)
  rw [sum_image hf] at hl
  unfold T at hl
  rw [sum_product,sum_product] at hl
  simp only [f,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at hl
  exact hl

variable {S : Finset ℕ}
def modulus (S : Finset ℕ) := ∏ p ∈ S,p
abbrev Ambient (S : Finset ℕ) := ∀ p : ↥S, Space p.val
def red (S : Finset ℕ) (x : Pt) : Ambient S := fun p =>
  ((x.1:ZMod p.val),(x.2.1:ZMod p.val),(x.2.2:ZMod p.val))

theorem redAdd (S : Finset ℕ) (x y : Pt) : red S (x+y) = red S x + red S y := by
  funext p
  simp [red]

theorem smallLift (hs : ∀ p ∈ S, Nat.Prime p) (v : ∀ p : ↥S, ZMod p.val) :
    ∃ z : ℤ, -(modulus S:ℤ) ≤ z ∧ z ≤ (modulus S:ℤ) ∧ ∀ p : ↥S, (z:ZMod p.val) = v p := by
  let a (p : ℕ) := if h : p ∈ S then (v ⟨p,h⟩).val else 0
  have h0 : ∀ p ∈ S, id p ≠ 0 := fun p hp => (hs _ hp).ne_zero
  have hh : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime (id p) (id q)) :=
    fun p hp q hq e => (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr e
  let z := Nat.chineseRemainderOfFinset a id S h0 hh
  have hz : z.val < modulus S := Nat.chineseRemainderOfFinset_lt_prod a id h0 hh
  refine ⟨(z.val:ℤ),by omega,by omega,?_⟩
  intro p
  let _ : NeZero p.val := ⟨(hs _ p.property).ne_zero⟩
  have he : (z.val:ZMod p.val) = (a p.val:ZMod p.val) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (z.property _ p.property)
  rw [Int.cast_natCast,he]
  simp [a,p.property]

theorem complete (hs : ∀ p ∈ S, Nat.Prime p) (v : Ambient S) :
    ∃ y ∈ B (modulus S), red S y = v := by
  obtain ⟨t,ht1,ht2,ht⟩ := smallLift hs fun p => (v p).1
  obtain ⟨u,hu1,hu2,hu⟩ := smallLift hs fun p => (v p).2.1
  obtain ⟨w,hw1,hw2,hw⟩ := smallLift hs fun p => (v p).2.2
  refine ⟨(t,u,w),inside.mpr ⟨⟨ht1,ht2⟩,⟨hu1,hu2⟩,hw1,hw2⟩,?_⟩
  funext p
  exact Prod.ext (ht p) (Prod.ext (hu p) (hw p))

end
end NormTest
end


-- Module Center
section
namespace NormTest
open NormPacking Finset
open Polynomial hiding eta
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cubicFiber (u v : ZMod p) :
    (univ.filter fun t : ZMod p => t^3+2*u^3+4*v^3-6*t*u*v=0).card ≤ 3 := by
  let q := C (-(6*u*v))*X + C (2*u^3+4*v^3)
  let f := X^3 + q
  have hq : q.natDegree ≤ 1 := by
    unfold q
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X]
    · rw [natDegree_C];decide
  have hf : f.natDegree = 3 := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];omega),natDegree_X_pow]
  have hn : f ≠ 0 := by intro e;rw [e,natDegree_zero] at hf; omega
  have hs : (univ.filter fun t : ZMod p => t^3+2*u^3+4*v^3-6*t*u*v=0) ⊆ f.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,IsRoot.def]
    simp [f,q]
    linear_combination (mem_filter.mp ht).2
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans hf.le))

theorem cubicSize (p : ℕ) [Fact p.Prime] : (Z p).card ≤ 3*p^2 := by
  let f := fun x : Space p => x.2
  have he := sum_fiberwise_of_maps_to (s:=Z p) (t:=univ) (g:=f) (fun _ _ => mem_univ _)
    (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [← he]
  calc
    _ ≤ ∑ _ : ZMod p × ZMod p, (3:ℕ) := by
      refine sum_le_sum ?_
      rintro ⟨u,v⟩ _
      apply le_trans _ (cubicFiber u v)
      apply card_le_card_of_injOn (fun x : Space p => x.1)
      · rintro ⟨t,u',v'⟩ hx
        have h0 := (mem_filter.mp (mem_filter.mp hx).1).2
        have he := (mem_filter.mp hx).2
        change (u',v')=(u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact mem_filter.mpr ⟨mem_univ _,h0⟩
      · intro x hx y hy hxy
        exact Prod.ext hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,ZMod.card];ring

theorem etaBound (hp : 26 < p) : 0 ≤ eta p ∧ eta p ≤ 1 := by
  rw [eta,dif_pos (Fact.out : p.Prime)]
  have he : (0:ℝ) < (p:ℝ)^3 - (Z p).card :=
    sub_pos.mpr (by exact_mod_cast nonfull p)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) he.le
  rw [div_le_iff₀ he]
  have hu : ((Z p).card:ℝ) ≤ 3*(p:ℝ)^2 := by exact_mod_cast cubicSize p
  have hh : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  linarith only [hu,mul_le_mul_of_nonneg_right hh (sq_nonneg (p:ℝ))]

def centered (p : ℕ) (x : Space p) : ℝ :=
  if x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2=0 then -1 else eta p

theorem centeredAbs (hp : 26 < p) (x : Space p) : |centered p x| ≤ 1 := by
  unfold centered
  split
  · norm_num
  · rw [abs_of_nonneg (etaBound hp).1]; exact (etaBound hp).2

theorem exactLocal (p : ℕ) [Fact p.Prime] :
    (∑ x : Space p, centered p x) = 0 ∧
    (∑ x : Space p, centered p x * centered p x) = Fintype.card (Space p) * eta p := by
  have hd : 0 < (p:ℝ)^3 - (Z p).card := sub_pos.mpr (by exact_mod_cast nonfull p)
  have he : eta p * ((p:ℝ)^3 - (Z p).card) = (Z p).card := by
    rw [eta,dif_pos (Fact.out : p.Prime)]
    exact div_mul_cancel₀ _ hd.ne'
  have h1 (x : Space p) : centered p x =
      eta p - (if x ∈ Z p then (1:ℝ) else 0)*(1+eta p) := by
    simp only [centered,Z,mem_filter,mem_univ,true_and];split <;> ring
  have h2 (x : Space p) : centered p x * centered p x =
      eta p ^ 2 + (if x ∈ Z p then (1:ℝ) else 0)*(1-eta p^2) := by
    simp only [centered,Z,mem_filter,mem_univ,true_and];split <;> ring
  have hb : (∑ x : Space p, if x ∈ Z p then (1:ℝ) else 0) = (Z p).card := by
    rw [sum_boole,show (univ.filter fun x => x ∈ Z p) = Z p by ext;simp]
  constructor
  · simp_rw [h1]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,hb,card_univ,totalSpace,Nat.cast_pow]
    linarith only [he]
  · simp_rw [h2]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,hb,card_univ,totalSpace,Nat.cast_pow]
    linarith only [he,congrArg (fun z => z * eta p) he]
end
end NormTest
end


-- Module Tensor
section
namespace NormTest
open Finset NormPacking BoxImage
open scoped Classical
noncomputable section
variable {d e p : ℕ} {S : Finset ℕ}

def pick (d p : ℕ) (y : Space p) := if p ∈ d.primeFactors then centered p y else 1
def block (d e : ℕ) (y : Ambient S) :=
  ∏ i : ↥S, pick d i.val (y i)*pick e i.val (y i)

theorem atomProd (hd : d.primeFactors ⊆ S) (x : Pt) :
    (∏ i : ↥S, pick d i.val (red S x i)) = atom d x := by
  let q := fun p : ℕ => if p ∈ d.primeFactors then
    (if (p:ℤ) ∣ N x then (-1:ℝ) else eta p) else 1
  calc
    _ = ∏ i : ↥S, q i.val := by
      apply prod_congr rfl
      intro i _
      unfold q pick centered
      have ht : (red S x i).1^3+2*(red S x i).2.1^3+4*(red S x i).2.2^3-
          6*(red S x i).1*(red S x i).2.1*(red S x i).2.2=0 ↔ (i.val:ℤ) ∣ N x := by
        rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
        unfold N;push_cast;rfl
      by_cases h : (i.val:ℤ) ∣ N x
      · rw [if_pos (ht.mpr h),if_pos h]
      · rw [if_neg (mt ht.mp h),if_neg h]
    _ = ∏ p ∈ S, q p := prod_attach S q
    _ = ∏ p ∈ d.primeFactors, q p := (prod_subset hd (fun p _ hp => if_neg hp)).symm
    _ = _ := prod_congr rfl (fun p hp => if_pos hp)

theorem blockAbs (hs : ∀ p ∈ S, p.Prime ∧ 26 < p) (d e : ℕ)
    (y : Ambient S) : |block d e y| ≤ 1 := by
  unfold block
  rw [abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) ?_
  intro i _
  have hi := hs _ i.property
  let _ : Fact i.val.Prime := ⟨hi.1⟩
  have h (b : ℕ) : |pick b i.val (y i)| ≤ 1 := by
    unfold pick
    split
    · exact centeredAbs hi.2 _
    · norm_num
  rw [abs_mul]
  exact (mul_le_mul (h d) (h e) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem blockMean [∀ i : ↥S, Fact i.val.Prime] (hd : Squarefree d) (he : Squarefree e)
    (hS : S = d.primeFactors ∪ e.primeFactors) :
    (∑ y : Ambient S, block d e y) =
    (Fintype.card (Ambient S):ℝ) * (if d=e then mass d else 0) := by
  unfold block
  rw [← Fintype.prod_sum (fun (i : ↥S) (y : Space i.val) => pick d i.val y * pick e i.val y)]
  split
  next h =>
    subst e
    have ht : S = d.primeFactors := hS.trans (union_idempotent _)
    calc
      _ = ∏ i : ↥S, ((Fintype.card (Space i.val):ℝ)*eta i.val) := by
        refine prod_congr rfl fun i _ => ?_
        have hi : i.val ∈ d.primeFactors := ht ▸ i.property
        simp only [pick,if_pos hi]
        exact (exactLocal _).2
      _ = _ := by
        rw [prod_mul_distrib,←Nat.cast_prod,←Fintype.card_pi]
        congr 1
        exact (prod_attach S eta).trans (by rw [ht];rfl)
  next h =>
    rw [mul_zero]
    have hx : d.primeFactors ≠ e.primeFactors := by
      intro eq
      apply h
      exact (Nat.prod_primeFactors_of_squarefree hd).symm.trans
        ((congrArg (fun s : Finset ℕ => ∏ p ∈ s,p) eq).trans (Nat.prod_primeFactors_of_squarefree he))
    have hi : ∃ p : ℕ, ¬(p ∈ d.primeFactors ↔ p ∈ e.primeFactors) :=
      not_forall.mp (fun u => hx (Finset.ext u))
    obtain ⟨p,hp⟩ := hi
    have hu : p ∈ S := by rw [hS,mem_union];tauto
    let i : ↥S := ⟨p,hu⟩
    apply prod_eq_zero (mem_univ i)
    have hv : ¬(i.val ∈ d.primeFactors ↔ i.val ∈ e.primeFactors) := hp
    by_cases h1 : i.val ∈ d.primeFactors
    · have h2 : i.val ∉ e.primeFactors := by tauto
      simp only [pick,if_pos h1,if_neg h2,mul_one]
      exact (exactLocal _).1
    · have h2 : i.val ∈ e.primeFactors := by tauto
      simp only [pick,if_neg h1,if_pos h2,one_mul]
      exact (exactLocal _).1

end
end NormTest
end


-- Module Edge
section
namespace NormTest
open Finset NormPacking BoxImage
open scoped Classical
noncomputable section

variable {D H P m d e : ℕ}
theorem prodBound (hd : d ∈ indices D) (he : e ∈ indices D) :
    (∏ p ∈ d.primeFactors ∪ e.primeFactors,p) ≤ D^2 := by
  obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
  obtain ⟨he1,he2⟩ := mem_filter.mp he
  have ha := prod_union_inter (s₁:=d.primeFactors) (s₂:=e.primeFactors) (f:=id)
  simp only [id_eq,Nat.prod_primeFactors_of_squarefree hd2.1,Nat.prod_primeFactors_of_squarefree he2.1] at ha
  have hi : 0 < ∏ p ∈ d.primeFactors ∩ e.primeFactors,p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos)
  rw [sq]
  exact (Nat.le_mul_of_pos_right _ hi).trans
    (ha.le.trans (Nat.mul_le_mul (mem_Iic.mp hd1) (mem_Iic.mp he1)))

theorem dBound (hh : 0 < H) (hp : 2*P < (H+1)^3) (hD : D^200 ≤ P) :
    D^4 ≤ H := by
  by_cases hd : D = 0
  · simp [hd]
  by_contra! h
  have he := Nat.pow_le_pow_left h 3
  rw [← pow_mul] at he
  change (H+1)^3 ≤ D^(4*3) at he
  have hi := Nat.pow_le_pow_right (show 0 < D by omega) (by decide : 4*3 ≤ 200)
  omega

theorem boundary (hh : 0 < H) (hH : H^3 ≤ 2*P) (hD : 1 ≤ D)
    (hm : m ≤ D^2) (hd : D^4 ≤ H) :
    ((B (H+m)).card:ℝ) ≤ 2500*P ∧
    ((B (H+m)).card:ℝ) - (B H).card ≤ 2500*P/((D:ℝ)+1)^2 := by
  have ht : m ≤ H := hm.trans ((Nat.pow_le_pow_right hD (by decide : 2 ≤ 4)).trans hd)
  have hel : (B (H+m)).card ≤ 250*P := by
    rw [vol]
    calc
      _ ≤ (5*H)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 125*H^3 := by ring
      _ ≤ _ := by omega
  refine ⟨by exact_mod_cast (show (B (H+m)).card ≤ 2500*P by omega),?_⟩
  have he : (B (H+m)).card ≤ (B H).card + 150*m*H^2 := by
    let a := 2*(H+m)+1
    let b := 2*H+1
    have h1 : a ≤ 5*H := by unfold a;omega
    have h2 : b ≤ 5*H := by unfold b;omega
    have h3 : a^2+a*b+b^2 ≤ 75*H^2 := by
      calc
        _ ≤ (5*H)^2+(5*H)*(5*H)+(5*H)^2 := by gcongr
        _ = _ := by ring
    rw [vol,vol]
    change a^3 ≤ b^3 + _
    calc
      _ = b^3 + 2*m*(a^2+a*b+b^2) := by unfold a b;ring
      _ ≤ b^3 + 2*m*(75*H^2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
      _ = _ := by ring
  have h4 : ((B (H+m)).card:ℝ) - (B H).card ≤ 150*m*(H:ℝ)^2 :=
    sub_le_iff_le_add'.mpr (by exact_mod_cast he)
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans
  have hu : 150*m*H^2*(D+1)^2 ≤ 2500*P := by
    calc
      _ ≤ 150*D^2*H^2*(2*D)^2 := by gcongr;omega
      _ = 600*D^4*H^2 := by ring
      _ ≤ 600*H*H^2 := by gcongr
      _ = 600*H^3 := by ring
      _ ≤ _ := by omega
  exact_mod_cast hu

end
end NormTest
end


-- Module Diagonal
section
namespace NormTest
open Finset NormPacking BoxImage
open scoped Classical
noncomputable section

theorem translated {d e H : ℕ} (hd : ok 26 d) (he : ok 26 e) :
    let m := modulus (d.primeFactors ∪ e.primeFactors)
    ∑ x ∈ B H, atom d x * atom e x ≤
      ((B (H+m)).card:ℝ) * (1 + (if d=e then mass d else 0)) - (B H).card := by
  let S := d.primeFactors ∪ e.primeFactors
  have hs : ∀ p ∈ S, Nat.Prime p ∧ 26 < p := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨a,hd.2 p a b⟩
    · obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨a,he.2 p a b⟩
  let _ : ∀ i : ↥S, Fact i.val.Prime := fun i => ⟨(hs _ i.property).1⟩
  let g : Ambient S → ℝ := fun y => 1 + block d e y
  have hg : ∀ y, 0 ≤ g y := by
    intro y
    have hy := (abs_le.mp (blockAbs hs d e y)).1
    unfold g; linarith only [hy]
  have ht := spread (red S) (redAdd S) (complete (fun p hp => (hs p hp).1)) H g hg
  have hx : ∀ x, g (red S x) = 1 + atom d x * atom e x := by
    intro x
    unfold g block
    rw [prod_mul_distrib,atomProd (show d.primeFactors ⊆ S from subset_union_left),
      atomProd (show e.primeFactors ⊆ S from subset_union_right)]
  have h1 : ∑ y : Ambient S, g y = (Fintype.card (Ambient S):ℝ) *
      (1+(if d=e then mass d else 0)) := by
    unfold g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,blockMean hd.1 he.1 (show S = _ by rfl)]
    ring
  simp_rw [h1,hx] at ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  have hn : 0 < (Fintype.card (Ambient S):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  change _ ≤ _ * (((B (H+modulus S)).card:ℝ)*(1+(if d=e then mass d else 0))-(B H).card)
  linarith only [ht]

theorem massPos {d : ℕ} : 0 ≤ mass d := by
  apply prod_nonneg
  intro p hp
  exact le_trans (by positivity) (ratio _ (Nat.prime_of_mem_primeFactors hp))

theorem diagonal {P H D : ℕ} {C : ℝ} (hc : 2500 ≤ C) (hH : H^3 ≤ 2*P)
    (hp : 2*P < (H+1)^3) (hD : 1 ≤ D) (hd : D^200 ≤ P) : Diagonal C P H D := by
  have hu : 1 ≤ P := (Nat.one_le_pow _ D hD).trans hd
  have hh : 0 < H := by
    by_contra! hf
    rw [show H=0 by omega] at hp
    norm_num at hp;omega
  intro d h1 e h2
  let m := modulus (d.primeFactors ∪ e.primeFactors)
  have hb : m ≤ D^2 := prodBound h1 h2
  obtain ⟨ht,hs⟩ := boundary hh hH hD hb (dBound hh hp hd)
  have hC := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg P)
  have he := hs.trans (div_le_div_of_nonneg_right hC (sq_nonneg _))
  apply (translated (H:=H) (mem_filter.mp h1).2 (mem_filter.mp h2).2).trans
  change ((B (H+m)).card:ℝ) * (1+(if d=e then mass d else 0)) - (B H).card ≤ _
  split
  · linarith only [he,mul_le_mul_of_nonneg_right (ht.trans hC) (massPos (d:=d))]
  · linarith only [he]
end
end NormTest
end


-- Module Joined
section
namespace NormTest
open Finset Filter BoxImage NormPacking CosRoute Real
open scoped Classical
noncomputable section

set_option maxHeartbeats 2800000 in
/-- The two outstanding estimates for the explicit centered sieve atoms.
The set U may remove non-admissible points and f is measured in radians. -/
def Tests : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ Dmin : ℕ, ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
    2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
    ∃ D : ℕ, Dmin ≤ D ∧ log P ≤ 24000*log D ∧ D^200 ≤ P ∧ Diagonal C P H D ∧
      ∀ i ∈ ShortPencil.Dirs K, ∃ (U : Finset Pt) (f : Pt → ℝ), U ⊆ B H ∧
      (∀ x ∈ B H, tag P H i x → ∀ b : ℤ, admissible P i x b →
        x ∈ U ∧ |f x| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)|) ∧
      Oscillatory C P K D U f

set_option maxHeartbeats 2800000 in
theorem toMoments (h : Tests) : MomentBound := by
  obtain ⟨C,hc,ht⟩ := h
  have hc0 : 0 < C := by linarith
  obtain ⟨c,hc',hl⟩ := selbergLower
  have hlog : Tendsto (fun D : ℕ => log D) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨D0,hD0⟩ := eventually_atTop.mp (hl.and (hlog.eventually (eventually_ge_atTop (1/c))))
  obtain ⟨N,hn⟩ := ht D0
  let C' := max C (48000*C/c)
  have he : C ≤ C' := le_max_left _ _
  have he' : 48000*C/c ≤ C' := le_max_right _ _
  refine ⟨C',hc.trans he,max 2 N,?_⟩
  intro P H K hP ht hp hk ha hb i hi
  obtain ⟨D,hd,hl',hu,h1,h2⟩ := hn P H K (by omega) ht hp hk ha hb
  obtain ⟨U,f,hs,hf,ho⟩ := h2 i hi
  obtain ⟨hg,hh⟩ := hD0 D hd
  have hz : 1 ≤ sieveSum D :=
    le_trans (by rw [mul_comm]; exact (div_le_iff₀ hc').mp hh) hg
  have hpos : 0 < sieveSum D := by linarith
  have hp' : 0 < log P := lt_of_lt_of_le (by norm_num) (logLow (by omega))
  have hc1 : 0 < C' := hc0.trans_le he
  have hpp : 0 ≤ (P:ℝ) := Nat.cast_nonneg P
  have hr : 0 ≤ (P:ℝ)^(1-1/500:ℝ) := Real.rpow_nonneg hpp _
  refine ⟨weight D U,f,?_,div_nonneg (mul_nonneg hc1.le hpp) hp'.le,mul_nonneg hc1.le hr,?_,?_,?_⟩
  · intro x hx h b h'
    obtain ⟨hx',hb'⟩ := hf x hx h b h'
    refine ⟨?_,hb'⟩
    rw [weight,if_pos hx',covers hu h',div_self (pow_ne_zero _ hpos.ne')]
  · intro x _
    unfold weight raw
    split <;> positivity
  · apply (unweighted hc0.le hz U h1).trans
    have h3 : c*log P ≤ 24000*sieveSum D := by
      linarith only [mul_le_mul_of_nonneg_left hl' hc'.le,hg]
    have h4 : 48000*C ≤ C'*c := (div_le_iff₀ hc').mp he'
    have h5 : 2*C*log P ≤ C' * sieveSum D := by
      linarith only [mul_le_mul_of_nonneg_right h4 hp'.le,mul_le_mul_of_nonneg_left h3 hc1.le]
    rw [div_le_div_iff₀ hpos hp']
    linarith only [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg P)]
  · intro j hj hj'
    exact (weighted hc0.le hz hs ho hj hj').trans
      (mul_le_mul_of_nonneg_right he hr)

set_option maxHeartbeats 2800000 in
theorem original (h : Tests) : type_of% @OMA.S_mo_474015.main :=
  CosRoute.limitFromMoments (toMoments h)
set_option maxHeartbeats 2800000 in
theorem density (h : Tests) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((MO474015.Dyadic.shell ε P).ncard : ℝ) * Real.log P :=
  CosRoute.densityFromMoments (toMoments h) r hr
end
end NormTest
end


-- Module Last
section
namespace NormTest
open Finset Filter BoxImage NormPacking CosRoute Real
open scoped Classical
noncomputable section

/-- The only remaining input in the centered sieve route.
No estimate at frequency zero is included. There is no window parameter X. -/
def Last : Prop :=
  ∃ C : ℝ, 2500 ≤ C ∧ ∀ Dmin : ℕ, ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
    2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
    ∃ D : ℕ, Dmin ≤ D ∧ log P ≤ 24000*log D ∧ D^200 ≤ P ∧
      ∀ i ∈ ShortPencil.Dirs K, ∃ (U : Finset Pt) (f : Pt → ℝ), U ⊆ B H ∧
      (∀ x ∈ B H, tag P H i x → ∀ b : ℤ, admissible P i x b →
        x ∈ U ∧ |f x| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)|) ∧
      Oscillatory C P K D U f

theorem fullTests (h : Last) : Tests := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,by linarith,?_⟩
  intro Dmin
  obtain ⟨N,hN⟩ := h (max 1 Dmin)
  refine ⟨N,?_⟩
  intro P H K hP hH hp hk ha hb
  obtain ⟨D,hd,hl,hu,ho⟩ := hN P H K hP hH hp hk ha hb
  exact ⟨D,by omega,hl,hu,diagonal hc hH hp (by omega) hu,ho⟩

theorem step (h : Last) : OMA.R_mo_474015_R1_H2_R1_H2_R1.H2 :=
  sieveFromCos (toMoments (fullTests h))

theorem originalFromLast (h : Last) : type_of% @OMA.S_mo_474015.main :=
  original (fullTests h)
theorem densityFromLast (h : Last) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((MO474015.Dyadic.shell ε P).ncard : ℝ) * Real.log P :=
  density (fullTests h) r hr
end
end NormTest
end


-- Module Sign5
section
/- The small multiplier is read off from one fixed residue class. Signs
   are absorbed into the unknown b. Thus no real sign cut is needed. -/
namespace CubicPhase
open BoxImage CosRoute
def mult (A : ℤ) := Nat.gcd A.natAbs (Nat.factorial 26)
def quotient (A : ℤ) := A / (mult A : ℤ)

theorem stripSmall {P g : ℕ} (hp : 26^200 ≤ P)
    (hr : ∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) :
    g.Coprime (Nat.factorial 26) := by
  refine Nat.coprime_of_dvd' (fun p h hd he => ?_)
  exact (hr p h.two_le ((Nat.pow_le_pow_left (h.dvd_factorial.mp he) 200).trans hp) hd).elim

theorem extract {A m : ℤ} {g : ℕ} (hg : g.Coprime (Nat.factorial 26))
    (hm : m ≠ 0) (hm' : |m| ≤ 26) (hf : A = (g:ℤ)*m) :
    mult A = m.natAbs := by
  have hm0 := Int.natAbs_pos.mpr hm
  have hm1 : m.natAbs ≤ 26 := by
    rw [← Int.natCast_natAbs] at hm'
    exact_mod_cast hm'
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hm0 hm1
  have hc := hg.of_dvd_right (show k ∣ Nat.factorial 26 from ⟨_,hk.trans (Nat.mul_comm ..)⟩)
  unfold mult
  rw [hf,Int.natAbs_mul,Int.natAbs_natCast,hk,Nat.mul_comm m.natAbs k,Nat.gcd_mul_right,
      hc.gcd_eq_one,one_mul]

theorem signed {P i : ℕ} {x : Pt} {b : ℤ} (hp : 26^200 ≤ P) (h : admissible P i x b) :
    let M := mult (F x)
    let G := quotient (F x)
    1 ≤ M ∧ M ≤ 26 ∧ F x = G * (M:ℤ) ∧ G.natAbs.Coprime (W i x).natAbs ∧
    ∃ b' : ℤ, |b'| = |b| ∧ W i x ∣ G * b' + A i x := by
  obtain ⟨g,m,_,_,hr,hm,hm',hf,hc,hb⟩ := h
  have he := extract (stripSmall hp hr) hm hm' hf
  have hm0 := Int.natAbs_pos.mpr hm
  have hm1 : m.natAbs ≤ 26 := by
    rw [← Int.natCast_natAbs] at hm'
    exact_mod_cast hm'
  dsimp only [quotient]
  rw [he]
  refine ⟨hm0,hm1,?_,?_,?_⟩
  · exact (Int.ediv_mul_cancel (Int.natAbs_dvd.mpr (hf ▸ dvd_mul_left _ _))).symm
  · rw [hf, Int.natCast_natAbs]
    rcases lt_or_gt_of_ne hm with hn | hn
    · rw [abs_of_neg hn,show (g:ℤ)*m = -(g:ℤ)*(-m) by ring,Int.mul_ediv_cancel _ (by omega),
        Int.natAbs_neg,Int.natAbs_natCast]
      exact hc
    · rw [abs_of_pos hn,Int.mul_ediv_cancel _ hm,Int.natAbs_natCast]
      exact hc
  · rw [hf, Int.natCast_natAbs]
    rcases lt_or_gt_of_ne hm with hn | hn
    · rw [abs_of_neg hn,show (g:ℤ)*m = -(g:ℤ)*(-m) by ring,Int.mul_ediv_cancel _ (by omega)]
      exact ⟨-b,abs_neg _,by rw [neg_mul_neg];exact hb⟩
    · rw [abs_of_pos hn,Int.mul_ediv_cancel _ hm]
      exact ⟨b,rfl,hb⟩
end CubicPhase
end


-- Module PairShift
section
/- qtyan0721 with OpenAI Codex (GPT-6).
   Two shifts for MO474015. Analytic reference: Y. Lee, arXiv:2612.42998,
   section 3, and the van der Corput method. Direct Gram matrix proof. -/
namespace PairShift
open Finset
open scoped ComplexConjugate
noncomputable section
def delta (d : ℤ) (f : ℤ → ℂ) (x : ℤ) := f (x+d) * conj (f x)
theorem bounded {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (d x : ℤ) :
    ‖delta d f x‖ ≤ 1 := by
  rw [delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
theorem distribute (d : ℤ) (f g : ℤ → ℂ) (x : ℤ) :
    delta d (fun t => f t * g t) x = delta d f x * delta d g x := by
  simp only [delta,map_mul]
  ring
theorem repeats {r : ℤ} {f : ℤ → ℂ} (hf : Function.Periodic f r) (d : ℤ) :
    Function.Periodic (delta d f) r := by
  intro x
  rw [delta,delta,show x+r+d=x+d+r by ring,hf,hf]

variable {L R : ℤ} {J r : ℕ} {B T : ℝ}
def panel (L R : ℤ) (r J : ℕ) := Icc (L-(J:ℤ)*r) R
def item (L R : ℤ) (r : ℕ) (f : ℤ → ℂ) (i : ℕ) (x : ℤ) :=
  if x + (i:ℤ)*r ∈ Icc L R then f (x+(i:ℤ)*r) else 0

theorem extent (h : ((Icc L R).card : ℝ) ≤ B) (hr : (J:ℝ)*r ≤ B) :
    ((panel L R r J).card : ℝ) ≤ 2*B := by
  have hn : (panel L R r J).card ≤ (Icc L R).card + J*r := by
    unfold panel
    rw [Int.card_Icc,Int.card_Icc]
    have hn : 0 ≤ (J:ℤ)*r := by positivity
    omega
  have hn' := (Nat.cast_le (α:=ℝ)).mpr hn
  push_cast at hn'
  linarith

theorem unshift (L R : ℤ) (f u : ℤ → ℂ) (hu : Function.Periodic u (r:ℤ))
    {i : ℕ} (hi : i ∈ range J) :
    ∑ x ∈ panel L R r J, item L R r f i x * u x = ∑ x ∈ Icc L R, f x * u x := by
  have hn : (i:ℤ)*r ≤ (J:ℤ)*r := by gcongr; exact (mem_range.mp hi).le
  have hp : 0 ≤ (i:ℤ)*r := by positivity
  simp only [item,ite_mul,zero_mul,← sum_filter]
  refine sum_nbij' (fun x => x+(i:ℤ)*r) (fun y => y-(i:ℤ)*r)
    (fun x hx => (mem_filter.mp hx).2) ?_ (fun x _ => by simp) (fun y _ => by simp) ?_
  · intro y hy
    simp only [mem_filter,panel,mem_Icc] at hy ⊢
    omega
  · intro x _
    have hv := hu.int_mul (i:ℤ) x
    rw [Int.cast_id] at hv
    rw [hv]

theorem cross (L R : ℤ) (r : ℕ) (f : ℤ → ℂ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ∈ range J) :
    (∑ x ∈ panel L R r J, item L R r f j x * conj (item L R r f i x)) =
      ∑ y ∈ Icc L (R-((j-i:ℕ):ℤ)*r), delta (((j-i:ℕ):ℤ)*r) f y := by
  have h₁ : 0 ≤ (i:ℤ)*r := by positivity
  have h₂ : (i:ℤ)*r ≤ (j:ℤ)*r := by gcongr
  have h₃ : (j:ℤ)*r ≤ (J:ℤ)*r := by gcongr; exact (mem_range.mp hj).le
  have he : ((j-i:ℕ):ℤ)*r = (j:ℤ)*r-(i:ℤ)*r := by rw [Nat.cast_sub hij,sub_mul]
  let ok := fun x : ℤ => x+(j:ℤ)*r ∈ Icc L R ∧ x+(i:ℤ)*r ∈ Icc L R
  rw [← sum_filter_of_ne (p:=ok)]
  · refine sum_nbij' (fun x => x+(i:ℤ)*r) (fun y => y-(i:ℤ)*r)
      ?_ ?_ (fun x _ => by simp) (fun y _ => by simp) ?_
    · intro x hx
      simp only [mem_filter,panel,mem_Icc,ok,he] at hx ⊢
      omega
    · intro y hy
      simp only [mem_filter,panel,mem_Icc,ok,he] at hy ⊢
      omega
    · intro x hx
      obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
      rw [item,item,if_pos ha,if_pos hb,delta,he,show x+(i:ℤ)*r+((j:ℤ)*r-(i:ℤ)*r)=x+(j:ℤ)*r by ring]
  · intro x _ hx
    by_cases a : x+(j:ℤ)*r ∈ Icc L R
    · by_cases b : x+(i:ℤ)*r ∈ Icc L R
      · exact ⟨a,b⟩
      · simp [item,b] at hx
    · simp [item,a] at hx

theorem gram {X : Finset ℤ} {a : ℕ → ℤ → ℂ}
    (hb : 0 ≤ B) (ht : 0 ≤ T)
    (bound : ∀ i ∈ range J, ∀ j ∈ range J, i ≤ j →
     ‖∑ x ∈ X, a j x * conj (a i x)‖ ≤ (if i = j then B else 0) + T) :
    ∑ x ∈ X, ‖∑ j ∈ range J, a j x‖^2 ≤ (J:ℝ)*(B+J*T) := by
  have allpairs (i : ℕ) (hi : i ∈ range J) (j : ℕ) (hj : j ∈ range J) :
      ‖∑ x ∈ X, a j x * conj (a i x)‖ ≤ (if i=j then B else 0)+T := by
    rcases le_total i j with hij | hji
    · exact bound i hi j hj hij
    have h := bound j hj i hi hji
    rw [← Complex.norm_conj,map_sum]
    simpa only [map_mul,starRingEnd_apply,star_star,mul_comm,eq_comm] using h
  have eq : ((∑ x ∈ X, ‖∑ j ∈ range J, a j x‖^2 : ℝ):ℂ) =
      ∑ i ∈ range J, ∑ j ∈ range J, ∑ x ∈ X, a j x * conj (a i x) := by
    rw [Complex.ofReal_sum]
    conv_rhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm (s:=range J) (t:=X)]
    apply sum_congr rfl
    intro x _
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,mul_sum]
    simp only [sum_mul]
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ x ∈ X, ‖∑ j ∈ range J, a j x‖^2 by positivity),
      ← Complex.norm_real,eq]
  apply (norm_sum_le_of_le (range J) (n:=fun _ => B+(J:ℝ)*T) ?_).trans (by simp [mul_add])
  intro i hi
  exact (norm_sum_le_of_le _ (allpairs i hi)).trans (by simp [sum_add_distrib,hi])

end
end PairShift
end


-- Module FieldTone
section
/- Orthogonality for an additive character on a prime field, by one translation.
   qtyan0721 with OpenAI Codex (GPT-6). -/
namespace CubicTone
open Finset
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure ToneOK (χ : ZMod p → ℂ) : Prop where
  norm : ∀ x, ‖χ x‖ = 1
  sub : ∀ x y, χ (x-y) = χ x * conj (χ y)
  nontrivial : χ 1 ≠ 1

theorem field_sum (f : ZMod p → ℂ) :
    (∑ i ∈ range p, f i) = ∑ x, f x := by
  refine sum_nbij' (fun n => (n:ZMod p)) ZMod.val (by simp) ?_ ?_ ?_ (by simp)
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · intro i hi
    exact (ZMod.val_natCast_of_lt (mem_range.mp hi))
  · exact fun x _ => ZMod.natCast_zmod_val x

variable {χ : ZMod p → ℂ}
theorem ToneOK.zero (h : ToneOK χ) : χ 0 = 1 := by
  simpa [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm] using h.sub 0 0

theorem ToneOK.add (h : ToneOK χ) (x y : ZMod p) : χ (x+y) = χ x * χ y := by
  have ht := h.sub (x+y) y
  rw [add_sub_cancel_right] at ht
  conv_rhs => rw [ht,mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm]
  simp

theorem ToneOK.cancel (h : ToneOK χ) {a : ZMod p} (ha : a ≠ 0) :
    ∑ t, χ (t*a) = 0 := by
  let S := ∑ t, χ (t*a)
  have e : S = S * χ 1 := by
    unfold S
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight a⁻¹) (fun t => χ (t*a))]
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by
      change χ ((x+a⁻¹)*a) = _
      rw [add_mul,inv_mul_cancel₀ ha,h.add]
  exact (mul_eq_zero.mp (show S*(χ 1-1)=0 by rw [mul_sub,mul_one,← e,sub_self])).resolve_right
    (sub_ne_zero.mpr h.nontrivial)

theorem ToneOK.ortho (h : ToneOK χ) (x y : ZMod p) :
    (∑ k ∈ range p, χ ((k:ZMod p)*x) * conj (χ ((k:ZMod p)*y))) =
       if y=x then (p:ℂ) else 0 := by
  simp_rw [← h.sub, ← mul_sub]
  by_cases he : y=x
  · simp [he,h.zero]
  rw [if_neg he,field_sum (fun t => χ (t*(x-y)))]
  exact h.cancel (sub_ne_zero.mpr (Ne.symm he))

end
end CubicTone
end


-- Module System5
section
/- An explicit finite Fourier presentation. Only an orthogonality identity is
   needed to tensor the prime factors. -/
namespace BoxFourier
open Finset CubicTone
open scoped ComplexConjugate
noncomputable section

def Ortho {ι : Type} (q : ℕ) (S : Finset ι) (ω : ι → ℤ → ℂ) : Prop :=
  ∀ x y : ℤ, (∑ a ∈ S, ω a x * conj (ω a y)) = if (q:ℤ) ∣ x-y then (q:ℂ) else 0

def Spectrum (q : ℕ) (V : ℤ → ℂ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (ω : ι → ℤ → ℂ) (c : ι → ℂ),
    Ortho q S ω ∧ (∀ a ∈ S, ∀ x y, ω a (x+y) = ω a x * ω a y) ∧
    (∀ a ∈ S, ‖c a‖ ≤ C) ∧ ∀ t, (q:ℂ) * V t = ∑ a ∈ S, c a * ω a t

variable {p q : ℕ} {V W : ℤ → ℂ} {C D : ℝ}

theorem one : Spectrum 1 (fun _ => 1) 1 := by
  refine ⟨Unit,{()},fun _ _ => 1,fun _ => 1,?_,?_,?_,?_⟩ <;> simp [Ortho]

theorem Spectrum.mul (h : Spectrum p V C) (h' : Spectrum q W D) (hp : p.Coprime q)
    (hc : 0 ≤ C) : Spectrum (p*q) (fun t => V t * W t) (C*D) := by
  obtain ⟨ι,S,w,c,hw,ha,hn,hv⟩ := h
  obtain ⟨κ,T,u,d,hu,hb,hm,ht⟩ := h'
  refine ⟨ι × κ,S ×ˢ T,fun a t => w a.1 t*u a.2 t,fun a => c a.1*d a.2,?_,?_,?_,?_⟩
  · intro x y
    have eq : ((p:ℤ) ∣ x-y ∧ (q:ℤ) ∣ x-y) ↔ ((↑(p*q):ℤ) ∣ x-y) := by
      rw [Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd]
      exact ⟨fun h => hp.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h =>
        ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩⟩
    rw [sum_product]
    have he : (∑ a ∈ S, ∑ b ∈ T, w a x * u b x * conj (w a y * u b y)) =
        (∑ a ∈ S, w a x * conj (w a y))*(∑ b ∈ T, u b x * conj (u b y)) := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [map_mul]; ring
    dsimp only
    rw [he,hw,hu]
    by_cases a : (p:ℤ) ∣ x-y
    · by_cases b : (q:ℤ) ∣ x-y
      · rw [if_pos a,if_pos b,if_pos (eq.mp ⟨a,b⟩),Nat.cast_mul]
      · rw [if_neg b,mul_zero,if_neg (fun h => b (eq.mpr h).2)]
    · rw [if_neg a,zero_mul,if_neg (fun h => a (eq.mpr h).1)]
  · rintro ⟨a,b⟩ hab x y
    obtain ⟨ha',hb'⟩ := mem_product.mp hab
    dsimp only
    rw [ha a ha',hb b hb']
    ring
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha',hb'⟩ := mem_product.mp hab
    rw [norm_mul]
    exact mul_le_mul (hn a ha') (hm b hb') (norm_nonneg _) hc
  · intro t
    rw [Nat.cast_mul,mul_mul_mul_comm, hv,ht,sum_mul_sum,sum_product]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by dsimp only; ring

theorem prime [Fact p.Prime] {χ : ZMod p → ℂ} (hχ : ToneOK χ)
    (hper : Function.Periodic V (p:ℤ))
    (hb : ∀ b : ZMod p,
      ‖∑ i ∈ range p, V (i:ℤ) * χ (b*(i:ZMod p))‖ ≤ C) : Spectrum p V C := by
  let w := fun (k : ℕ) (t : ℤ) => χ ((k:ZMod p)*(t:ZMod p))
  have ho : Ortho p (range p) w := by
    intro x y
    simp only [w,hχ.ortho]
    have hi : (p:ℤ) ∣ x-y ↔ (y:ZMod p) = (x:ZMod p) := by
      rw [← CharP.intCast_eq_zero_iff (ZMod p),Int.cast_sub,sub_eq_zero,eq_comm]
    simp only [hi]
  have ha : ∀ k ∈ range p, ∀ x y, w k (x+y) = w k x*w k y := by
    intros
    simp only [w,Int.cast_add,mul_add,hχ.add]
  refine ⟨ℕ,range p,w,fun k => ∑ i ∈ range p, V (i:ℤ)*conj (w k i),ho,ha,?_,?_⟩
  · intro k _
    have hneg (x : ZMod p) : conj (χ x) = χ (-x) := by
      simpa only [zero_sub,hχ.zero,one_mul] using (hχ.sub 0 x).symm
    simpa only [w,hneg,Int.cast_natCast,neg_mul] using hb (-(k:ZMod p))
  · intro t
    simp only [sum_mul]
    rw [sum_comm]
    have e (i : ℕ) : (∑ k ∈ range p, V (i:ℤ) * conj (w k i) * w k t) =
        V (i:ℤ) * (if (p:ℤ) ∣ t-i then (p:ℂ) else 0) := by
      rw [← ho,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp_rw [e]
    let a := (t : ZMod p).val
    have ha' : a ∈ range p := mem_range.mpr (ZMod.val_lt _)
    have he : (p:ℤ) ∣ t-a := by
      rw [← CharP.intCast_eq_zero_iff (ZMod p),Int.cast_sub,Int.cast_natCast]
      simp [a]
    rw [sum_eq_single_of_mem a ha',if_pos he]
    · obtain ⟨k,hk⟩ := he
      have ht : t = (a:ℤ)+k*p := by linarith
      have heq := hper.int_mul k (a:ℤ)
      rw [Int.cast_id] at heq
      rw [ht,heq,mul_comm]
    intro i hi hne
    have hn : ¬ (p:ℤ) ∣ t-i := by
      intro hh
      have hm := dvd_sub he hh
      rw [show t-(a:ℤ)-(t-(i:ℤ))=i-a by ring] at hm
      have : (i:ℤ)-a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by
          have := mem_range.mp ha'
          have := mem_range.mp hi
          omega)
      omega
    rw [if_neg hn,mul_zero]
end
end BoxFourier
end


-- Module Four
section
/- Independent prime-field reduction. The two successive differences are
   expanded directly at four points. Coincident poles remain excluded. -/
namespace BoxFourier
open Finset CubicTone Real PairShift
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ}

def cutPhase (χ : ZMod p → ℂ) (a b w x : ZMod p) :=
  if x=0 ∨ x+1=0 ∨ x+w=0 ∨ x+w+1=0 then 0 else
  χ ((a/(x+w+1)-a/(x+w))-(a/(x+1)-a/x) + b*x)

/-- The complete sum proved in HalfTrace.four, stated for exactly two normalized shifts. -/
def FourBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 225 < p →
    ∀ (χ : ZMod p → ℂ), ToneOK χ →
    ∀ a b w : ZMod p, a ≠ 0 → w ≠ 0 →
    ‖∑ x, cutPhase χ a b w x‖ ≤ 15 * √(p:ℝ)

def spike (χ : ZMod p → ℂ) (a x : ZMod p) := if x=0 then 0 else χ (a/x)

theorem expand4 (hχ : ToneOK χ) (a b w x : ZMod p) :
    (spike χ a (x+w+1) * conj (spike χ a (x+w))) *
       conj (spike χ a (x+1) * conj (spike χ a x)) * χ (b*x) =
       cutPhase χ a b w x := by
  by_cases h : x = 0
  · simp [cutPhase,spike,h]
  by_cases h1 : x+1 = 0
  · simp [cutPhase,spike,h1]
  by_cases h2 : x+w = 0
  · simp [cutPhase,spike,h2]
  by_cases h3 : x+w+1 = 0
  · simp [cutPhase,spike,h3]
  simp only [cutPhase,spike,if_neg h,if_neg h1,if_neg h2,if_neg h3,
    if_neg (show ¬ (x=0 ∨ x+1=0 ∨ x+w=0 ∨ x+w+1=0) by tauto),hχ.add,hχ.sub]

theorem scaleSpike {u : ZMod p} (hu : u ≠ 0) (a x : ZMod p) :
    spike χ a (u*x) = spike χ (a/u) x := by
  simp [spike,hu,div_div]

def inverseWave (χ : ZMod p → ℂ) (a z : ZMod p) (t : ℤ) :=
  if (t:ZMod p) = z then 0 else χ (a/((t:ZMod p)-z))
theorem inverseWave_bound (hχ : ToneOK χ) (a z : ZMod p) (t : ℤ) :
    ‖inverseWave χ a z t‖ ≤ 1 := by
  unfold inverseWave
  split <;> simp [hχ.norm]
theorem inverseWave_per (χ : ZMod p → ℂ) (a z : ZMod p) :
    Function.Periodic (inverseWave χ a z) (p:ℤ) := by
  intro t
  simp [inverseWave]

def squareDiff (u v : ℤ) (F : ℤ → ℂ) := delta v (delta u F)
theorem squareDiff_bound {F : ℤ → ℂ} (hf : ∀ x, ‖F x‖ ≤ 1) (u v x : ℤ) :
    ‖squareDiff u v F x‖ ≤ 1 := bounded (bounded hf u) v x
theorem squareDiff_prod (u v : ℤ) (f g : ℤ → ℂ) :
    squareDiff u v (fun t => f t*g t) = fun t => squareDiff u v f t * squareDiff u v g t := by
  unfold squareDiff
  rw [funext (distribute u f g)]
  exact funext (distribute v _ _)

def block (χ : ZMod p → ℂ) (a z b u v x : ZMod p) :=
  (spike χ a (x+v+u-z) * conj (spike χ a (x+v-z))) *
     conj (spike χ a (x+u-z) * conj (spike χ a (x-z))) * χ (b*x)

theorem normalize (hχ : ToneOK χ) (a z b u v : ZMod p) (hu : u ≠ 0) :
    (∑ x, block χ a z b u v x) =
      (∑ x, cutPhase χ (a/u) (b*u) (v/u) x) * χ (b*z) := by
  let e := (Equiv.mulLeft₀ u hu).trans (Equiv.addRight z)
  rw [← Equiv.sum_comp e (block χ a z b u v),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change block χ a z b u v (u*x+z) = _
  have he : u*(v/u) = v := by field_simp
  rw [block,show u*x+z+v+u-z=u*(x+v/u+1) by rw [mul_add,mul_one,mul_add,he]; ring,
    show u*x+z+v-z=u*(x+v/u) by rw [mul_add,he];ring,
    show u*x+z+u-z=u*(x+1) by ring,add_sub_cancel_right,
    scaleSpike hu,scaleSpike hu,scaleSpike hu,scaleSpike hu,mul_add b,← mul_assoc b u,
    hχ.add,← mul_assoc,expand4 hχ]

theorem inverseSpectrum (H : FourBound) (hχ : ToneOK χ) {a : ZMod p} (ha : a ≠ 0) (z : ZMod p)
    (u v : ℤ) (hu : (u:ZMod p) ≠ 0) (hv : (v:ZMod p) ≠ 0) :
    Spectrum p (squareDiff u v (inverseWave χ a z)) (15 * √p) := by
  apply prime hχ (repeats (repeats (inverseWave_per χ a z) u) v)
  intro b
  by_cases hp : p ≤ 225
  · apply (norm_sum_le_of_le _ (n:=fun _ => 1) ?_).trans
    · simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have h : (p:ℝ) ≤ 225 := by exact_mod_cast hp
      nlinarith [Nat.cast_nonneg (α:=ℝ) p]
    · intro x _
      rw [norm_mul,hχ.norm,mul_one]
      exact squareDiff_bound (inverseWave_bound hχ _ _) _ _ _
  have eq : ∀ t : ℤ, inverseWave χ a z t = spike χ a ((t:ZMod p)-z) := by
    intro t
    simp [inverseWave,spike,sub_eq_zero]
  have e : (∑ i ∈ range p, squareDiff u v (inverseWave χ a z) i * χ (b*(i:ZMod p))) =
      ∑ x, block χ a z b u v x := by
    rw [← field_sum]
    simp only [squareDiff,delta,eq,Int.cast_add,Int.cast_natCast,block]
  unfold squareDiff at e
  rw [e,normalize hχ _ _ _ _ _ hu,norm_mul,hχ.norm,mul_one]
  exact H p (by omega) χ hχ _ _ _ (div_ne_zero ha hu) (div_ne_zero hv hu)

theorem trivialSpectrum (hχ : ToneOK χ) (a z : ZMod p) (u v : ℤ) :
    Spectrum p (squareDiff u v (inverseWave χ a z)) p := by
  apply prime hχ (repeats (repeats (inverseWave_per χ a z) u) v)
  intro b
  refine (norm_sum_le_of_le _ (n:=fun _ => 1) ?_).trans (by simp)
  intro i _
  rw [norm_mul,hχ.norm,mul_one]
  exact squareDiff_bound (inverseWave_bound hχ _ _) _ _ _
end
end BoxFourier
end


-- Module Angle5
section
/- Center a modular solution and identify its harmonic phases. -/
namespace CubicPhase
open Real CubicTone
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} [NeZero n]
def angle (x : ZMod n) : ℝ := 2*π*x.valMinAbs/n

theorem smallAngle (x : ZMod n) (b : ℤ) (hb : x=(b:ZMod n)) :
    |angle x| * (n:ℝ) ≤ 8*|(b:ℝ)| := by
  have hm := ZMod.natAbs_min_of_le_div_two n x.valMinAbs b
    (x.coe_valMinAbs.trans hb) x.natAbs_valMinAbs_le
  have hi : |x.valMinAbs| ≤ |b| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs];exact_mod_cast hm
  have hr : |(x.valMinAbs:ℝ)| ≤ |(b:ℝ)| := by exact_mod_cast hi
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [angle,abs_div,abs_of_pos hn,div_mul_cancel₀ _ hn.ne',abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul (by linarith [Real.pi_le_four]) hr (abs_nonneg _) (by norm_num)

theorem waveAngle (x : ZMod n) (h : ℕ) :
    cos (h*angle x) = (ZMod.stdAddChar ((h:ZMod n)*x)).re := by
  have he : (h:ZMod n)*x = (((h:ℤ)*x.valMinAbs:ℤ) : ZMod n) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.coe_valMinAbs]
  rw [he,ZMod.stdAddChar_coe]
  have hs : (2:ℂ) * π * Complex.I * (↑((h:ℤ)*x.valMinAbs):ℂ) / n =
      (((h:ℝ)*angle x:ℝ):ℂ)*Complex.I := by
    unfold angle; push_cast; ring
  rw [hs,Complex.exp_ofReal_mul_I_re]

theorem primitive {p : ℕ} [Fact p.Prime] :
    ToneOK (fun x : ZMod p => ZMod.stdAddChar x) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  · intro x y
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
    congr 1
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  · intro e
    exact one_ne_zero (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))

end
end CubicPhase
end


-- Module Cover5
section
/- Specialization of the angle map to the cubic arithmetic. -/
noncomputable section
namespace CubicPhase
open BoxImage CosRoute ZMod
open scoped Classical
variable {P i S Q : ℕ} {x : Pt}

set_option maxHeartbeats 2800000 in
def V (i : ℕ) (x : Pt) := x.1 - (i:ℤ)*x.2.1 + (i:ℤ)^2*x.2.2
set_option maxHeartbeats 2800000 in
def L (i : ℕ) (x : Pt) :=
  x.2.1*V i x + (i:ℤ)*x.2.2*(x.1-(i:ℤ)*x.2.1)-2*x.2.2^2

set_option maxHeartbeats 2800000 in
def filled (i S Q : ℕ) (x : Pt) : Prop :=
  let M := mult (F x)
  let G := quotient (F x)
  1 ≤ M ∧ M ≤ 26 ∧ IsUnit (G:ZMod S) ∧ IsUnit (L i x:ZMod Q)

set_option maxHeartbeats 2800000 in
def code (i : ℕ) (hc : S.Coprime Q) (x : Pt) : ZMod (S*Q) :=
  (chineseRemainder hc).symm
    (-(A i x:ZMod S) * (quotient (F x):ZMod S)⁻¹,
     -(mult (F x):ZMod Q) * (V i x:ZMod Q)^2 * (L i x:ZMod Q)⁻¹)

set_option maxHeartbeats 2800000 in
theorem unit_cast {n : ℕ} {a : ℤ} (h : a.natAbs.Coprime n) :
    IsUnit (a:ZMod n) := by
  have hx := (ZMod.isUnit_iff_coprime a.natAbs n).mpr h
  rcases le_total 0 a with ha|ha
  · simpa only [← Int.cast_natCast (R:=ZMod n), Int.natCast_natAbs,abs_of_nonneg ha] using hx
  · rw [← Int.cast_natCast (R:=ZMod n),Int.natCast_natAbs,abs_of_nonpos ha,Int.cast_neg] at hx
    simpa using hx.neg

set_option maxHeartbeats 2800000 in
theorem inv_shift {n : ℕ} {g b a : ZMod n} (hg : IsUnit g) (hb : g*b+a=0) :
    -a*g⁻¹ = b := by
  rw [← eq_neg_of_add_eq_zero_left hb,mul_comm g b,mul_assoc,ZMod.mul_inv_of_unit _ hg,mul_one]

set_option maxHeartbeats 2800000 in
theorem fill_and_code (hp : 26^200 ≤ P) (hc : S.Coprime Q)
    (hm : (W i x).natAbs=S*Q)
    (hsmall : ∀ m : ℕ, 1 ≤ m → m ≤ 26 → m.Coprime Q)
    (hv : IsUnit (V i x:ZMod Q)) {b : ℤ} (h : admissible P i x b) :
    filled i S Q x ∧ ∃ b' : ℤ, |b'| = |b| ∧ code i hc x = (b':ZMod (S*Q)) := by
  obtain ⟨h1,h2,hf,hg,b',hb',hb⟩ := signed hp h
  let G := quotient (F x)
  let m := mult (F x)
  rw [hm] at hg
  rw [← Int.natAbs_dvd,hm,Nat.cast_mul] at hb
  have hs := unit_cast (hg.of_dvd_right (dvd_mul_right S Q))
  have hq := unit_cast (hg.of_dvd_right (dvd_mul_left Q S))
  have hbS : (G:ZMod S)*(b':ZMod S)+(A i x:ZMod S)=0 := by
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr (dvd_trans (dvd_mul_right (S:ℤ) (Q:ℤ)) hb)
    push_cast at t
    exact t
  have hbQ : (G:ZMod Q)*(b':ZMod Q)+(A i x:ZMod Q)=0 := by
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr (dvd_trans (dvd_mul_left (Q:ℤ) (S:ℤ)) hb)
    push_cast at t
    exact t
  have hW : (W i x:ZMod Q)=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd,hm]
    exact dvd_mul_left _ _
  have ht : (b':ZMod Q)*(L i x:ZMod Q) = -(m:ZMod Q)*(V i x:ZMod Q)^2 := by
    have hi : W i x ∣ A i x*L i x - V i x ^ 2 * F x :=
      ⟨_,DirectionalCubic.reciprocalIdentity (i:ℤ) x.1 x.2.1 x.2.2⟩
    obtain ⟨t,ht⟩ := hi
    rw [hf] at ht
    have hu := congrArg (Int.cast (R:=ZMod Q)) ht
    push_cast at hu
    rw [hW,zero_mul,eq_neg_of_add_eq_zero_right hbQ] at hu
    apply hq.mul_right_inj.mp
    dsimp only [m,G] at *
    linear_combination -hu
  have hn : IsUnit (m:ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr (hsmall _ h1 h2)
  obtain ⟨hl,he⟩ := DirectionalCubic.poleUnit hn hv ht
  refine ⟨⟨h1,h2,hs,hl⟩,b',hb',?_⟩
  unfold code
  apply (chineseRemainder hc).injective
  rw [RingEquiv.apply_symm_apply,map_intCast]
  exact Prod.ext (inv_shift hs hbS) (he _ (ZMod.mul_inv_of_unit _ hl)).symm

set_option maxHeartbeats 2800000 in
theorem covered [NeZero (S*Q)] (hp : 26^200 ≤ P) (hc : S.Coprime Q)
    (hm : (W i x).natAbs=S*Q)
    (hsmall : ∀ m : ℕ, 1 ≤ m → m ≤ 26 → m.Coprime Q)
    (hv : IsUnit (V i x:ZMod Q)) {b : ℤ} (h : admissible P i x b) :
    filled i S Q x ∧ |angle (code i hc x)| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)| := by
  obtain ⟨h1,b',he,hb⟩ := fill_and_code hp hc hm hsmall hv h
  refine ⟨h1,?_⟩
  have hx : |(W i x:ℝ)| = ((S*Q:ℕ):ℝ) := by
    rw [← hm,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have he' : |(b':ℝ)| = |(b:ℝ)| := by exact_mod_cast he
  rw [hx,← he']
  exact smallAngle _ _ hb
end CubicPhase
end
end


-- Module Rectangle
section
/- Truncated orthogonality and the rectangular completion estimate. -/
namespace BoxFourier
open Finset
open scoped ComplexConjugate
noncomputable section
variable {q : ℕ} {ι : Type} {S : Finset ι} {ω : ι → ℤ → ℂ}
def clean (q : ℕ) (X : Finset ℤ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (q:ℤ) ∣ x-y → x=y

theorem clean_Icc {L R : ℤ} (h : (Icc L R).card ≤ q) : clean q (Icc L R) := by
  intro x hx y hy hd
  rw [Int.card_Icc] at h
  rw [mem_Icc] at hx hy
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem Ortho.energy (h : Ortho q S ω) {X : Finset ℤ} (hX : clean q X) :
    ∑ a ∈ S, ‖∑ x ∈ X, ω a x‖ ^ 2 = (X.card:ℝ) * q := by
  have hh : (∑ a ∈ S, (∑ x ∈ X, ω a x) * conj (∑ x ∈ X, ω a x)) = (X.card:ℂ)*q := by
    simp only [map_sum,sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ X, (q:ℂ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_comm]
        unfold Ortho at h
        simp_rw [h]
        rw [sum_eq_single_of_mem x hx, sub_self, if_pos (dvd_zero _)]
        exact fun y hy hne => if_neg (fun hd => hne (hX x hx y hy hd).symm)
      _ = _ := by simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul, Complex.ofReal_natCast,Complex.ofReal_natCast,← hh]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem rectangle {V : ℤ → ℂ} {C : ℝ} (h : Spectrum q V C) (hq : 0 < q)
    (_hc : 0 ≤ C) {X Y : Finset ℤ} (hx : clean q X) (hy : clean q Y) :
    ‖∑ x ∈ X, ∑ y ∈ Y, V (x+y)‖ ^ 2 ≤ C^2 * X.card * Y.card := by
  obtain ⟨ι,S,w,c,ho,ha,hn,hv⟩ := h
  let A := fun i => ∑ x ∈ X, w i x
  let B := fun i => ∑ y ∈ Y, w i y
  have he : (q:ℂ)*(∑ x ∈ X, ∑ y ∈ Y, V (x+y)) = ∑ i ∈ S, c i * (A i * B i) := by
    simp only [mul_sum,hv]
    rw [sum_comm]
    conv_lhs => arg 2; ext y; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    dsimp only [A,B]
    rw [sum_comm, sum_mul_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [ha i hi]
  have ht : ‖(q:ℂ)*(∑ x ∈ X, ∑ y ∈ Y, V (x+y))‖ ≤
      C * ∑ i ∈ S, ‖A i‖ * ‖B i‖ := by
    rw [he,mul_sum]
    apply norm_sum_le_of_le
    intro i hi
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hn i hi) (by positivity)
  rw [norm_mul,Complex.norm_natCast] at ht
  have h1 := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq S (fun i => ‖A i‖) (fun i => ‖B i‖)
  rw [show (∑ i ∈ S, ‖A i‖^2) = (X.card:ℝ)*q from ho.energy hx,
    show (∑ i ∈ S, ‖B i‖^2) = (Y.card:ℝ)*q from ho.energy hy] at h2
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^2 by positivity)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C))).trans_eq (by ring)
end
end BoxFourier
end


-- Module Average
section
/- Short interval completion by a moving average. The boundary loss is at
   most two shortened sums. No harmonic series or DFT convention is needed. -/
namespace BoxFourier
open Finset
noncomputable section
variable {V : ℤ → ℂ} {q : ℕ} {L R : ℤ} {C : ℝ}

theorem interval (L R : ℤ) (V : ℤ → ℂ) :
    ∑ t ∈ Icc L R, V t = ∑ i ∈ range (Icc L R).card, V (L+i) := by
  symm
  refine sum_nbij' (fun i : ℕ => L + (i : ℤ)) (fun t => (t-L).toNat)
    ?_ ?_ ?_ ?_ (fun i _ => rfl)
  all_goals intro i hi; simp only [mem_Icc,mem_range,Int.card_Icc] at hi ⊢;omega

theorem shift_error (hv : ∀ x, ‖V x‖ ≤ 1) (L R : ℤ) (j : ℕ) :
    ‖(∑ x ∈ Icc L R, V x) - ∑ x ∈ Icc L R, V (x+j)‖ ≤ 2*(j:ℝ) := by
  let n := (Icc L R).card
  let f := fun i : ℕ => V (L+i)
  have he := sum_range_add f n j
  rw [Nat.add_comm n j,sum_range_add] at he
  have ha (m : ℕ) : ‖∑ i ∈ range j, f (m+i)‖ ≤ (j:ℝ) := by
    exact (norm_sum_le_of_le _ (n:= fun _ => 1) (fun i _ => hv _)).trans (by simp)
  have h0 := ha 0
  simp only [zero_add] at h0
  rw [interval L R V,interval L R (fun x => V (x+j))]
  have ht : (∑ i ∈ range n, V (L+i+j)) = ∑ i ∈ range n, f (j+i) :=
    sum_congr rfl fun i _ => congrArg V (by omega)
  rw [ht]
  change ‖(∑ i ∈ range n, f i) - ∑ i ∈ range n, f (j+i)‖ ≤ _
  have hsub : (∑ i ∈ range n, f i) - ∑ i ∈ range n, f (j+i) =
      (∑ i ∈ range j, f i) - ∑ i ∈ range j, f (n+i) := by
    rw [sub_eq_sub_iff_add_eq_add]; exact he.symm
  rw [hsub]
  exact (norm_sub_le _ _).trans (by linarith [ha n])

theorem average (hv : ∀ x, ‖V x‖ ≤ 1) (L R : ℤ) (M : ℕ) :
    (M:ℝ)*‖∑ x ∈ Icc L R, V x‖ ≤
      ‖∑ y ∈ Icc 1 (M:ℤ), ∑ x ∈ Icc L R, V (x+y)‖ + 2*(M:ℝ)^2 := by
  let S := Icc 1 (M:ℤ)
  let T := ∑ x ∈ Icc L R, V x
  let g := fun y => ∑ x ∈ Icc L R, V (x+y)
  have hs : S.card = M := by rw [Int.card_Icc];omega
  have ht : (∑ _y ∈ S, T) = (M:ℂ)*T := by rw [sum_const,hs,nsmul_eq_mul]
  have he : ‖(M:ℂ)*T - ∑ y ∈ S, g y‖ ≤ 2*(M:ℝ)^2 := by
    rw [← ht,← sum_sub_distrib]
    refine (norm_sum_le_of_le S (n:=fun _ => 2*(M:ℝ)) ?_).trans (by
      rw [sum_const,hs,nsmul_eq_mul];exact le_of_eq (by ring))
    intro y hy
    have h := mem_Icc.mp hy
    have hx := shift_error hv L R y.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num))
  have ht' := norm_le_norm_sub_add ((M:ℂ)*T) (∑ y ∈ S, g y)
  rw [norm_mul,Complex.norm_natCast] at ht'
  exact ht'.trans ((add_le_add_left he _).trans_eq (add_comm _ _))
end
end BoxFourier
end


-- Module Window5
section
namespace BoxFourier
open Finset
noncomputable section
variable {V : ℤ → ℂ} {q : ℕ} {B C Y : ℝ} {L R : ℤ}

theorem window (h : Spectrum q V C) (hc : 0 ≤ C) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hY : 1 ≤ Y) (hyb : Y ≤ B) (hbq : B ≤ q) (hj : ((Icc L R).card:ℝ) ≤ B)
    (hs : C^2 * B ≤ Y^3) :
    ‖∑ t ∈ Icc L R, V t‖ ≤ 4*Y := by
  let M := ⌊Y⌋₊
  have hy : 0 < Y := by linarith
  have hm : 1 ≤ M := Nat.floor_pos.mpr hY
  have h0 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h1 : (M:ℝ) ≤ Y := Nat.floor_le hy.le
  have h2 : Y ≤ 2*M := by
    have h3 : Y < (M:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hm0 : (0:ℝ) < M := by linarith
  have hp : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp (hy.trans_le (hyb.trans hbq))
  have hk : (Icc 1 (M:ℤ)).card = M := by rw [Int.card_Icc];omega
  have hu := rectangle h hp hc
    (clean_Icc (L:=L) (R:=R) (Nat.cast_le.mp (hj.trans hbq)))
    (clean_Icc (L:=1) (R:=(M:ℤ)) (by rw [hk]; exact Nat.cast_le.mp (h1.trans (hyb.trans hbq))))
  rw [hk,sum_comm] at hu
  have he : C^2 * (Icc L R).card * M ≤ (2*(M:ℝ)*Y)^2 := by
    calc
      _ ≤ Y^3 * M := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hj (sq_nonneg C)).trans hs) hm0.le
      _ ≤ (4*(M:ℝ)) * (Y^2*M) := by
        rw [show Y^3 * M = Y * (Y^2*M) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have ht := le_of_sq_le_sq (hu.trans he) (by positivity)
  apply le_of_mul_le_mul_left _ hm0
  apply (average hv L R M).trans
  linarith only [ht,mul_le_mul_of_nonneg_left h1 hm0.le]

theorem interval_bound {J : ℕ} (h : Spectrum q V C) (hc : 0 ≤ C)
    (hv : ∀ t, ‖V t‖ ≤ 1) (hJ : 1 ≤ J) (hjb : (J:ℝ) ≤ B)
    (hbq : B ≤ q) (hj : ((Icc L R).card:ℝ) ≤ B) (hs : C^2 * (J:ℝ)^3 ≤ B^2) :
    ‖∑ t ∈ Icc L R, V t‖ / B ≤ 4/(J:ℝ) := by
  have hjr : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (0:ℝ) < J := by linarith
  have hB := hp.trans_le hjb
  have hs' : C^2 * B ≤ (B / (J:ℝ))^3 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs hB.le]
  rw [div_le_div_iff₀ hB hp,← le_div_iff₀ hp,mul_div_assoc]
  exact window h hc hv ((one_le_div hp).mpr hjb) (div_le_self hB.le hjr) hbq hj hs'
end
end BoxFourier
end


-- Module Twice
section
/- Local-to-global bound, with the defective primes accounted for only once. -/
namespace BoxFourier
open Finset CubicTone Real
noncomputable section
inductive Core (h r s : ℕ) : ℕ → ℕ → (ℤ → ℂ) → Prop
| one : Core h r s 1 0 (fun _ => 1)
| cons {p q n : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ} {a z : ZMod p} {W : ℤ → ℂ}
    (hp : 5 < p) (hc : p.Coprime q) (hr : ¬p ∣ r) (hs : ¬p ∣ s)
    (hχ : ToneOK χ) (ha : a=0 → p ∣ h) (hw : Core h r s q n W) :
    Core h r s (p*q) (n+1) (fun t => inverseWave χ a z t * W t)

variable {h r s q n j k : ℕ} {V W : ℤ → ℂ}
theorem Core.bound (hw : Core h r s q n W) : ∀ t, ‖W t‖ ≤ 1 := by
  induction hw with
  | one => simp
  | cons hp hc hr hs hχ ha hw ih =>
    intro t
    rw [norm_mul]
    exact mul_le_one₀ (inverseWave_bound hχ _ _ _) (norm_nonneg _) (ih _)

theorem Core.pos (hw : Core h r s q n W) : 0 < q := by
  induction hw with
  | one => decide
  | cons hp hc hr hs hχ ha hw ih => exact Nat.mul_pos (by omega) ih

theorem local_packet (H : FourBound) {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ}
    {a : ZMod p} (z : ZMod p) (hp : 5 < p) (hr : ¬p ∣ r) (hs : ¬p ∣ s)
    (hχ : ToneOK χ) (ha : a=0 → p ∣ h) (j k : ℕ) :
    ∃ (d : ℕ) (C : ℝ), d ∣ p ∧ d ∣ h*j*k ∧ 0 ≤ C ∧
    C^2 ≤ 225*p*d ∧ Spectrum p (squareDiff ((j:ℤ)*r) ((k:ℤ)*s) (inverseWave χ a z)) C := by
  by_cases hx : p ∣ h*j*k
  · refine ⟨p,p,dvd_rfl,hx,by positivity,?_,trivialSpectrum hχ a z _ _⟩
    nlinarith [sq_nonneg (p:ℝ)]
  have hn : a ≠ 0 := fun he => hx (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ha he) j) k)
  have hj : ¬p ∣ j := fun he => hx (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he h) k)
  have hk : ¬p ∣ k := fun he => hx (dvd_mul_of_dvd_right he _)
  have ne (m : ℕ) (hm : ¬p ∣ m) : (m:ZMod p) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (ZMod p) p m).mp hm
  refine ⟨1,15*√p,one_dvd _,one_dvd _,by positivity,?_,inverseSpectrum H hχ hn z _ _ ?_ ?_⟩
  · rw [mul_pow,sq_sqrt (by positivity),Nat.cast_one,mul_one]
    norm_num
  · push_cast;exact mul_ne_zero (ne j hj) (ne r hr)
  · push_cast;exact mul_ne_zero (ne k hk) (ne s hs)

theorem Core.packet (H : FourBound) (hw : Core h r s q n W) (j k : ℕ) :
    ∃ (d : ℕ) (C : ℝ), d ∣ q ∧ d ∣ h*j*k ∧ 0 ≤ C ∧
    C^2 ≤ 225^n*q*d ∧ Spectrum q (squareDiff ((j:ℤ)*r) ((k:ℤ)*s) W) C := by
  induction hw with
  | one =>
    refine ⟨1,1,dvd_rfl,one_dvd _,zero_le_one,by simp,?_⟩
    have ht : squareDiff ((j:ℤ)*r) ((k:ℤ)*s) (fun _ => 1) = fun _ => 1 := by
      funext t
      simp [squareDiff,PairShift.delta]
    rw [ht]
    exact BoxFourier.one
  | @cons p q n inst χ a z W hp hc hr hs hχ ha hw ih =>
    obtain ⟨d,C,hd,hn,hc',hv,ho⟩ := local_packet H z hp hr hs hχ ha j k
    obtain ⟨e,D,he,hm,hd',hw',ho'⟩ := ih
    refine ⟨d*e,C*D,Nat.mul_dvd_mul hd he,
      ((hc.of_dvd_left hd).of_dvd_right he).mul_dvd_of_dvd_of_dvd hn hm,
      mul_nonneg hc' hd',?_,?_⟩
    · rw [mul_pow]
      exact (mul_le_mul hv hw' (sq_nonneg _) (by positivity)).trans_eq (by push_cast;ring)
    · rw [squareDiff_prod]
      exact ho.mul ho' hc hc'
end
end BoxFourier
end


-- Module Double
section
namespace PairShift
open Finset
open scoped ComplexConjugate
noncomputable section
variable {L R : ℤ} {J r s : ℕ} {B T : ℝ} {f u v : ℤ → ℂ}

set_option maxHeartbeats 2800000 in
theorem once (hB : 0 < B) (hJ : 1 ≤ J) (hT : 0 ≤ T)
    (hlen : ((Icc L R).card : ℝ) ≤ B) (hr : (J:ℝ)*r ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) (per : Function.Periodic u (r:ℤ))
    (corr : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ t : ℤ, t ≤ R →
       ‖∑ x ∈ Icc L t, delta ((j:ℤ)*r) f x‖ / B ≤ T) :
    (‖∑ x ∈ Icc L R, f x * u x‖ / B)^2 ≤ 2*((J:ℝ)⁻¹+T) := by
  let X := panel L R r J
  let a := item L R r f
  let g := fun x => ∑ i ∈ range J, a i x
  let z := ∑ x ∈ Icc L R, f x * u x
  have hj : 0 < (J:ℝ) := by positivity
  have hz : (J:ℂ)*z = ∑ x ∈ X, g x * u x := by
    simp only [g,sum_mul]
    rw [sum_comm]
    have he (i : ℕ) (hi : i ∈ range J) : (∑ x ∈ X, a i x*u x)=z :=
      unshift L R f u per hi
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]
  have he : ∑ x ∈ X, ‖g x‖^2 ≤ (J:ℝ)*(B+J*(T*B)) := by
    apply gram (a:=a) hB.le (mul_nonneg hT hB.le)
    intro i hi j hj' hij
    unfold a X
    rw [cross L R r f hij hj']
    split
    · next h =>
      subst j
      simp only [tsub_self,Nat.cast_zero,zero_mul,sub_zero]
      have h1 (x : ℤ) (_ : x ∈ Icc L R) : ‖delta 0 f x‖ ≤ 1 := bounded hf _ _
      exact (norm_sum_le_of_le _ h1).trans (by simpa using hlen.trans (le_add_of_nonneg_right (mul_nonneg hT hB.le)))
    · next h =>
      rw [zero_add]
      have h₁ := mem_range.mp hj'
      exact (div_le_iff₀ hB).mp (corr (j-i) (by omega) (by omega) _ (sub_le_self _ (by positivity)))
  have hz' : (J:ℝ)*‖z‖ ≤ ∑ x ∈ X, 1 * ‖g x‖ := by
    rw [← Complex.norm_natCast,← norm_mul,hz]
    exact norm_sum_le_of_le _ (fun x _ => by
      rw [norm_mul,mul_comm];exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))
  have hh := (pow_le_pow_left₀ (by positivity) hz' 2).trans
      (sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) (fun x => ‖g x‖))
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hr' := hh.trans (mul_le_mul (extent hlen hr) he (by positivity) (by positivity))
  change (‖z‖/B)^2 ≤ _
  rw [div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ)^2 by positivity)
  rw [mul_pow] at hr'
  exact hr'.trans_eq (by field_simp)

set_option maxHeartbeats 2800000 in
theorem twice (hB : 0 < B) (hJ : 1 ≤ J) (hlen : ((Icc L R).card : ℝ) ≤ B)
    (hr : (J:ℝ)*r ≤ B) (hs : (J:ℝ)*s ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (pr : Function.Periodic u (r:ℤ)) (ps : Function.Periodic v (s:ℤ))
    (corr : ∀ j k : ℕ, 1 ≤ j → j ≤ J → 1 ≤ k → k ≤ J → ∀ t : ℤ, t ≤ R →
      ‖∑ x ∈ Icc L t, delta ((k:ℤ)*s) (delta ((j:ℤ)*r) f) x‖ / B ≤ 4/(J:ℝ)) :
    (‖∑ x ∈ Icc L R, f x * (u x * v x)‖ / B)^4 ≤ 88/(J:ℝ) := by
  have hj : 0 < (J:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hfv (x : ℤ) : ‖f x * v x‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hv _)
  have h2 : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ t : ℤ, t ≤ R →
      ‖∑ x ∈ Icc L t, delta ((j:ℤ)*r) (fun x => f x * v x) x‖ / B ≤
        Real.sqrt (10/(J:ℝ)) := by
    intro j ha hb t ht
    have hc : ((Icc L t).card:ℝ) ≤ B :=
      (Nat.cast_le.mpr (card_le_card (Icc_subset_Icc le_rfl ht))).trans hlen
    have h := once hB hJ (show 0 ≤ 4/(J:ℝ) by positivity) hc hs
      (bounded hf ((j:ℤ)*r)) (bounded hv ((j:ℤ)*r)) (repeats ps _)
      (fun k ka kb _ hu => corr j k ha hb ka kb _ (hu.trans ht))
    simp_rw [distribute]
    exact Real.le_sqrt_of_sq_le (h.trans_eq (by ring))
  have hb := once hB hJ (Real.sqrt_nonneg _) hlen hr hfv hu pr h2
  have hc : (J:ℝ)⁻¹^2 ≤ (J:ℝ)⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by decide)
  have eq (x : ℤ) : f x * (u x * v x) = f x * v x * u x := by ring
  simp_rw [eq]
  rw [show 4=2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hb 2).trans
  have he := Real.sq_sqrt (show 0 ≤ 10/(J:ℝ) by positivity)
  simp only [div_eq_mul_inv] at he ⊢
  nlinarith only [he,hc,sq_nonneg ((J:ℝ)⁻¹ - Real.sqrt (10*(J:ℝ)⁻¹))]
end
end PairShift
end


-- Module AB
section
/- The complete double-differencing estimate. The integer condition on J
   pays simultaneously for the two exceptional shifts and smoothing. -/
namespace BoxFourier
open Finset CubicTone
noncomputable section
variable {h r s q n J : ℕ} {W U V : ℤ → ℂ} {L R : ℤ} {B : ℝ}

set_option maxHeartbeats 2800000 in
theorem Core.terminal (H : FourBound) (hw : Core h r s q n W) (hh : 1 ≤ h)
    (hJ : 1 ≤ J) (hjb : (J:ℝ) ≤ B) (hbq : B ≤ q)
    (budget : (225:ℝ)^n*q*h*J^5 ≤ B^2) (hj : ((Icc L R).card:ℝ) ≤ B)
    {j k : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ J) (hk1 : 1 ≤ k) (hk2 : k ≤ J) :
    ‖∑ x ∈ Icc L R, squareDiff ((j:ℤ)*r) ((k:ℤ)*s) W x‖ / B ≤ 4/(J:ℝ) := by
  obtain ⟨d,C,_,hd,hc,hs,ho⟩ := hw.packet H j k
  have hd' : (d:ℝ) ≤ (h:ℝ)*J*J := by
    exact_mod_cast (Nat.le_of_dvd (show 0 < h*j*k by positivity) hd).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj2) hk2)
  apply interval_bound ho hc (squareDiff_bound hw.bound _ _) hJ hjb hbq hj
  calc
    _ ≤ ((225:ℝ)^n*q*(h*J*(J:ℝ)))*(J:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hd' (by positivity)))
        (by positivity)
    _ = (225:ℝ)^n*q*h*J^5 := by ring
    _ ≤ _ := budget

set_option maxHeartbeats 2800000 in
theorem double (H : FourBound) (hw : Core h r s q n W) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (hjb : (J:ℝ) ≤ B) (hbq : B ≤ q)
    (budget : (225:ℝ)^n*q*h*J^5 ≤ B^2) (hj : ((Icc L R).card:ℝ) ≤ B)
    (hr : (J:ℝ)*r ≤ B) (hs : (J:ℝ)*s ≤ B)
    (hu : ∀ t, ‖U t‖ ≤ 1) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hp : Function.Periodic U (r:ℤ)) (hp' : Function.Periodic V (s:ℤ)) :
    (‖∑ x ∈ Icc L R, W x * (U x * V x)‖ / B)^4 ≤ 88 / (J:ℝ) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hjb
  apply PairShift.twice hB hJ hj hr hs hw.bound hu hv hp hp'
  intro j k hj1 hj2 hk1 hk2 t ht
  exact hw.terminal H hh hJ hjb hbq budget
    ((Nat.cast_le.mpr (card_le_card (Icc_subset_Icc le_rfl ht))).trans hj) hj1 hj2 hk1 hk2
end
end BoxFourier
end


-- Module Slab
section
/- One actual progression is a product of two bounded periodic functions
   and squarefree local reciprocal waves. -/
noncomputable section
namespace BoxFourier
open Finset CubicTone
structure Row where
  L : ℤ
  R : ℤ
  r : ℕ
  s : ℕ
  q : ℕ
  n : ℕ
  width : ℝ
  α : ℂ
  U : ℤ → ℂ
  V : ℤ → ℂ
  W : ℤ → ℂ

namespace Row
def dom (a : Row) := Icc a.L a.R
def value (a : Row) (t : ℤ) := (a.α * (a.W t * (a.U t * a.V t))).re
structure Valid (a : Row) (h K : ℕ) : Prop where
  core : Core h a.r a.s a.q a.n a.W
  base : (K:ℝ)^8 ≤ a.width
  room : a.width ≤ a.q
  size : (a.dom.card:ℝ) ≤ a.width
  left : (K:ℝ)^8*a.r ≤ a.width
  right : (K:ℝ)^8*a.s ≤ a.width
  cost : (225:ℝ)^a.n*a.q*h*K^40 ≤ a.width^2
  unit : ‖a.α‖ ≤ 1
  u : ∀ t, ‖a.U t‖ ≤ 1
  v : ∀ t, ‖a.V t‖ ≤ 1
  pr : Function.Periodic a.U (a.r:ℤ)
  ps : Function.Periodic a.V (a.s:ℤ)

theorem estimate4 (H : FourBound) {a : Row} {h K : ℕ} (ha : Valid a h K) (hh : 1 ≤ h) (hk : 1 ≤ K) :
    |∑ y ∈ a.dom, a.value y| * (K:ℝ)^2 ≤ 4 * a.width := by
  have hk' : 0 < (K:ℝ) := by positivity
  have hB : 0 < a.width := lt_of_lt_of_le (by positivity) ha.base
  have hd := double H (L:=a.L) (R:=a.R) ha.core hh (Nat.one_le_pow 8 K hk)
    (by rw [Nat.cast_pow]; exact ha.base) ha.room
    (by rw [Nat.cast_pow,← pow_mul]; exact ha.cost) ha.size
    (by rw [Nat.cast_pow];exact ha.left) (by rw [Nat.cast_pow];exact ha.right)
    ha.u ha.v ha.pr ha.ps
  let z := ∑ y ∈ a.dom, a.W y * (a.U y * a.V y)
  rw [Nat.cast_pow] at hd
  have h1 : (‖z‖/a.width*K^2)^4 ≤ (4:ℝ)^4 := by
    rw [mul_pow,← pow_mul]
    exact ((le_div_iff₀ (by positivity)).mp hd).trans (by norm_num)
  have h2 : ‖z‖/a.width*K^2 ≤ (4:ℝ) := by
    rw [show 4=2*2 from rfl,pow_mul,pow_mul] at h1
    exact le_of_sq_le_sq (le_of_sq_le_sq h1 (by positivity)) (by norm_num)
  have he : (∑ y ∈ a.dom, a.value y) = (a.α*z).re := by
    simp only [value,z,mul_sum,Complex.re_sum]
  rw [he]
  have hu := (Complex.abs_re_le_norm (a.α*z)).trans
    ((norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg z) ha.unit))
  apply (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
  rw [div_mul_eq_mul_div] at h2
  exact (div_le_iff₀ hB).mp h2
theorem estimate (H : FourBound) {a : Row} {h K : ℕ} (ha : Valid a h K) (hh : 1 ≤ h) (hk : 1 ≤ K) :
    |∑ y ∈ a.dom, a.value y| * (K:ℝ)^2 ≤ 33 * a.width :=
  (estimate4 H ha hh hk).trans (mul_le_mul_of_nonneg_right (by norm_num) ((by positivity : (0:ℝ) ≤ (K:ℝ)^8).trans ha.base))
end Row
end BoxFourier
end
end


-- Module Partition5
section
/- A finite arithmetic certificate. It has pointwise identities, disjoint
   coordinates, and widths. There is no assumption on cancellation in a sum. -/
noncomputable section
namespace NormTest
open BoxFourier Finset BoxImage CosRoute Real
open scoped Classical
variable {D d e P H h K : ℕ} {U : Finset Pt} {f : Pt → ℝ} {C : ℝ}

def sample (U : Finset Pt) (f : Pt → ℝ) (h d e : ℕ) (x : Pt) :=
  if x ∈ U then atom d x * atom e x * cos (h*f x) else 0

theorem atomBound (hd : d ∈ indices D) (x : Pt) : |atom d x| ≤ 1 := by
  unfold atom
  rw [abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨h0,h1⟩ := etaBound ((mem_filter.mp hd).2.2 _ hpr hpd)
  split
  · norm_num
  · exact (abs_of_nonneg h0).le.trans h1

theorem sampleBound (hd : d ∈ indices D) (he : e ∈ indices D) (x : Pt) :
    |sample U f h d e x| ≤ 1 := by
  unfold sample
  split
  · rw [abs_mul,abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (atomBound hd x) (abs_nonneg _) (atomBound he x))
      (abs_nonneg _) (abs_cos_le_one _)
  · simp

def Tiling (C : ℝ) (P H K h : ℕ) (g : Pt → ℝ) : Prop :=
  ∃ (E : Finset Pt) (m : ℕ) (a : Fin m → Row) (coord : Fin m → ℤ → Pt),
    E ⊆ B H ∧ (E.card:ℝ)*K^2 ≤ C*P ∧
    (∀ j, (a j).Valid h K) ∧ (∑ j, (a j).width) ≤ C*P ∧
    let A := univ.sigma (fun j => (a j).dom)
    let place : (Σ _j : Fin m, ℤ) → Pt := fun z => coord z.1 z.2
    Set.InjOn place A ∧ A.image place ⊆ B H \ E ∧
    (∀ x ∈ B H \ E, x ∉ A.image place → g x = 0) ∧
    (∀ j, ∀ t ∈ (a j).dom, g (coord j t) = (a j).value t)

theorem Tiling.estimate (wb : BoxFourier.FourBound) {g : Pt → ℝ} (tiles : Tiling C P H K h g)
    (hg : ∀ x, |g x| ≤ 1) (hk : 1 ≤ K) (hh : 1 ≤ h) :
    |∑ x ∈ B H, g x| * (K:ℝ)^2 ≤ 34*C*P := by
  obtain ⟨E,m,a,coord,he,he',ha,hb,ht⟩ := tiles
  let A := univ.sigma (fun j => (a j).dom)
  let place : (Σ _j : Fin m, ℤ) → Pt := fun z => coord z.1 z.2
  obtain ⟨hi,hi',hz,heq⟩ := ht
  have eq : (∑ x ∈ B H \ E, g x) = ∑ j, ∑ t ∈ (a j).dom, (a j).value t := by
    rw [← sum_subset hi' hz,sum_image hi,sum_sigma]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t h => heq j t h
  have hx : |∑ x ∈ E, g x| ≤ (E.card:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hg i)).trans_eq (by simp))
  have hy : |∑ j, ∑ t ∈ (a j).dom, (a j).value t| * (K:ℝ)^2 ≤ 33*(C*P) := by
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans
    rw [sum_mul]
    apply (sum_le_sum (fun j _ => Row.estimate wb (ha j) hh hk)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  rw [← sum_sdiff he,eq]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)).trans
  rw [add_mul]
  exact (add_le_add hy ((mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans he')).trans_eq (by ring)

theorem sampleTotal (hu : U ⊆ B H) (f : Pt → ℝ) (h d e : ℕ) :
    (∑ x ∈ B H, sample U f h d e x) = ∑ x ∈ U, atom d x * atom e x * cos (h*f x) := by
  unfold sample
  rw [← sum_filter,show (B H).filter (fun x => x ∈ U) = U by
    ext x; rw [mem_filter]; exact and_iff_right_of_imp (fun h => hu h)]
end NormTest
end
end


-- Module Scale5
section
/- Integer cutoffs with a finite search construction. -/
namespace NormTest
open Real
variable {P H K D : ℕ}

set_option maxHeartbeats 2800000 in
def Cut (K D : ℕ) := D^32 ≤ K ∧ K < (D+1)^32

set_option maxHeartbeats 2800000 in
theorem makeCut (K : ℕ) (hk : 1 ≤ K) : ∃ D, Cut K D := by
  have h : ∃ d : ℕ, K < (d+1)^32 :=
    ⟨K,Nat.lt_succ_self K |>.trans_le (Nat.le_self_pow (by decide) _)⟩
  let d := Nat.find h
  have hh : K < (d+1)^32 := Nat.find_spec h
  have hn : d ≠ 0 := by intro e; rw [e] at hh; norm_num at hh;omega
  have ht := Nat.find_min h (show d-1 < d by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
  exact ⟨d,le_of_not_gt ht,hh⟩

set_option maxHeartbeats 2800000 in
theorem largeK (T : ℕ) (hn : (T^160)^3 ≤ P)
    (hp : 2*P < (H+1)^3) (hK : H < (K+1)^160) : T ≤ K := by
  by_contra! h
  have hx := Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (show K+1 ≤ T from h) 160) 3
  have he := Nat.pow_le_pow_left (show H+1 ≤ (K+1)^160 from hK) 3
  omega

set_option maxHeartbeats 2800000 in
theorem Cut.low (hd : Cut K D) {m : ℕ} (hk : m^32 ≤ K) : m ≤ D := by
  by_contra! h
  exact hd.2.not_ge ((Nat.pow_le_pow_left h 32).trans hk)

set_option maxHeartbeats 2800000 in
theorem castlog {m : ℕ} (hp : 0 < P) (h : P ≤ D^m) :
    log (P:ℝ) ≤ (m:ℝ)*log D := by
  have hx := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hp) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Real.log_pow] at hx
  exact hx

set_option maxHeartbeats 2800000 in
theorem Cut.works (hd : Cut K D) (hd' : 4 ≤ D)
    (hH : H^3 ≤ 2*P) (hp : 2*P < (H+1)^3) (hk : K^160 ≤ H) (hK : H < (K+1)^160) :
    D^200 ≤ P ∧ log P ≤ 24000*log D ∧ ((D:ℝ)+1)^2 ≤ K := by
  have hx : (D+1)^2 ≤ D^3 := by
    calc
      _ ≤ (2*D)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*D^2 := by ring
      _ ≤ D*D^2 := Nat.mul_le_mul_right _ hd'
      _ = D^3 := by ring
  have hp' : D^200 ≤ P := by
    have ht : 2*D^200 ≤ 2*P := calc
      _ ≤ D*D^200 := Nat.mul_le_mul_right _ (by omega)
      _ = D^201 := by ring
      _ ≤ D^(32*160*3) := Nat.pow_le_pow_right (by omega) (by decide)
      _ = ((D^32)^160)^3 := by rw [pow_mul,pow_mul]
      _ ≤ H^3 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hd.1 _).trans hk) _
      _ ≤ _ := hH
    omega
  refine ⟨hp',?_,by exact_mod_cast hx.trans ((Nat.pow_le_pow_right (by omega : 0 < D)
    (by decide : 3 ≤ 32)).trans hd.1)⟩
  have he : P ≤ D^24000 := calc
    _ ≤ (H+1)^3 := by omega
    _ ≤ ((K+1)^160)^3 := Nat.pow_le_pow_left hK _
    _ ≤ (((D+1)^32)^160)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hd.2 _) _
    _ = ((D+1)^2)^(16*160*3) := by simp only [← pow_mul]
    _ ≤ (D^3)^(16*160*3) := Nat.pow_le_pow_left hx _
    _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by decide)
  have hp0 : 0 < P := lt_of_lt_of_le (pow_pos (by omega) _) hp'
  have ht := castlog hp0 he
  norm_num only [Nat.cast_ofNat] at ht
  exact ht
end NormTest
end


-- Module Route5
section
namespace NormTest
open Finset Filter BoxImage CosRoute Real
noncomputable section
open scoped Classical
/-- Remaining arithmetic data. Each identity in Tiling is pointwise,
    and the partition may change with the atom pair and frequency. -/
def Arithmetic : Prop :=
  ∃ C : ℝ, 2500 ≤ C ∧ ∃ T : ℕ, ∀ P H K D : ℕ, T ≤ K → 1 ≤ K →
    H^3 ≤ 2*P → 2*P < (H+1)^3 → K^160 ≤ H → H < (K+1)^160 → Cut K D →
    ∀ i ∈ ShortPencil.Dirs K, ∃ (U : Finset Pt) (f : Pt → ℝ), U ⊆ B H ∧
      (∀ x ∈ B H, tag P H i x → ∀ b : ℤ, admissible P i x b →
        x ∈ U ∧ |f x| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)|) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ K → ∀ d ∈ indices D, ∀ e ∈ indices D,
        Tiling C P H K h (sample U f h d e)

theorem fromArithmetic (wb : BoxFourier.FourBound) (a : Arithmetic) : Last := by
  obtain ⟨C,hc,T,ha⟩ := a
  have hc0 : 0 < C := by linarith
  refine ⟨68*C,by linarith,?_⟩
  intro dmin
  let m := max 4 dmin
  let L := max T (m^32)
  refine ⟨(L^160)^3+1,?_⟩
  intro P H K hP ht hp hk ha1 hb
  have hp0 : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hk' : (0:ℝ) < K := Nat.cast_pos.mpr hk
  have hl := largeK L (show (L^160)^3 ≤ P by omega) hp hb
  obtain ⟨D,hd⟩ := makeCut K hk
  have hm := hd.low ((le_max_right _ _).trans hl)
  have hd' : 4 ≤ D := (le_max_left _ _).trans hm
  obtain ⟨hs,hlog,hb'⟩ := hd.works hd' ht hp ha1 hb
  refine ⟨D,(le_max_right _ _).trans hm,hlog,hs,?_⟩
  intro i hi
  obtain ⟨U,f,hu,hf,hrow⟩ := ha P H K D ((le_max_left _ _).trans hl) hk ht hp ha1 hb hd i hi
  refine ⟨U,f,hu,hf,?_⟩
  intro h hh hh' d hD e hE
  have hr := (hrow h hh hh' d hD e hE).estimate wb (fun x => sampleBound hD hE x) hk hh
  rw [sampleTotal hu] at hr
  have he := DirectionalCount.scale P H K hp hk hb
  let Z := (P:ℝ)^(1-1/500:ℝ)
  have hz : 0 ≤ Z := Real.rpow_nonneg hp0.le _
  have hid : (P:ℝ) = (P:ℝ)^(1/500:ℝ) * Z := by
    unfold Z
    rw [← Real.rpow_add hp0,add_sub_cancel,Real.rpow_one]
  have hm' : (P:ℝ) ≤ 2*K*Z := hid.le.trans (mul_le_mul_of_nonneg_right he hz)
  apply le_trans (le_abs_self _)
  have den : 0 < ((D:ℝ)+1)^2 := pow_pos (by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) _
  apply (le_div_iff₀ den).mpr
  apply le_of_mul_le_mul_right _ hk'
  calc
    _ ≤ |∑ x ∈ U, atom d x * atom e x * cos (h*f x)| * (K:ℝ)^2 := by
      rw [sq (K:ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)) hk'.le
    _ ≤ 34*C*P := hr
    _ ≤ 34*C*(2*K*Z) := mul_le_mul_of_nonneg_left hm' (mul_pos (by norm_num) hc0).le
    _ = _ := by unfold Z;ring

theorem mo474015 (wb : BoxFourier.FourBound) (a : Arithmetic) : type_of% @OMA.S_mo_474015.main :=
  originalFromLast (fromArithmetic wb a)
theorem density474015 (wb : BoxFourier.FourBound) (a : Arithmetic) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((MO474015.Dyadic.shell ε P).ncard : ℝ) * Real.log P :=
  densityFromLast (fromArithmetic wb a) r hr
end
end NormTest
end


-- Module Fibre5
section
/- One choice of modulus split and angle for all tests at a given direction. -/
namespace CubicPhase
open BoxImage CosRoute NormTest ZMod
open scoped Classical
noncomputable section

structure Split (i : ℕ) (x : Pt) where
  S : ℕ
  Q : ℕ
  pos : S*Q ≠ 0
  hc : S.Coprime Q
  hm : (W i x).natAbs = S*Q
  hs : ∀ m : ℕ, 1 ≤ m → m ≤ 26 → m.Coprime Q
  hv : IsUnit (V i x:ZMod Q)

abbrev Choice (i : ℕ) := ∀ x : Pt, Option (Split i x)

variable {P H K i D : ℕ}
def usePoint (σ : Choice i) (x : Pt) : Prop :=
  match σ x with
  | none => True
  | some a => filled i a.S a.Q x
def U (P H : ℕ) (σ : Choice i) :=
  (B H).filter fun x => tag P H i x ∧ usePoint σ x
def phase (σ : Choice i) (x : Pt) : ℝ :=
  match σ x with
  | none => 0
  | some a =>
    letI : NeZero (a.S*a.Q) := ⟨a.pos⟩
    angle (code i a.hc x)

theorem covers (σ : Choice i) (hp : 26^200 ≤ P) {x : Pt} (hx : x ∈ B H)
    (ht : tag P H i x) {b : ℤ} (hb : admissible P i x b) :
    x ∈ U P H σ ∧ |phase σ x| * |(W i x:ℝ)| ≤ 8 * |(b:ℝ)| := by
  rw [U,Finset.mem_filter]
  simp only [hx,ht,true_and]
  unfold phase usePoint
  cases σ x with
  | none => simp
  | some a =>
    let : NeZero (a.S*a.Q) := ⟨a.pos⟩
    exact covered hp a.hc a.hm a.hs a.hv hb

def Layout : Prop :=
  ∃ C : ℝ, 2500 ≤ C ∧ ∃ T : ℕ, ∀ P H K D : ℕ, T ≤ K → 1 ≤ K →
    H^3 ≤ 2*P → 2*P < (H+1)^3 → K^160 ≤ H → H < (K+1)^160 → Cut K D →
    ∀ i ∈ ShortPencil.Dirs K, ∃ σ : Choice i,
      ∀ h : ℕ, 1 ≤ h → h ≤ K → ∀ d ∈ indices D, ∀ e ∈ indices D,
        Tiling C P H K h (sample (U P H σ) (phase σ) h d e)

theorem arithmetic (hh : Layout) : Arithmetic := by
  obtain ⟨C,hc,T,ha⟩ := hh
  refine ⟨C,hc,max 26 T,?_⟩
  intro P H K D hn hk ht hp ha1 hb hd i hi
  have h0 : 26^200 ≤ P := by
    have hP : 2*26^200 ≤ 2*P := calc
      _ ≤ K*K^200 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = K^201 := by ring
      _ ≤ (K^160)^3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hk (by decide)
      _ ≤ H^3 := Nat.pow_le_pow_left ha1 _
      _ ≤ _ := ht
    omega
  obtain ⟨σ,hσ⟩ := ha P H K D (by omega) hk ht hp ha1 hb hd i hi
  exact ⟨U P H σ,phase σ,Finset.filter_subset _ _,fun _ hx h _ => covers σ h0 hx h,hσ⟩

theorem normLast (wb : BoxFourier.FourBound) (h : Layout) : NormTest.Last := fromArithmetic wb (arithmetic h)
theorem original (wb : BoxFourier.FourBound) (h : Layout) : type_of% @OMA.S_mo_474015.main :=
  NormTest.originalFromLast (normLast wb h)
end
end CubicPhase
end


-- Module Character5
section
/- Splitting an injective additive character by the two coordinate axes of CRT
   avoids fixing compatible roots of unity for the different moduli. -/
namespace CubicPhase
open BoxFourier ZMod
open scoped ComplexConjugate Classical
noncomputable section
variable {m n : ℕ}

structure Tone (n : ℕ) where
  ψ : ZMod n → ℂ
  inj : Function.Injective ψ
  norm : ∀ x, ‖ψ x‖ = 1
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  zero : ψ 0 = 1

def standard (n : ℕ) [NeZero n] : Tone n where
  ψ := ZMod.stdAddChar
  inj := ZMod.injective_stdAddChar
  norm _ := Circle.norm_coe _
  add := AddChar.map_add_eq_mul _
  zero := AddChar.map_zero_eq_one _

theorem Tone.prime [Fact n.Prime] (τ : Tone n) : CubicTone.ToneOK τ.ψ := by
  refine ⟨τ.norm,?_,fun h => one_ne_zero (τ.inj (h.trans τ.zero.symm))⟩
  intro x y
  have hey : τ.ψ y * conj (τ.ψ y) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,τ.norm];norm_num
  calc
    τ.ψ (x - y) = τ.ψ (x-y) * (τ.ψ y * conj (τ.ψ y)) := by rw [hey,mul_one]
    _ = _ := by rw [← mul_assoc,← τ.add,sub_add_cancel]

def Tone.first (τ : Tone (m*n)) (h : m.Coprime n) : Tone m where
  ψ x := τ.ψ ((chineseRemainder h).symm (x,0))
  inj := fun x y he => congrArg Prod.fst ((chineseRemainder h).symm.injective (τ.inj he))
  norm _ := τ.norm _
  add x y := by rw [← τ.add,← map_add];simp
  zero := by rw [show ((0,0) : ZMod m × ZMod n) = 0 from rfl,map_zero,τ.zero]

def Tone.second (τ : Tone (m*n)) (h : m.Coprime n) : Tone n where
  ψ x := τ.ψ ((chineseRemainder h).symm (0,x))
  inj := fun x y he => congrArg Prod.snd ((chineseRemainder h).symm.injective (τ.inj he))
  norm _ := τ.norm _
  add x y := by rw [← τ.add,← map_add];simp
  zero := by rw [show ((0,0) : ZMod m × ZMod n) = 0 from rfl,map_zero,τ.zero]

theorem Tone.split (τ : Tone (m*n)) (h : m.Coprime n) (x : ZMod (m*n)) :
    τ.ψ x = (τ.first h).ψ (chineseRemainder h x).1 *
      (τ.second h).ψ (chineseRemainder h x).2 := by
  dsimp only [first,second]
  rw [← τ.add,← map_add]
  have he (t : ZMod m × ZMod n) : (t.1,0)+(0,t.2)=t := by ext <;> simp
  rw [he,RingEquiv.symm_apply_apply]

def Tone.pulse (τ : Tone n) (a z : ZMod n) (t : ℤ) : ℂ :=
  if IsUnit ((t:ZMod n)-z) then τ.ψ (a * ((t:ZMod n)-z)⁻¹) else 0

theorem Tone.bound (τ : Tone n) (a z : ZMod n) (t : ℤ) : ‖τ.pulse a z t‖ ≤ 1 := by
  unfold pulse
  split <;> simp [τ.norm]

theorem Tone.period (τ : Tone n) (a z : ZMod n) :
    Function.Periodic (τ.pulse a z) (n:ℤ) := by
  intro t
  simp [pulse]

theorem Tone.in_field [Fact n.Prime] (τ : Tone n) (a z : ZMod n) :
    τ.pulse a z = inverseWave τ.ψ a z := by
  funext t
  simp [pulse, inverseWave, isUnit_iff_ne_zero,sub_eq_zero,div_eq_mul_inv]
end
end CubicPhase
end


-- Module CRT5
section
namespace CubicPhase
open BoxFourier ZMod
open scoped Classical
noncomputable section
variable {m n : ℕ}
theorem splitUnit (hc : m.Coprime n) (x : ZMod (m*n)) :
    IsUnit x ↔ IsUnit (chineseRemainder hc x).1 ∧ IsUnit (chineseRemainder hc x).2 := by
  rw [← Prod.isUnit_iff]
  exact ⟨fun h => h.map _,fun h => by
    simpa using h.map (chineseRemainder hc).symm⟩

theorem splitInv (hc : m.Coprime n) {x : ZMod (m*n)} (h : IsUnit x) :
    chineseRemainder hc x⁻¹ =
      ((chineseRemainder hc x).1⁻¹,(chineseRemainder hc x).2⁻¹) := by
  have he := congrArg (chineseRemainder hc) (ZMod.mul_inv_of_unit x h)
  rw [map_mul,map_one] at he
  exact Prod.ext (ZMod.inv_eq_of_mul_eq_one _ _ _ (congrArg Prod.fst he)).symm
    (ZMod.inv_eq_of_mul_eq_one _ _ _ (congrArg Prod.snd he)).symm

theorem pulse_split (hc : m.Coprime n) (τ : Tone (m*n)) (a z : ZMod (m*n)) :
    τ.pulse a z = fun t =>
      (τ.first hc).pulse (chineseRemainder hc a).1 (chineseRemainder hc z).1 t *
      (τ.second hc).pulse (chineseRemainder hc a).2 (chineseRemainder hc z).2 t := by
  funext t
  let x := (t:ZMod (m*n))-z
  have hx : IsUnit x ↔ IsUnit ((t:ZMod m) - (chineseRemainder hc z).1) ∧
      IsUnit ((t:ZMod n) - (chineseRemainder hc z).2) := by
    simpa only [x,map_sub,map_intCast,Prod.fst_sub,Prod.snd_sub,Prod.fst_intCast,
      Prod.snd_intCast] using splitUnit hc x
  unfold Tone.pulse
  by_cases hh : IsUnit x
  · obtain ⟨h1,h2⟩ := hx.mp hh
    rw [if_pos hh,if_pos h1,if_pos h2,τ.split hc,map_mul,splitInv hc hh]
    simp [x]
  · rw [if_neg hh]
    by_cases h1 : IsUnit ((t:ZMod m) - (chineseRemainder hc z).1)
    · rw [if_neg (show ¬IsUnit ((t:ZMod n) - (chineseRemainder hc z).2) from
        fun h2 => hh (hx.mpr ⟨h1,h2⟩)),mul_zero]
    · rw [if_neg h1,zero_mul]

theorem core_crt {q h r s : ℕ} (hq : Squarefree q)
    (hr : q.Coprime r) (hs : q.Coprime s) (hg : ∀ p ∈ q.primeFactors, 5 < p)
    (τ : Tone q) (a z : ZMod q) (ha : IsUnit a) :
    Core h r s q q.primeFactors.card (τ.pulse ((h:ZMod q)*a) z) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · subst q
      have he : τ.pulse ((h:ZMod 1)*a) z = fun _ => 1 := by
        funext t
        rw [Tone.pulse,if_pos (by rw [Subsingleton.elim ((t:ZMod 1)-z) 1];exact isUnit_one)]
        exact (congrArg τ.ψ (Subsingleton.elim _ 0)).trans τ.zero
      rw [he,Nat.primeFactors_one,Finset.card_empty]
      exact Core.one
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨v,hpv⟩ := hpd
    have hlt : v < q := by
      have hv : 0 < v := Nat.pos_of_ne_zero fun he => hq.ne_zero (by rw [hpv,he,mul_zero])
      exact hpv.symm ▸ (show v < p*v by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hv)
    subst q
    have hc := Nat.coprime_of_squarefree_mul hq
    have hv := ((Nat.squarefree_mul hc).mp hq).2
    have hi : p ∉ v.primeFactors := fun hmem =>
      (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors hmem)
    have hf : (p*v).primeFactors = insert p v.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hv.ne_zero, hp.primeFactors,Finset.singleton_union]
    rw [hf] at hg ⊢
    rw [Finset.card_insert_of_notMem hi]
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hap,hav⟩ := (splitUnit hc a).mp ha
    obtain ⟨hrp,hrv⟩ := Nat.coprime_mul_iff_left.mp hr
    obtain ⟨hsp,hsv⟩ := Nat.coprime_mul_iff_left.mp hs
    have hw := ih v hlt hv hrv hsv (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      (τ.second hc) _ (chineseRemainder hc z).2 hav
    rw [pulse_split hc,map_mul,map_natCast,Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,
        Tone.in_field]
    apply Core.cons (hg _ (Finset.mem_insert_self ..)) hc (hp.coprime_iff_not_dvd.mp hrp)
      (hp.coprime_iff_not_dvd.mp hsp) (τ.first hc).prime _ hw
    intro hz
    exact (CharP.cast_eq_zero_iff (ZMod p) p h).mp
      ((mul_eq_zero.mp hz).resolve_right hap.ne_zero)
end
end CubicPhase
end


-- Module Linear5
section
namespace CubicPhase
open BoxFourier ZMod
open scoped Classical
noncomputable section
variable {n : ℕ}
def Tone.gate (τ : Tone n) (a v : ZMod n) :=
  if IsUnit v then τ.ψ (a*v⁻¹) else 0

theorem Tone.gate_bound (τ : Tone n) (a v : ZMod n) : ‖τ.gate a v‖ ≤ 1 := by
  unfold gate
  split <;> simp [τ.norm]

theorem gate_split {m : ℕ} (hc : m.Coprime n) (τ : Tone (m*n)) (a v : ZMod (m*n)) :
    τ.gate a v = (τ.first hc).gate (chineseRemainder hc a).1 (chineseRemainder hc v).1 *
      (τ.second hc).gate (chineseRemainder hc a).2 (chineseRemainder hc v).2 := by
  unfold Tone.gate
  by_cases h : IsUnit v
  · obtain ⟨h1,h2⟩ := (splitUnit hc v).mp h
    rw [if_pos h,if_pos h1,if_pos h2,τ.split hc,map_mul,splitInv hc h]
    rfl
  · rw [if_neg h]
    by_cases h1 : IsUnit (chineseRemainder hc v).1
    · rw [if_neg (show ¬IsUnit (chineseRemainder hc v).2 from
        fun h2 => h ((splitUnit hc v).mpr ⟨h1,h2⟩)),mul_zero]
    · rw [if_neg h1,zero_mul]

theorem affine_gate (τ : Tone n) (a b v : ZMod n) (hv : IsUnit v) (t : ℤ) :
    τ.gate a (b+v*t) = τ.pulse (a*v⁻¹) (-(v⁻¹*b)) t := by
  let x := (t:ZMod n) - -(v⁻¹*b)
  have he : b+v*t = v*x := by
    dsimp only [x]
    rw [sub_neg_eq_add,mul_add,← mul_assoc,ZMod.mul_inv_of_unit _ hv,one_mul,add_comm]
  rw [Tone.gate,he,Tone.pulse]
  by_cases hx : IsUnit x
  · have hin : (v*x)⁻¹ = v⁻¹*x⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [mul_mul_mul_comm,ZMod.mul_inv_of_unit _ hv,ZMod.mul_inv_of_unit _ hx,one_mul]
    rw [if_pos (hv.mul hx),if_pos hx,hin,mul_assoc]
  · rw [if_neg (fun hh => hx (IsUnit.mul_iff.mp hh).2),if_neg hx]

theorem affine_core {h q r s : ℕ} (hq : Squarefree q)
    (hr : q.Coprime r) (hs : q.Coprime s) (hg : ∀ p ∈ q.primeFactors, 5 < p)
    (τ : Tone q) (a b v : ZMod q) (ha : IsUnit a) (hv : IsUnit v) :
    Core h r s q q.primeFactors.card (fun t : ℤ => τ.gate ((h:ZMod q)*a) (b+v*t)) := by
  have hi : IsUnit v⁻¹ := isUnit_of_mul_isUnit_right (x := v) (by
    rw [ZMod.mul_inv_of_unit _ hv];exact isUnit_one)
  have he : (fun t : ℤ => τ.gate ((h:ZMod q)*a) (b+v*t)) =
      τ.pulse (h*(a*v⁻¹)) (-(v⁻¹*b)) := by
    funext t
    rw [affine_gate _ _ _ _ hv,mul_assoc]
  rw [he]
  exact core_crt hq hr hs hg τ _ _ (ha.mul hi)

theorem affine_periodic (τ : Tone n) (a b v : ZMod n) :
    Function.Periodic (fun t : ℤ => τ.gate a (b+v*t)) (n:ℤ) := by
  intro t
  simp
end
end CubicPhase
end


-- Module Pair5
section
/- Extract two short factors from an affine inverse phase. -/
namespace CubicPhase
open BoxFourier ZMod
open scoped Classical
noncomputable section
variable {m n : ℕ}
def Tone.track (τ : Tone n) (h : ℕ) (a b v : ZMod n) (t : ℤ) :=
  τ.gate (h*a) (b+v*t)

theorem first_peel (hc : m.Coprime n) (τ : Tone (m*n)) (h : ℕ) (a b v : ZMod (m*n))
    (ha : IsUnit a) (hv : IsUnit v) :
    ∃ (f : ℤ → ℂ) (τ' : Tone n) (a' b' v' : ZMod n),
      IsUnit a' ∧ IsUnit v' ∧ Function.Periodic f (m:ℤ) ∧
      (∀ t, ‖f t‖ ≤ 1) ∧ ∀ t, τ.track h a b v t = f t * τ'.track h a' b' v' t := by
  let E := chineseRemainder hc
  refine ⟨(τ.first hc).track h (E a).1 (E b).1 (E v).1,τ.second hc,(E a).2,(E b).2,
    (E v).2,((splitUnit hc _).mp ha).2,((splitUnit hc _).mp hv).2,
    affine_periodic _ _ _ _,fun _ => Tone.gate_bound _ _ _,?_⟩
  intro t
  unfold Tone.track
  rw [gate_split hc]
  simp only [E,map_add,map_mul,map_intCast,map_natCast,Prod.fst_mul,Prod.snd_mul,Prod.fst_add,
    Prod.snd_add,Prod.fst_intCast,Prod.snd_intCast,Prod.fst_natCast,Prod.snd_natCast]

theorem row_of_gate {r s q h K : ℕ} {L R : ℤ} {B : ℝ} {α : ℂ}
    (hr : r.Coprime (s*q)) (hs : s.Coprime q) (hq : Squarefree q)
    (hg : ∀ p ∈ q.primeFactors, 5 < p)
    (τ : Tone (r*(s*q))) (a b v : ZMod (r*(s*q))) (ha : IsUnit a) (hv : IsUnit v)
    (ha0 : ‖α‖ ≤ 1) (h1 : (K:ℝ)^8 ≤ B) (h2 : B ≤ q)
    (h3 : ((Finset.Icc L R).card:ℝ) ≤ B) (h4 : (K:ℝ)^8*r ≤ B)
    (h5 : (K:ℝ)^8*s ≤ B) (h6 : (225:ℝ)^q.primeFactors.card*q*h*K^40 ≤ B^2) :
    ∃ row : Row, row.Valid h K ∧ row.width = B ∧ row.dom = Finset.Icc L R ∧
      ∀ t, row.value t = (α * τ.track h a b v t).re := by
  obtain ⟨u,τ',a',b',v',ha',hv',hu,hu',he⟩ := first_peel hr τ h a b v ha hv
  obtain ⟨w,τ'',a'',b'',v'',ha'',hv'',hw,hw',he'⟩ := first_peel hs τ' h a' b' v' ha' hv'
  have hl : q.Coprime r := (hr.of_dvd_right (dvd_mul_left q s)).symm
  have hh : Core h r s q q.primeFactors.card (τ''.track h a'' b'' v'') :=
    affine_core hq hl hs.symm hg τ'' a'' b'' v'' ha'' hv''
  refine ⟨⟨L,R,r,s,q,q.primeFactors.card,B,α,u,w,τ''.track h a'' b'' v''⟩,
    ⟨hh,h1,h2,h3,h4,h5,h6,ha0,hu',hw',hu,hw⟩,rfl,rfl,?_⟩
  intro t
  rw [he,he']
  dsimp only [Row.value]
  congr 1
  ring
end
end CubicPhase
end


-- Module Sample5
section
/- The exact value of one summand on a retained line, including
   the original zero convention at all non-units. -/
namespace CubicPhase
open BoxImage CosRoute NormTest BoxFourier ZMod
open scoped Classical
noncomputable section
variable {P H i d e D : ℕ} {x : Pt}

def Split.low (a : Split i x) (h : ℕ) : ℂ :=
  letI : NeZero (a.S*a.Q) := ⟨a.pos⟩
  ((standard _).first a.hc).ψ ((h:ZMod a.S) *
    (-(A i x:ZMod a.S) * (quotient (F x):ZMod a.S)⁻¹))

def Split.high (a : Split i x) (h : ℕ) : ℂ :=
  letI : NeZero (a.S*a.Q) := ⟨a.pos⟩
  ((standard _).second a.hc).gate ((h:ZMod a.Q) *
    (-(mult (F x):ZMod a.Q) * (V i x:ZMod a.Q)^2)) (L i x)

def Split.baseOK (a : Split i x) : Prop :=
  1 ≤ mult (F x) ∧ mult (F x) ≤ 26 ∧ IsUnit (quotient (F x):ZMod a.S)

def Split.coeff (a : Split i x) (h d e : ℕ) : ℂ :=
  if a.baseOK then ((atom d x * atom e x : ℝ):ℂ) * a.low h else 0

theorem coeffNorm (a : Split i x) (hd : d ∈ indices D) (he : e ∈ indices D) (h : ℕ) :
    ‖a.coeff h d e‖ ≤ 1 := by
  unfold Split.coeff
  split
  · unfold Split.low
    rw [norm_mul,Tone.norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (atomBound hd x) (abs_nonneg _) (atomBound he x)
  · simp

theorem point {σ : Choice i} (a : Split i x) (ha : σ x = some a)
    (hx : x ∈ B H) (ht : tag P H i x) (h d e : ℕ) :
    sample (U P H σ) (phase σ) h d e x = (a.coeff h d e * a.high h).re := by
  let : NeZero (a.S*a.Q) := ⟨a.pos⟩
  have he : x ∈ U P H σ ↔ a.baseOK ∧ IsUnit (L i x:ZMod a.Q) := by
    rw [U,Finset.mem_filter]
    simp only [hx,ht,true_and,usePoint,ha,filled,Split.baseOK]
    tauto
  unfold sample
  by_cases hb : a.baseOK
  · rw [Split.coeff,if_pos hb]
    by_cases hl : IsUnit (L i x:ZMod a.Q)
    · rw [if_pos (he.mpr ⟨hb,hl⟩)]
      have hφ : phase σ x = angle (code i a.hc x) := by simp only [phase,ha]
      rw [hφ,waveAngle]
      have hZ : ZMod.stdAddChar ((h:ZMod (a.S*a.Q))*code i a.hc x) = a.low h * a.high h := by
        change (standard _).ψ _ = _
        rw [Tone.split _ a.hc,map_mul,code,RingEquiv.apply_symm_apply,map_natCast]
        unfold Split.low Split.high
        dsimp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,Tone.gate]
        rw [if_pos hl]
        change _ * ((standard _).second a.hc).ψ ((h:ZMod a.Q) * (_ * (L i x:ZMod a.Q)⁻¹)) = _
        rw [← mul_assoc (h:ZMod a.Q)]
        rfl
      rw [hZ,mul_assoc _ (a.low h) (a.high h),Complex.re_ofReal_mul]
    · rw [if_neg (fun h => hl (he.mp h).2)]
      unfold Split.high
      dsimp only [Tone.gate]
      rw [if_neg hl,mul_zero,Complex.zero_re]
  · rw [if_neg (fun h => hb (he.mp h).1),Split.coeff,if_neg hb,zero_mul,Complex.zero_re]
end
end CubicPhase
end


-- Module Freeze5
section
/- Absorb the component of Q sharing a factor with the progression step.
   No unit hypothesis is made on the frozen denominator. -/
namespace CubicPhase
open BoxFourier ZMod
open scoped Classical
noncomputable section
variable {c n : ℕ}

theorem freeze (hc : c.Coprime n) (τ : Tone (c*n)) (h : ℕ)
    (a b v : ZMod (c*n)) (ha : IsUnit a)
    (hv : (chineseRemainder hc v).1 = 0) (hu : IsUnit (chineseRemainder hc v).2)
    (α : ℂ) (hα : ‖α‖ ≤ 1) :
    ∃ (β : ℂ) (τ' : Tone n) (a' b' v' : ZMod n), ‖β‖ ≤ 1 ∧ IsUnit a' ∧ IsUnit v' ∧
      ∀ y : ℤ, α * τ.track h a b v y = β * τ'.track h a' b' v' y := by
  let E := chineseRemainder hc
  let γ := (τ.first hc).gate ((h:ZMod c)*(E a).1) (E b).1
  refine ⟨α*γ,τ.second hc,(E a).2,(E b).2,(E v).2,?_,((splitUnit hc a).mp ha).2,hu,?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ hα (norm_nonneg _) (Tone.gate_bound _ _ _)
  intro y
  unfold Tone.track
  rw [gate_split hc]
  simp only [E,γ,map_add,map_mul,map_intCast,map_natCast,Prod.fst_mul,Prod.snd_mul,Prod.fst_add,
    Prod.snd_add,Prod.fst_intCast,Prod.snd_intCast,Prod.fst_natCast,Prod.snd_natCast,hv,
    zero_mul,add_zero,mul_assoc]

theorem freeze_step (hc : c.Coprime n) (Λ V : ℤ) (hl : (c:ℤ) ∣ Λ)
    (hL : Λ.natAbs.Coprime n) (hV : IsUnit (V:ZMod (c*n))) :
    (chineseRemainder hc ((Λ:ZMod (c*n))*V)).1 = 0 ∧
    IsUnit (chineseRemainder hc ((Λ:ZMod (c*n))*V)).2 := by
  have ht : (Λ:ZMod c) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Λ c).mpr hl
  have hm := ((splitUnit hc _).mp hV).2
  rw [map_intCast] at hm
  rw [map_mul,map_intCast,map_intCast]
  exact ⟨show (Λ:ZMod c)*V = 0 by rw [ht,zero_mul],(unit_cast hL).mul hm⟩

theorem affine_L (i : ℕ) (w v u Λ y : ℤ) :
    L i (w+(i:ℤ)*(u+Λ*y),u+Λ*y,v) =
      L i (w+(i:ℤ)*u,u,v) + (Λ * V i (w+(i:ℤ)*u,u,v))*y := by
  simp only [L,V]
  ring
end
end CubicPhase
end


-- Module Constant5
section
/- Exact constancy modulo the full step 26! S d e. -/
namespace CubicPhase
open BoxImage CosRoute NormTest ZMod
open scoped Classical
noncomputable section
variable {a b : ℤ} {S Q d e i Λ : ℕ} {x y : Pt}

theorem mult_dvd (a : ℤ) : (mult a:ℤ) ∣ a :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)

theorem mult_congr (h : a ≡ b [ZMOD (Nat.factorial 26:ℤ)]) : mult a = mult b := by
  have step : ∀ x y : ℤ, x ≡ y [ZMOD (Nat.factorial 26:ℤ)] → mult x ∣ mult y := by
    intro x y he
    have hd : mult x ∣ Nat.factorial 26 := Nat.gcd_dvd_right _ _
    have h' := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) he
    exact Nat.dvd_gcd (Int.natCast_dvd.mp (h'.dvd_iff.mp (mult_dvd x))) hd
  exact Nat.dvd_antisymm (step a b h) (step b a h.symm)

theorem quotient_congr (h : a ≡ b [ZMOD (Nat.factorial 26:ℤ)*(S:ℤ)]) :
    (quotient a:ZMod S) = (quotient b:ZMod S) := by
  have hm := mult_congr (h.of_mul_right S)
  have hd : (mult a:ℤ) ∣ (Nat.factorial 26:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hpos : 0 < mult a := Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos _)
  have hn : (mult a:ℤ) ≠ 0 := by positivity
  apply (intCast_eq_intCast_iff ..).mpr
  apply Int.ModEq.mul_left_cancel' hn
  have ha : (mult a:ℤ)*quotient a = a := (mul_comm ..).trans (Int.ediv_mul_cancel (mult_dvd a))
  have hb : (mult a:ℤ)*quotient b = b := by
    rw [hm,mul_comm]; exact Int.ediv_mul_cancel (mult_dvd b)
  rw [ha,hb]
  exact Int.ModEq.of_dvd (mul_dvd_mul_right hd _) h

theorem atom_congr (h : F x ≡ F y [ZMOD (d:ℤ)]) : atom d x = atom d y := by
  apply Finset.prod_congr rfl
  intro p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have h' := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) h).dvd_iff
  change (if (p:ℤ) ∣ F x then (-1:ℝ) else _) = (if (p:ℤ) ∣ F y then (-1:ℝ) else _)
  simp only [h']

def atU (i : ℕ) (w v u : ℤ) : Pt := (w+(i:ℤ)*u,u,v)

theorem along (i Λ : ℕ) (w v u y : ℤ) :
    F (atU i w v (u+Λ*y)) ≡ F (atU i w v u) [ZMOD (Λ:ℤ)] ∧
    A i (atU i w v (u+Λ*y)) ≡ A i (atU i w v u) [ZMOD (Λ:ℤ)] := by
  constructor
  · rw [← ZMod.intCast_eq_intCast_iff]
    unfold F DirectionalCubic.F atU
    dsimp only
    push_cast
    simp
  · rw [← ZMod.intCast_eq_intCast_iff]
    unfold A DirectionalCubic.A atU
    dsimp only
    push_cast
    simp

theorem constants (hΛ : Nat.factorial 26*S*d*e ∣ Λ) (hf : F x ≡ F y [ZMOD (Λ:ℤ)])
    (ha : A i x ≡ A i y [ZMOD (Λ:ℤ)]) :
    mult (F x) = mult (F y) ∧ (quotient (F x) : ZMod S) = (quotient (F y):ZMod S) ∧
    (A i x:ZMod S) = (A i y:ZMod S) ∧ atom d x = atom d y ∧ atom e x = atom e y := by
  have h0 : Nat.factorial 26*S*d ∣ Λ := dvd_trans (dvd_mul_right _ _) hΛ
  have h1 : Nat.factorial 26*S ∣ Λ := dvd_trans (dvd_mul_right _ _) h0
  have h2 : S ∣ Λ := dvd_trans (dvd_mul_left _ _) h1
  have h3 : d ∣ Λ := dvd_trans (dvd_mul_left _ _) h0
  have h4 : e ∣ Λ := dvd_trans (dvd_mul_left _ _) hΛ
  have h := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h1) hf
  rw [Nat.cast_mul] at h
  exact ⟨mult_congr (h.of_mul_right S),quotient_congr h,
    (ZMod.intCast_eq_intCast_iff ..).mpr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h2) ha),
    atom_congr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h3) hf),
    atom_congr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h4) hf)⟩

end
end CubicPhase
end


-- Module Budget5
section
/- Arithmetic of the widths. All constants, including 26!, are absorbed
   in one fixed A. The factor S in the denominator of q is essential. -/
namespace CubicPhase

set_option maxHeartbeats 2800000 in
theorem absorb {K D A : ℝ} (hd : 1 ≤ D) (hu : D^32 ≤ K) (ha : 1 ≤ A)
    (hk : A^8 ≤ K) : A^4 * D^4 ≤ K := by
  have h : D^8 ≤ K := (pow_le_pow_right₀ hd (by decide : 8 ≤ 32)).trans hu
  have hD : 0 < D := by linarith
  have h0 : 0 ≤ K := le_trans (by positivity) h
  apply le_of_sq_le_sq _ h0
  have : 0 ≤ A := by linarith
  calc
    _ = A^8 * D^8 := by ring
    _ ≤ K*K := mul_le_mul hk h (by positivity) h0
    _ = K^2 := by ring

set_option maxHeartbeats 2800000 in
theorem widths {K A D H S c r s q Λ h N : ℝ}
    (hk : 1 ≤ K) (ha : 1 ≤ A) (hd : 1 ≤ D) (hab : A^4 * D^4 ≤ K)
    (hak : 4*A ≤ K) (hs : 1 ≤ S) (hc : 1 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ s)
    (hq : 0 ≤ q) (hl : 1 ≤ Λ) (hh : 0 ≤ h)
    (hH : K^160 ≤ H) (hH' : H ≤ A*K^160)
    (hS : S ≤ A*K^24) (hc' : c ≤ D^2) (hl' : Λ ≤ A*S*D^2)
    (hlow : K^450 ≤ S*c*(r*s)*q) (hupp : S*c*(r*s)*q ≤ A*K^483)
    (hrs : K^232 ≤ r*s) (hrs' : r*s ≤ K^236) (hr' : r ≤ s) (ht' : s ≤ K^119)
    (hh' : h ≤ K) (hn' : N ≤ K) :
    let B := 4*H/(K*Λ)
    K^8 ≤ B ∧ B ≤ q ∧ K^8*r ≤ B ∧ K^8*s ≤ B ∧ N*q*h*K^40 ≤ B^2 := by
  have hK : 0 < K := by linarith
  have hA : 0 < A := by linarith
  have hD : 0 < D := by linarith
  have hT : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hL : 0 < Λ := by linarith
  have hSp : 0 < S := by linarith
  have hcp : 0 < c := by linarith
  have hAD : A^2 * D^2 ≤ K :=
    (mul_le_mul (pow_le_pow_right₀ ha (by decide : 2 ≤ 4))
      (pow_le_pow_right₀ hd (by decide : 2 ≤ 4)) (by positivity) (by positivity)).trans hab
  have hΛ : Λ ≤ K^25 := calc
    Λ ≤ A*S*D^2 := hl'
    _ ≤ A*(A*K^24)*D^2 := by gcongr
    _ = (A^2*D^2)*K^24 := by ring
    _ ≤ K*K^24 := by gcongr
    _ = K^25 := by ring
  have hv : S*c ≤ K^25 := calc
    _ ≤ (A*K^24)*D^2 := by gcongr
    _ ≤ (A^2*K^24)*D^2 := by gcongr; exact le_self_pow₀ ha (by decide)
    _ = A^2*D^2*K^24 := by ring
    _ ≤ K*K^24 := by gcongr
    _ = K^25 := by ring
  have hq1 : K^189 ≤ q := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < K^261 by positivity)
    calc
      _ = K^450 := by ring
      _ ≤ _ := hlow
      _ ≤ K^25*K^236*q := by gcongr
      _ = K^261*q := by ring
  have hq2 : S*q ≤ A*K^251 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < K^232 by positivity)
    calc
      _ ≤ (r*s)*(S*q) := by gcongr
      _ = S*1*(r*s)*q := by ring
      _ ≤ S*c*(r*s)*q := by gcongr
      _ ≤ A*K^483 := hupp
      _ = K^232*(A*K^251) := by ring
  let B := 4*H/(K*Λ)
  have hb : K^127 ≤ B := by
    apply (le_div_iff₀ (by positivity : 0 < K*Λ)).mpr
    calc
      _ ≤ K^127*(K*K^25) := by gcongr
      _ = K^153 := by ring
      _ ≤ K^160 := pow_le_pow_right₀ hk (by decide)
      _ ≤ 4*H := by linarith only [hH,hT]
  have hbu : B ≤ q := by
    apply (div_le_iff₀ (by positivity : 0 < K*Λ)).mpr
    calc
      _ ≤ 4*(A*K^160) := by gcongr
      _ = (4*A)*K^160 := by ring
      _ ≤ K*K^160 := by gcongr
      _ = K^161 := by ring
      _ ≤ K^189 := pow_le_pow_right₀ hk (by decide)
      _ ≤ q := hq1
      _ ≤ q*(K*Λ) := le_mul_of_one_le_right hq (one_le_mul_of_one_le_of_one_le hk hl)
  have hsB : K^8*s ≤ B := calc
    _ ≤ K^8*K^119 := by gcongr
    _ = K^127 := by ring
    _ ≤ B := hb
  refine ⟨(pow_le_pow_right₀ hk (by decide : 8 ≤ 127)).trans hb,hbu,
    (mul_le_mul_of_nonneg_left hr' (by positivity : (0:ℝ) ≤ K^8)).trans hsB,hsB,?_⟩
  rw [div_pow]
  apply (le_div_iff₀ (by positivity : 0 < (K*Λ)^2)).mpr
  calc
    _ ≤ K*q*K*K^40*(K*(A*S*D^2))^2 := by gcongr
    _ = K^44*A^2*D^4*(S*q)*S := by ring
    _ ≤ K^44*A^2*D^4*(A*K^251)*(A*K^24) := by gcongr
    _ = (A^4*D^4)*K^319 := by ring
    _ ≤ K*K^319 := by gcongr
    _ = (K^160)^2 := by ring
    _ ≤ (4*H)^2 := by gcongr;linarith only [hT,hH]
end CubicPhase
end


-- Module Piece5
section
/- A full progression before either differencing step. The small CRT
   component need not be invertible in the denominator. -/
namespace CubicPhase
open BoxFourier Finset ZMod
open scoped Classical
noncomputable section


set_option maxHeartbeats 2800000 in
theorem progression {K H c r s q h Λ : ℕ} {A D S : ℝ}
    (hc : c.Coprime (r*(s*q))) (hr : r.Coprime (s*q)) (hs : s.Coprime q)
    (hq : Squarefree q) (hp : ∀ p ∈ q.primeFactors, 5 < p)
    (hcΛ : c ∣ Λ) (huΛ : Λ.Coprime (r*(s*q)))
    (τ : Tone (c*(r*(s*q)))) (m V b : ℤ)
    (hm : IsUnit (m:ZMod (c*(r*(s*q))))) (hv : IsUnit (V:ZMod (c*(r*(s*q)))))
    {α : ℂ} (hα : ‖α‖ ≤ 1)
    (hk : (1:ℝ) ≤ K) (ha : 1 ≤ A) (hd : 1 ≤ D)
    (hD : D^32 ≤ K) (hA : A^8 ≤ K) (hak : 4*A ≤ K)
    (hs0 : 1 ≤ S) (hc0 : (1:ℝ) ≤ c) (hl : (1:ℝ) ≤ Λ)
    (hH : (K:ℝ)^160 ≤ H) (hH' : (H:ℝ) ≤ A*K^160)
    (hS : S ≤ A*K^24) (hc' : (c:ℝ) ≤ D^2) (hl' : (Λ:ℝ) ≤ A*S*D^2)
    (hlow : (K:ℝ)^450 ≤ S*c*(r*(s:ℝ))*q)
    (hupp : S*c*(r*(s:ℝ))*q ≤ A*K^483)
    (hrs : (K:ℝ)^232 ≤ r*(s:ℝ)) (hrs' : r*(s:ℝ) ≤ (K:ℝ)^236)
    (hr' : (r:ℝ) ≤ s) (ht' : (s:ℝ) ≤ (K:ℝ)^119)
    (hh' : (h:ℝ) ≤ K) (hn' : (225:ℝ)^q.primeFactors.card ≤ K)
    {l u : ℤ} (hi : ((Icc l u).card:ℝ) ≤ 4*H/((K:ℝ)*Λ)) :
    ∃ row : Row, row.Valid h K ∧ row.width = 4*H/((K:ℝ)*Λ) ∧ row.dom = Icc l u ∧
      ∀ y : ℤ, row.value y = (α * τ.gate ((h:ZMod (c*(r*(s*q))))*(-m*V^2))
        ((b+(Λ:ℤ)*V*y : ℤ) : ZMod (c*(r*(s*q))))).re := by
  obtain ⟨h1,h2,h4,h5,h6⟩ := widths hk ha hd (absorb hd hD ha hA) hak hs0 hc0
    (Nat.cast_nonneg r) (Nat.cast_nonneg s) (Nat.cast_nonneg q) hl (Nat.cast_nonneg h)
    hH hH' hS hc' hl' hlow hupp hrs hrs' hr' ht' hh' hn'
  obtain ⟨hv0,hv1⟩ := freeze_step hc (Λ:ℤ) V (Int.natCast_dvd_natCast.mpr hcΛ)
    (by simpa using huΛ) hv
  obtain ⟨β,τ',a',b',v',hβ,ha',hv',he⟩ :=
    freeze hc τ h _ (b:ZMod (c*(r*(s*q)))) _ (hm.neg.mul (hv.pow 2)) hv0 hv1 α hα
  obtain ⟨row,ht,hw,hd',he'⟩ :=
    row_of_gate hr hs hq hp τ' a' b' v' ha' hv' hβ h1 h2 hi h4 h5 h6
  refine ⟨row,ht,hw,hd',fun y => ?_⟩
  rw [he',← he y]
  unfold Tone.track
  push_cast
  rfl

end
end CubicPhase
end


-- Module Values5
section
/- Exact pointwise representation on a whole progression. This covers
   degenerate classes too, where the constant coefficient vanishes. -/
namespace CubicPhase
open BoxImage CosRoute NormTest ZMod Finset
open scoped Classical
noncomputable section
variable {P H K i Λ S Q : ℕ}

set_option maxHeartbeats 2800000 in
def lowCoeff [NeZero (S*Q)] (hc : S.Coprime Q) (i : ℕ) (x : Pt) (h d e : ℕ) : ℂ :=
  if 1 ≤ mult (F x) ∧ mult (F x) ≤ 26 ∧ IsUnit (quotient (F x):ZMod S)
  then ((atom d x * atom e x : ℝ):ℂ) *
    ((standard _).first hc).ψ ((h:ZMod S)* (-(A i x:ZMod S)*(quotient (F x):ZMod S)⁻¹))
  else 0

set_option maxHeartbeats 2800000 in
theorem lowNorm [NeZero (S*Q)] (hc : S.Coprime Q) (i : ℕ) (x : Pt)
    {d e D : ℕ} (hd : d ∈ indices D) (he : e ∈ indices D) (h : ℕ) :
    ‖lowCoeff hc i x h d e‖ ≤ 1 := by
  unfold lowCoeff
  split
  · rw [norm_mul,Tone.norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (atomBound hd x) (abs_nonneg _) (atomBound he x)
  · simp

set_option maxHeartbeats 2800000 in
theorem fixed [NeZero (S*Q)] (hc : S.Coprime Q) {x : Pt} {σ : Choice i}
    (hx : x ∈ B H) (ht : tag P H i x)
    (ha : ∃ a : Split i x, σ x = some a ∧ a.S = S ∧ a.Q = Q) (h d e : ℕ) :
    sample (U P H σ) (phase σ) h d e x =
      (lowCoeff hc i x h d e * ((standard _).second hc).gate
        ((h:ZMod Q)* (-(mult (F x):ZMod Q)*(V i x:ZMod Q)^2)) (L i x)).re := by
  obtain ⟨⟨s,q,hp,hc',hm,hs,hv⟩,he,hs',hq'⟩ := ha
  change s = S at hs'
  change q = Q at hq'
  subst s q
  rw [point _ he hx ht]
  by_cases h0 : 1 ≤ mult (F x) ∧ mult (F x) ≤ 26 ∧ IsUnit (quotient (F x):ZMod S)
  · simp only [Split.coeff,Split.baseOK,Split.low,Split.high,lowCoeff,h0]
  · simp only [Split.coeff,Split.baseOK,Split.low,Split.high,lowCoeff,h0,if_false]

set_option maxHeartbeats 2800000 in
theorem values [NeZero (S*Q)] (hc : S.Coprime Q) {σ : Choice i}
    (w v u : ℤ) (h d e : ℕ) (hΛ : Nat.factorial 26*S*d*e ∣ Λ) (y : ℤ)
    (hx : atU i w v (u+Λ*y) ∈ B H) (ht : tag P H i (atU i w v (u+Λ*y)))
    (ha : ∃ a : Split i (atU i w v (u+Λ*y)),
      σ _ = some a ∧ a.S = S ∧ a.Q = Q) :
    let x := atU i w v u
    sample (U P H σ) (phase σ) h d e (atU i w v (u+Λ*y)) =
      (lowCoeff hc i x h d e * ((standard _).second hc).gate
        ((h:ZMod Q)* (-(mult (F x):ZMod Q)*(V i x:ZMod Q)^2))
        ((L i x + (Λ:ℤ)*V i x*y:ℤ):ZMod Q)).re := by
  have h0 := along i Λ w v u y
  obtain ⟨hm,hg,ha',hd,he⟩ := constants hΛ h0.1 h0.2
  have hv : V i (atU i w v (u+Λ*y)) = V i (atU i w v u) := by
    simp [V,atU]
  have hl : L i (atU i w v (u+Λ*y)) =
      L i (atU i w v u)+(Λ:ℤ)*V i (atU i w v u)*y := affine_L i w v u Λ y
  rw [fixed hc hx ht ha]
  unfold lowCoeff
  simp only [hm,hg,ha',hd,he,hv,hl]

end
end CubicPhase
end


-- Module Omega5
section
/- An elementary bound for the divisor losses, with an explicit
   (deliberately very large) threshold that is used only existentially. -/
namespace CubicPhase
open Finset
noncomputable section
set_option maxHeartbeats 2800000 in
theorem radical {b n : ℕ} (hb : 1 ≤ b) (hn : 0 < n) :
    b^n.primeFactors.card ≤ b^b * n := by
  let X := n.primeFactors.filter (fun p => p < b)
  let Y := n.primeFactors.filter (fun p => ¬ p < b)
  have hx : X.card ≤ b := by
    have hs : X ⊆ range b := fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans (card_range b).le
  have hy : b^Y.card ≤ n := calc
    _ = ∏ _p ∈ Y, b := (prod_const b).symm
    _ ≤ ∏ p ∈ Y, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ h =>
      le_of_not_gt (mem_filter.mp h).2)
    _ ≤ n := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n))
  have hxy : X.card + Y.card = n.primeFactors.card := card_filter_add_card_filter_not ..
  rw [← hxy,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb hx) hy

set_option maxHeartbeats 2800000 in
def loss (a j : ℕ) : ℝ := ((a^j:ℕ):ℝ)^(a^j:ℕ)

set_option maxHeartbeats 2800000 in
theorem radical_power {a n : ℕ} (j : ℕ) (ha : 1 ≤ a) (hn : 0 < n) :
    ((a:ℝ)^n.primeFactors.card)^j ≤ loss a j * n := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  unfold loss
  exact_mod_cast radical (Nat.one_le_pow j a ha) hn

set_option maxHeartbeats 2800000 in
theorem pay {q : ℕ} {A K : ℝ} (hq : 0 < q) (hk : 1 ≤ K)
    (h : (q:ℝ) ≤ A*K^483) (hl : loss 225 484 * A ≤ K) :
    (225:ℝ)^q.primeFactors.card ≤ K := by
  have hK : 0 < K := by linarith
  have hL : 0 ≤ loss 225 484 := by unfold loss; positivity
  apply le_of_pow_le_pow_left₀ (by decide : 484 ≠ 0) hK.le
  calc
    _ ≤ loss 225 484 * q := by
      simpa only [Nat.cast_ofNat] using radical_power (a:=225) 484 (by decide) hq
    _ ≤ loss 225 484 * (A*K^483) := mul_le_mul_of_nonneg_left h hL
    _ = (loss 225 484*A)*K^483 := (mul_assoc ..).symm
    _ ≤ K*K^483 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = K^484 := by ring
end
end CubicPhase
end


-- Module Spacing5
section
/- Finite projective spacing for a primitive lattice slice. Each of the four
   choices of dominant coordinate and sign reduces to this one statement. -/
namespace CubicPhase
open Finset
noncomputable section

set_option maxHeartbeats 2800000 in
theorem reduced {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (hab : IsCoprime a b)
    (hcd : IsCoprime c d) (he : a*d = b*c) : a = c ∧ b = d := by
  have h1 : b ∣ d := hab.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right b c)
  have h2 : d ∣ b := hcd.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left d a)
  have he' := le_antisymm (Int.le_of_dvd hd h1) (Int.le_of_dvd hb h2)
  subst d
  exact ⟨mul_right_cancel₀ hb.ne' (he.trans (mul_comm _ _)),rfl⟩

set_option maxHeartbeats 2800000 in
def wedge (R : ℝ) (x : ℤ × ℤ) : Prop :=
  0 < x.2 ∧ |x.1| ≤ x.2 ∧ (x.2:ℝ) ≤ R ∧ IsCoprime x.1 x.2
set_option maxHeartbeats 2800000 in
def slope (x : ℤ × ℤ) : ℝ := (x.1:ℝ)/x.2

set_option maxHeartbeats 2800000 in
theorem slopeRange {x : ℤ × ℤ} {R : ℝ} (hx : wedge R x) : |slope x| ≤ 1 := by
  have hb : (0:ℝ) < x.2 := by exact_mod_cast hx.1
  rw [slope,abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
  exact_mod_cast hx.2.1

set_option maxHeartbeats 2800000 in
theorem gap {x y : ℤ × ℤ} {R : ℝ} {N : ℤ} (hn : 0 < N) (hx : wedge R x)
    (hy : wedge R y) (hc : N ∣ x.1*y.2 - x.2*y.1) (hne : x ≠ y) :
    (N:ℝ)/R^2 ≤ |slope x - slope y| := by
  have hb : (0:ℝ) < x.2 := by exact_mod_cast hx.1
  have hd : (0:ℝ) < y.2 := by exact_mod_cast hy.1
  have hr := hb.trans_le hx.2.2.1
  have hdet : x.1*y.2 - x.2*y.1 ≠ 0 := by
    intro he
    obtain ⟨h1,h2⟩ := reduced hx.1 hy.1 hx.2.2.2 hy.2.2.2 (sub_eq_zero.mp he)
    exact hne (Prod.ext h1 h2)
  have he : N ≤ |x.1*y.2-x.2*y.1| := Int.le_of_dvd (abs_pos.mpr hdet) (by
    rcases le_total 0 (x.1*y.2-x.2*y.1) with ht|ht
    · rwa [abs_of_nonneg ht]
    · rwa [abs_of_nonpos ht,dvd_neg])
  have he' : (N:ℝ) ≤ |(x.1:ℝ)*y.2-x.2*y.1| := by exact_mod_cast he
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [slope,slope,div_sub_div _ _ hb.ne' hd.ne',abs_div,abs_of_pos (mul_pos hb hd),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (N:ℝ)*(R*R) := mul_le_mul_of_nonneg_left
      (mul_le_mul hx.2.2.1 hy.2.2.1 hd.le hr.le) hn'.le
    _ ≤ _ := by rw [← sq]; exact mul_le_mul_of_nonneg_right he' (sq_nonneg R)

set_option maxHeartbeats 2800000 in
theorem primitiveSpacing (X : Finset (ℤ × ℤ)) {R : ℝ} {N : ℤ} (hR : 0 < R) (hn : 0 < N)
    (hX : ∀ x ∈ X, wedge R x)
    (hdet : ∀ x ∈ X, ∀ y ∈ X, N ∣ x.1*y.2-x.2*y.1) :
    X.card ≤ ⌊2*R^2/(N:ℝ)⌋₊ + 1 := by
  let b := (N:ℝ)/R^2
  have hb : 0 < b := by unfold b; positivity
  let t (x : ℤ × ℤ) := (slope x+1)/b
  have range' : ∀ x ∈ X, 0 ≤ t x ∧ t x ≤ 2*R^2/(N:ℝ) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (slopeRange (hX x hx))
    unfold t
    refine ⟨div_nonneg (by linarith) hb.le,?_⟩
    calc
      _ ≤ 2 / b := div_le_div_of_nonneg_right (by linarith) hb.le
      _ = _ := by unfold b; rw [div_div_eq_mul_div]
  rw [← Nat.card_Iic]
  apply card_le_card_of_injOn (fun x => ⌊t x⌋₊)
  · exact fun x hx => mem_Iic.mpr (Nat.floor_mono (range' x hx).2)
  intro x hx y hy h
  change ⌊t x⌋₊ = ⌊t y⌋₊ at h
  by_contra hne
  have hlo := Nat.floor_le (range' x hx).1
  have hup := Nat.lt_floor_add_one (t x)
  rw [h] at hlo hup
  have hab : |t x-t y| < 1 := abs_lt.mpr (by
    constructor <;> linarith [Nat.floor_le (range' y hy).1, Nat.lt_floor_add_one (t y)])
  unfold t at hab
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hb,div_lt_iff₀ hb,one_mul] at hab
  exact hab.not_ge (gap hn (hX x hx) (hX y hy) (hdet x hx y hy) hne)

set_option maxHeartbeats 2800000 in
theorem detMultiple {a b c d ρ N : ℤ} (h : N ∣ a-ρ*b) (h' : N ∣ c-ρ*d) :
    N ∣ a*d-b*c := by
  rw [show a*d-b*c=(a-ρ*b)*d-(c-ρ*d)*b by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)
end
end CubicPhase
end


-- Module Small5
section
/- Small cubic slices and the primitive coordinate transformation. -/
namespace CubicPhase
open DirectionalCubic Finset

set_option maxHeartbeats 2800000 in
theorem cubicSep {i v a b : ℤ} (hi : 0 ≤ i) (hab : a ≤ b) :
    (b-a)^3 ≤ 4*(W i b v - W i a v) := by
  have ht : 0 ≤ (b-a)*(3*(b+a)^2+24*i*v^2) :=
    mul_nonneg (sub_nonneg.mpr hab) (by positivity)
  unfold W
  linear_combination ht

set_option maxHeartbeats 2800000 in
theorem smallSlice (X : Finset ℤ) {i v R : ℤ} (hi : 0 ≤ i) (hr : 0 < R)
    (hx : ∀ x ∈ X, |W i x v| < R^3) : (X.card:ℤ) ≤ 2*R := by
  by_cases h : X.Nonempty
  · let a := X.min' h
    have ha : a ∈ X := min'_mem X h
    have hs : X ⊆ Icc a (a+2*R-1) := by
      intro b hb
      have hab : a ≤ b := min'_le X b hb
      have ht := cubicSep (v:=v) hi hab
      have h1 := abs_lt.mp (hx a ha)
      have h2 := abs_lt.mp (hx b hb)
      apply mem_Icc.mpr
      refine ⟨hab,?_⟩
      by_contra! he
      have h3 : (2*R)^3 ≤ (b-a)^3 := pow_le_pow_left₀ (by omega) (by omega) _
      linarith only [h1,h2,h3,ht]
    have hb := card_le_card hs
    rw [Int.card_Icc] at hb
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty];omega

set_option maxHeartbeats 2800000 in
theorem indexInj {i : ℤ} (hi : 0 ≤ i) :
    Function.Injective (fun x : ℤ × ℤ => (2*x.2-i*x.1,x.1+i^2*x.2)) := by
  rintro ⟨w,v⟩ ⟨a,b⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  have h0 : i^3+2 ≠ 0 := by positivity
  have hv : (i^3+2)*(v-b)=0 := by linear_combination h.1 + i*h.2
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left h0)
  subst b
  exact ⟨add_right_cancel h.2,rfl⟩

set_option maxHeartbeats 2800000 in
theorem repeatedBound {a b δ e : ℕ} (hδ : δ ≤ 1) (he : 2 ≤ e)
    (hu : e ≤ 3*a+2*b+δ) : e ≤ 4*(a+b) := by omega

set_option maxHeartbeats 2800000 in
theorem pointUnique {i Λ : ℤ} (hΛ : 0 < Λ) {v w u y v' w' u' y' : ℤ}
    (hu : 0 ≤ u) (hu' : u < Λ) (hv : 0 ≤ u') (hv' : u' < Λ)
    (he : (w+i*(u+Λ*y),u+Λ*y,v) = (w'+i*(u'+Λ*y'),u'+Λ*y',v')) :
    w=w' ∧ v=v' ∧ u=u' ∧ y=y' := by
  simp only [Prod.mk.injEq] at he
  have hy : y = y' := by
    rcases lt_trichotomy y y' with h|h|h
    · have := mul_le_mul_of_nonneg_left (show y+1 ≤ y' by omega) hΛ.le
      rw [mul_add,mul_one] at this
      omega
    · exact h
    · have := mul_le_mul_of_nonneg_left (show y'+1 ≤ y by omega) hΛ.le
      rw [mul_add,mul_one] at this
      omega
  subst y'
  have h := add_right_cancel he.2.1
  subst u'
  exact ⟨add_right_cancel he.1,he.2.2,rfl,rfl⟩
end CubicPhase
end


-- Module Charts5
section
/- Finite arithmetic input, independent of frequency. The row functions and
   spectra are constructed here and are not part of the input. -/
namespace CubicPhase
open BoxImage CosRoute NormTest BoxFourier ZMod Finset
open scoped Classical
noncomputable section
structure Strip where
  w : ℤ
  v : ℤ
  u : ℤ
  Λ : ℕ
  l : ℤ
  t : ℤ
  S : ℕ
  c : ℕ
  r : ℕ
  s : ℕ
  q : ℕ

namespace Strip
set_option maxHeartbeats 2800000 in
def Q (b : Strip) := b.c*(b.r*(b.s*b.q))
set_option maxHeartbeats 2800000 in
def dom (b : Strip) := Icc b.l b.t
set_option maxHeartbeats 2800000 in
def base (b : Strip) (i : ℕ) := atU i b.w b.v b.u
set_option maxHeartbeats 2800000 in
def coord (b : Strip) (i : ℕ) (y : ℤ) := atU i b.w b.v (b.u+b.Λ*y)
set_option maxHeartbeats 2800000 in
def width (b : Strip) (H K : ℕ) := 4*H/((K:ℝ)*b.Λ)

structure Fits (b : Strip) {i : ℕ} (σ : Choice i) (P H K D d e : ℕ) (A : ℝ) : Prop where
  pos : b.S*b.Q ≠ 0
  sep : b.S.Coprime b.Q
  hc : b.c.Coprime (b.r*(b.s*b.q))
  hr : b.r.Coprime (b.s*b.q)
  hs : b.s.Coprime b.q
  hq : Squarefree b.q
  hp : ∀ p ∈ b.q.primeFactors, 5 < p
  hcΛ : b.c ∣ b.Λ
  huΛ : b.Λ.Coprime (b.r*(b.s*b.q))
  step : Nat.factorial 26*b.S*d*e ∣ b.Λ
  hm : IsUnit (mult (F (b.base i)):ZMod b.Q)
  hv : IsUnit (V i (b.base i):ZMod b.Q)
  hs0 : (1:ℝ) ≤ b.S
  hc0 : (1:ℝ) ≤ b.c
  hl : (1:ℝ) ≤ b.Λ
  hS : (b.S:ℝ) ≤ A*K^24
  hc' : (b.c:ℝ) ≤ (D:ℝ)^2
  hl' : (b.Λ:ℝ) ≤ A*b.S*(D:ℝ)^2
  hlow : (K:ℝ)^450 ≤ (b.S:ℝ)*b.c*(b.r*(b.s:ℝ))*b.q
  hupp : (b.S:ℝ)*b.c*(b.r*(b.s:ℝ))*b.q ≤ A*K^483
  hrs : (K:ℝ)^232 ≤ b.r*(b.s:ℝ)
  hrs' : b.r*(b.s:ℝ) ≤ (K:ℝ)^236
  hr' : (b.r:ℝ) ≤ b.s
  ht' : (b.s:ℝ) ≤ (K:ℝ)^119
  hi : (b.dom.card:ℝ) ≤ b.width H K
  good : ∀ y ∈ b.dom, b.coord i y ∈ B H ∧ tag P H i (b.coord i y) ∧
    ∃ a : Split i (b.coord i y), σ _ = some a ∧ a.S = b.S ∧ a.Q = b.Q

structure Size (H K D : ℕ) (A : ℝ) : Prop where
  hk : (1:ℝ) ≤ K
  ha : 1 ≤ A
  hd : (1:ℝ) ≤ D
  hD : (D:ℝ)^32 ≤ K
  hA : A^8 ≤ K
  hak : 4*A ≤ K
  hH : (K:ℝ)^160 ≤ H
  hH' : (H:ℝ) ≤ A*K^160
  threshold : loss 225 484 * A ≤ K

set_option maxHeartbeats 2800000 in
theorem Fits.row {b : Strip} {i P H K D h d e : ℕ} {σ : Choice i} {A : ℝ}
    (f : b.Fits σ P H K D d e A) (z : Size H K D A) (hd : d ∈ indices D)
    (he : e ∈ indices D) (hh : h ≤ K) :
    ∃ a : Row, a.Valid h K ∧ a.width = b.width H K ∧ a.dom = b.dom ∧
      ∀ y ∈ b.dom, sample (U P H σ) (phase σ) h d e (b.coord i y) = a.value y := by
  let : NeZero (b.S*b.Q) := ⟨f.pos⟩
  let : NeZero (b.S*(b.c*(b.r*(b.s*b.q)))) := ⟨f.pos⟩
  have hm : IsUnit (((mult (F (b.base i)):ℤ)):ZMod b.Q) := by
    rw [Int.cast_natCast]; exact f.hm
  have hq0 : 0 < b.q := Nat.pos_of_ne_zero (fun he => f.pos (by simp [Q,he]))
  have hrs0 : (1:ℝ) ≤ b.r*(b.s:ℝ) := (one_le_pow₀ z.hk).trans f.hrs
  have hq1 : (b.q:ℝ) ≤ A*K^483 := by
    apply le_trans _ f.hupp
    exact le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le f.hs0 f.hc0) hrs0)
  have hn := pay hq0 z.hk hq1 z.threshold
  obtain ⟨a,ha,hw,hdm,hv⟩ := progression f.hc f.hr f.hs f.hq f.hp f.hcΛ f.huΛ
    ((standard _).second f.sep) _ _ (L i (b.base i)) hm f.hv
    (lowNorm f.sep i (b.base i) hd he h) z.hk z.ha z.hd z.hD z.hA z.hak f.hs0 f.hc0 f.hl
    z.hH z.hH' f.hS f.hc' f.hl' f.hlow f.hupp f.hrs f.hrs' f.hr' f.ht' (Nat.cast_le.mpr hh)
    hn f.hi
  refine ⟨a,ha,hw,hdm,?_⟩
  intro y hy
  obtain ⟨hx,ht,hx'⟩ := f.good y hy
  rw [hv]
  have heq := values f.sep b.w b.v b.u h d e f.step y hx ht hx'
  rw [Int.cast_natCast]
  exact heq
end Strip
end
end CubicPhase
end


-- Module Families5
section
/- The remaining statement uses integer lines and arithmetic estimates only.
   In particular it quantifies over neither frequencies nor exponential sums. -/
namespace CubicPhase
open BoxImage CosRoute NormTest BoxFourier Finset Filter
open scoped Classical
noncomputable section
variable {P H K D i d e h : ℕ} {σ : Choice i} {A C : ℝ}

set_option maxHeartbeats 2800000 in
def Partition (C A : ℝ) (P H K D d e : ℕ) (σ : Choice i) : Prop :=
  ∃ (E : Finset Pt) (m : ℕ) (b : Fin m → Strip),
    E ⊆ B H ∧ (E.card:ℝ)*K^2 ≤ C*P ∧
    (∀ j, (b j).Fits σ P H K D d e A) ∧ (∑ j, (b j).width H K) ≤ C*P ∧
    let T := univ.sigma (fun j => (b j).dom)
    let place : (Σ _j : Fin m, ℤ) → Pt := fun z => (b z.1).coord i z.2
    Set.InjOn place T ∧ T.image place ⊆ B H \ E ∧
    (∀ x ∈ B H \ E, tag P H i x → usePoint σ x → x ∈ T.image place)

set_option maxHeartbeats 2800000 in
theorem Partition.tiles (p : Partition C A P H K D d e σ)
    (z : Strip.Size H K D A) (hd : d ∈ indices D) (he : e ∈ indices D) (hh : h ≤ K) :
    Tiling C P H K h (sample (U P H σ) (phase σ) h d e) := by
  obtain ⟨E,m,b,he1,he2,hb,hwidth,hi,hs,hc⟩ := p
  have heq := fun j => (hb j).row z hd he hh
  let a := fun j => (heq j).choose
  have hspec : ∀ j, (a j).Valid h K ∧ (a j).width = (b j).width H K ∧
      (a j).dom = (b j).dom ∧ ∀ y ∈ (b j).dom,
      sample (U P H σ) (phase σ) h d e ((b j).coord i y) = (a j).value y :=
    fun j => (heq j).choose_spec
  have hdom : (fun j => (a j).dom) = fun j => (b j).dom :=
    funext fun j => (hspec j).2.2.1
  refine ⟨E,m,a,fun j => (b j).coord i,he1,he2,fun j => (hspec j).1,?_,?_⟩
  · exact (sum_congr rfl (fun j _ => (hspec j).2.1)).le.trans hwidth
  · dsimp only
    rw [hdom]
    refine ⟨hi,hs,?_,?_⟩
    · intro x hx hmiss
      apply if_neg
      intro hU
      rw [U,mem_filter] at hU
      exact hmiss (hc x hx hU.2.1 hU.2.2)
    · intro j
      change ∀ y ∈ (a j).dom, _
      rw [(hspec j).2.2.1]
      exact (hspec j).2.2.2

set_option maxHeartbeats 2800000 in
theorem sizeEventually (A : ℝ) (hA : 2^160 ≤ A) :
    ∃ N : ℕ, ∀ H K D : ℕ, N ≤ K → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
      Cut K D → Strip.Size H K D A := by
  obtain ⟨N,hN⟩ := exists_nat_ge (max (max (A^8) (4*A)) (loss 225 484*A))
  refine ⟨N,?_⟩
  intro H K D hL hk hl hu hd
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h : max (max (A^8) (4*A)) (loss 225 484*A) ≤ K := hN.trans (Nat.cast_le.mpr hL)
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  obtain ⟨h3,h4⟩ := max_le_iff.mp h1
  have h5 : 1 ≤ D := hd.low (by simpa using hk : 1^32 ≤ K)
  refine ⟨hK,le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hA,
    by exact_mod_cast h5,by exact_mod_cast hd.1,h3,h4,by exact_mod_cast hl,?_,h2⟩
  have h0 : (H:ℝ) ≤ (2*(K:ℝ))^160 := by
    exact_mod_cast (le_of_lt hu).trans (Nat.pow_le_pow_left (show K+1 ≤ 2*K by omega) 160)
  rw [mul_pow] at h0
  exact h0.trans (mul_le_mul_of_nonneg_right hA (by positivity))

set_option maxHeartbeats 2800000 in
def LineCount : Prop :=
  ∃ C : ℝ, 2500 ≤ C ∧ ∃ A : ℝ, 2^160 ≤ A ∧ ∃ T : ℕ, ∀ P H K D : ℕ, T ≤ K → 1 ≤ K →
    H^3 ≤ 2*P → 2*P < (H+1)^3 → K^160 ≤ H → H < (K+1)^160 → Cut K D →
    ∀ i ∈ ShortPencil.Dirs K, ∃ σ : Choice i,
      ∀ d ∈ indices D, ∀ e ∈ indices D, Partition C A P H K D d e σ

set_option maxHeartbeats 2800000 in
theorem LineCount.layout (a : LineCount) : Layout := by
  obtain ⟨C,hc,A,hA,T,ha⟩ := a
  obtain ⟨N,hN⟩ := sizeEventually A hA
  refine ⟨C,hc,max T N,?_⟩
  intro P H K D hT hk ht hp ha1 hb hd i hi
  have z := hN H K D ((le_max_right _ _).trans hT) hk ha1 hb hd
  obtain ⟨σ,hσ⟩ := ha P H K D ((le_max_left _ _).trans hT) hk ht hp ha1 hb hd i hi
  exact ⟨σ,fun h _ hh d hD e hE => (hσ d hD e hE).tiles z hD hE hh⟩

set_option maxHeartbeats 2800000 in
theorem LineCount.last (wb : BoxFourier.FourBound) (a : LineCount) : NormTest.Last := normLast wb a.layout
set_option maxHeartbeats 2800000 in
theorem LineCount.original (wb : BoxFourier.FourBound) (a : LineCount) : type_of% @OMA.S_mo_474015.main :=
  NormTest.originalFromLast (a.last wb)
set_option maxHeartbeats 2800000 in
theorem LineCount.density (wb : BoxFourier.FourBound) (a : LineCount) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in atTop,
      r * P < ((MO474015.Dyadic.shell ε P).ncard : ℝ) * Real.log P :=
  NormTest.densityFromLast (a.last wb) r hr
end
end CubicPhase
end


-- Module Loss6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

set_option maxHeartbeats 2800000 in
def wt6 (n : ℕ) : ℝ := ((n:ℝ) ^ (13/12:ℝ))⁻¹
set_option maxHeartbeats 2800000 in
def total6 : ℝ := ∑' n : ℕ, wt6 n
set_option maxHeartbeats 2800000 in
theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt6 n := by unfold wt6;positivity
set_option maxHeartbeats 2800000 in
theorem wt_nonneg (n : ℕ) : 0 ≤ wt6 n := by unfold wt6;positivity
set_option maxHeartbeats 2800000 in
theorem total_nonneg : 0 ≤ total6 := tsum_nonneg wt_nonneg
set_option maxHeartbeats 2800000 in
theorem wt_sum (s : Finset ℕ) : ∑ n ∈ s, wt6 n ≤ total6 := by
  have hh : Summable wt6 := Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact hh.sum_le_tsum s (fun k _ => wt_nonneg k)

set_option maxHeartbeats 2800000 in
theorem wt_pow (n : ℕ) : (wt6 n)^12 = ((n:ℝ)^13)⁻¹ := by
  rw [wt6,inv_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

set_option maxHeartbeats 2800000 in
theorem loss_bounds (C : ℝ) (hC : 0 < C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (K n a : ℝ), 1 ≤ K → 0 < n → K^6 ≤ n →
      n^2 ≤ 3*(C*K^162)^3 → a^12 ≤ loss 3 12*n →
      a^12*n^13 ≤ (T*K^319)^12 ∧
      (a*(C*K^162)^2)^12*n^13 ≤ (T*K^319*n^2)^12 := by
  have hl : 0 ≤ loss 3 12 := by unfold loss;positivity
  let T := max 1 (max (loss 3 12*(3*C^3)^7) (loss 3 12*C^24))
  have ht : 1 ≤ T := le_max_left .. 
  have he : max (loss 3 12*(3*C^3)^7) (loss 3 12*C^24) ≤ T^12 :=
    (le_max_right ..).trans (le_self_pow₀ ht (by decide))
  obtain ⟨h1,h2⟩ := max_le_iff.mp he
  refine ⟨T,ht,?_⟩
  intro K n a hk hn hlo hhi ha
  have hk0 : 0 < K := lt_of_lt_of_le (by norm_num) hk
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht
  constructor
  · calc
      _ ≤ loss 3 12*n*n^13 := by gcongr
      _ = loss 3 12*(n^2)^7 := by ring
      _ ≤ loss 3 12*(3*(C*K^162)^3)^7 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hhi _) hl
      _ = loss 3 12*(3*C^3)^7*K^3402 := by ring
      _ ≤ T^12*K^3828 := mul_le_mul h1 (pow_le_pow_right₀ hk (by decide)) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [mul_pow a]
    calc
      _ ≤ (loss 3 12*n*(C*K^162)^(2*12))*n^13 := by
        rw [pow_mul];gcongr
      _ = (loss 3 12*C^24)*K^3828*(K^6)^10*n^14 := by ring
      _ ≤ T^12*K^3828*n^10*n^14 := by gcongr
      _ = _ := by ring

end
end CubicPhase
end


-- Module Cubic6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

abbrev Pair6 := ℤ × ℤ
set_option maxHeartbeats 2800000 in
def form (x : Pair6) := x.1^3 - 2*x.2^3
set_option maxHeartbeats 2800000 in
def prim (x : Pair6) := IsCoprime x.1 x.2
set_option maxHeartbeats 2800000 in
def sqpart (z : ℕ) (x : Pair6) := (z:ℤ)^2 ∣ form x
variable {z p : ℕ} {x : Pair6}

set_option maxHeartbeats 2800000 in
theorem primNoZero [Fact p.Prime] (hx : prim x) (hz : sqpart z x) (hp : p ∣ z) :
    (x.1:ZMod p)^3 = 2*(x.2:ZMod p)^3 ∧ (x.2:ZMod p) ≠ 0 := by
  have hd : (p:ℤ) ∣ form x := dvd_trans (Int.natCast_dvd_natCast.mpr hp)
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hz)
  have h := (intCast_zmod_eq_zero_iff_dvd (form x) p).mpr hd
  unfold form at h
  push_cast at h
  refine ⟨sub_eq_zero.mp h,fun h2 => ?_⟩
  have h1 : (x.1:ZMod p) = 0 := by simpa [h2] using h
  obtain ⟨a,b,he⟩ := hx
  have t := congrArg (Int.cast (R:=ZMod p)) he
  push_cast at t
  simp [h1,h2] at t

set_option maxHeartbeats 2800000 in
theorem goodp (hx : prim x) (hz : sqpart z x) (hp : p ∣ z) [Fact p.Prime] :
    p ≠ 2 ∧ p ≠ 3 := by
  constructor
  · rintro rfl
    have h := (intCast_zmod_eq_zero_iff_dvd (form x) 4).mpr
      (dvd_trans (show (4:ℤ) ∣ (z:ℤ)^2 by
        simpa using pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) 2) hz)
    have h2 := (primNoZero hx hz hp).2
    have aux : ∀ a b : ZMod 4, a^3-2*b^3=0 → b^2=0 := by decide
    unfold form at h
    push_cast at h
    have h4 : (4:ℤ) ∣ x.2^2 := (intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [Int.cast_pow];exact aux _ _ h)
    have h3 := (intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_trans (by decide : (2:ℤ) ∣ 4) h4)
    simpa [h2] using h3
  · rintro rfl
    have h := (intCast_zmod_eq_zero_iff_dvd (form x) 9).mpr
      (dvd_trans (show (9:ℤ) ∣ (z:ℤ)^2 by
        simpa using pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) 2) hz)
    have h2 := (primNoZero hx hz hp).2
    have aux : ∀ a b : ZMod 9, a^3-2*b^3=0 → b^2=0 := by decide
    unfold form at h
    push_cast at h
    have h4 : (9:ℤ) ∣ x.2^2 := (intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [Int.cast_pow];exact aux _ _ h)
    have h3 := (intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_trans (by decide : (3:ℤ) ∣ 9) h4)
    simpa [h2] using h3

set_option maxHeartbeats 2800000 in
def res6 (p : ℕ) (x : Pair6) : ZMod p := (x.1:ZMod p)*(x.2:ZMod p)⁻¹

set_option maxHeartbeats 2800000 in
theorem resCube [Fact p.Prime] (hx : prim x) (hz : sqpart z x) (hp : p ∣ z) :
    res6 p x ^ 3 = 2 := by
  obtain ⟨h1,h2⟩ := primNoZero hx hz hp
  rw [res6,mul_pow,h1,mul_assoc,← mul_pow,mul_inv_cancel₀ h2,one_pow,mul_one]

set_option maxHeartbeats 2800000 in
theorem rootCard (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p))
    (hs : ∀ a ∈ s, a^3 = 2) : s.card ≤ 3 := by
  let f : Polynomial (ZMod p) := Polynomial.X^3 - Polynomial.C 2
  have he : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 3) _
  have hsub : s ⊆ f.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset,Polynomial.mem_roots he]
    simp [Polynomial.IsRoot,f,hs a ha]
  exact (card_le_card hsub).trans (Multiset.toFinset_card_le _ |>.trans
    ((Polynomial.card_roots' f).trans (le_of_eq Polynomial.natDegree_X_pow_sub_C)))

end
end CubicPhase
end


-- Module Det6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

variable {x y : Pair6} {z p : ℕ}
set_option maxHeartbeats 2800000 in
def det6 (x y : Pair6) := x.1*y.2 - x.2*y.1
set_option maxHeartbeats 2800000 in
def cof6 (x y : Pair6) := (x.1*y.2)^2+(x.1*y.2)*(x.2*y.1)+(x.2*y.1)^2

set_option maxHeartbeats 2800000 in
theorem cfNonzero [Fact p.Prime] (hx : prim x) (hz : sqpart z x)
    (hy : prim y) (ht : sqpart z y) (hp : p ∣ z) (he : res6 p x = res6 p y) :
    (cof6 x y : ZMod p) ≠ 0 := by
  obtain ⟨h1,h2⟩ := primNoZero hx hz hp
  have h4 := (primNoZero hy ht hp).2
  obtain ⟨hn,hm⟩ := goodp hx hz hp
  have h23 : (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 := by
    have hpr := Fact.out (p:=p.Prime)
    constructor
    · simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp
        (mt (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hn)
    · simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 3 p).mp
        (mt (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp hm)
  have hu : (x.1:ZMod p) ≠ 0 := by
    intro h0
    exact mul_ne_zero h23.1 (pow_ne_zero 3 h2) (h1.symm.trans (by rw [h0];norm_num))
  have he' : (x.2:ZMod p)*y.1 = (x.1:ZMod p)*y.2 := by
    unfold res6 at he
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff h2 h4] at he
    exact (mul_comm ..).trans he.symm
  unfold cof6
  push_cast
  rw [he']
  convert mul_ne_zero h23.2 (pow_ne_zero 2 (mul_ne_zero hu h4)) using 1
  ring

set_option maxHeartbeats 2800000 in
theorem detHigh (hx : prim x) (hz : sqpart z x) (hy : prim y) (ht : sqpart z y)
    (hz0 : z ≠ 0) (he : ∀ p ∈ z.primeFactors, res6 p x = res6 p y) :
    (z:ℤ)^2 ∣ det6 x y := by
  have hh : z.Coprime (cof6 x y).natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hd h
    let : Fact p.Prime := ⟨hp⟩
    exact cfNonzero hx hz hy ht hd (he p (Nat.mem_primeFactors.mpr ⟨hp,hd,hz0⟩))
      ((intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr h))
  have hc : IsCoprime (z:ℤ) (cof6 x y) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hh)
  apply (hc.pow_left (m:=2)).dvd_of_dvd_mul_right
  rw [show det6 x y * cof6 x y = form x*y.2^3 - form y*x.2^3 by unfold form det6 cof6;ring]
  exact dvd_sub (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left ht _)

set_option maxHeartbeats 2800000 in
theorem over6 {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β)
    (Y : Finset β) (g : β → ℝ) (hf : ∀ a ∈ X, f a ∈ Y)
    (hg : ∀ b ∈ Y, ((X.filter fun a => f a = b).card:ℝ) ≤ g b) :
    (X.card:ℝ) ≤ ∑ b ∈ Y, g b := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=Y) hf,Nat.cast_sum]
  exact sum_le_sum hg

set_option maxHeartbeats 2800000 in
theorem per6 {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β)
    (Y : Finset β) (g : ℝ) (hf : ∀ a ∈ X, f a ∈ Y)
    (hg : ∀ b ∈ Y, ((X.filter fun a => f a = b).card:ℝ) ≤ g) :
    (X.card:ℝ) ≤ (Y.card:ℝ)*g := by
  simpa using over6 X f Y (fun _ => g) hf hg

set_option maxHeartbeats 2800000 in
theorem perRoots (z : ℕ) (s : Finset ℕ) (hs : s ⊆ z.primeFactors)
    (X : Finset Pair6) (hx : ∀ a ∈ X, prim a ∧ sqpart z a)
    (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ Y ⊆ X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ p ∈ s, res6 p a = res6 p b) → (Y.card:ℝ) ≤ B) :
    (X.card:ℝ) ≤ (3:ℝ)^s.card * B := by
  induction s using Finset.induction_on generalizing X with
  | empty => simpa using hf X (Subset.refl _) (by simp)
  | @insert p s hps ih =>
    have hp := Nat.mem_primeFactors.mp (hs (mem_insert_self p s))
    let : Fact p.Prime := ⟨hp.1⟩
    have hr : ((X.image (res6 p)).card:ℝ) ≤ 3 := by
      norm_cast
      apply rootCard
      intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      exact resCube (hx a ha).1 (hx a ha).2 hp.2.1
    rw [card_insert_of_notMem hps,pow_succ',mul_assoc]
    refine (per6 X (res6 p) (X.image (res6 p)) (3^s.card*B)
      (fun a ha => mem_image_of_mem _ ha) ?_).trans
        (mul_le_mul_of_nonneg_right hr (by positivity))
    intro r _
    refine ih (fun k hk => hs (mem_insert_of_mem hk)) _ (fun a ha => hx a (mem_filter.mp ha).1) ?_
    intro Y hY hh
    apply hf Y (hY.trans (filter_subset _ _))
    intro a ha b hbb l hl
    rcases mem_insert.mp hl with rfl|h
    · exact (mem_filter.mp (hY ha)).2.trans (mem_filter.mp (hY hbb)).2.symm
    exact hh a ha b hbb l h

end
end CubicPhase
end


-- Module Slices6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

variable {R : ℝ} {z : ℕ}
set_option maxHeartbeats 2800000 in
def box6 (R : ℝ) (x : Pair6) := |(x.1:ℝ)| ≤ R ∧ |(x.2:ℝ)| ≤ R
set_option maxHeartbeats 2800000 in
def bound6 (R : ℝ) (z : ℕ) := 2*R^2/(z:ℝ)^2 + 1
set_option maxHeartbeats 2800000 in
def apart6 (z : ℕ) (X : Finset Pair6) := ∀ a ∈ X, ∀ b ∈ X, (z:ℤ)^2 ∣ det6 a b

set_option maxHeartbeats 2800000 in
theorem wedge6 (X : Finset Pair6) (hr : 0 < R) (hz : 0 < z) (hf : apart6 z X)
    (hx : ∀ x ∈ X, wedge R x) : (X.card:ℝ) ≤ bound6 R z := by
  have ht := primitiveSpacing X hr (show 0 < (z:ℤ)^2 by positivity) hx hf
  have he := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at he
  exact he.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)

set_option maxHeartbeats 2800000 in
theorem signed6 (X : Finset Pair6) (hr : 0 < R) (hz : 0 < z) (hf : apart6 z X)
    (hx : ∀ x ∈ X, prim x ∧ box6 R x ∧ |x.1| ≤ |x.2|) :
    (X.card:ℝ) ≤ 2*bound6 R z := by
  let s (x : Pair6) := decide (x.2 > 0)
  suffices hh : (X.card:ℝ) ≤ ((univ : Finset Bool).card:ℝ)*bound6 R z by simpa using hh
  refine per6 X s univ _ (fun _ _ => mem_univ _) ?_
  rintro (_|_) _
  · let f := fun x : Pair6 => (-x.1,-x.2)
    have hi : Function.Injective f := by
      intro a b h
      simpa [f,Prod.ext_iff] using h
    rw [← card_image_of_injective _ hi]
    apply wedge6 _ hr hz
    · intro a ha b hb
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hb
      simpa [det6,f] using hf x (mem_filter.mp hx').1 y (mem_filter.mp hy').1
    · intro a ha
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hs⟩ := mem_filter.mp hx'
      have h0 : x.2 ≤ 0 := by simpa [s] using hs
      obtain ⟨hp,ht,hb⟩ := hx x hm
      have hn : x.2 ≠ 0 := by
        intro he
        have he' : x.1=0 := by simpa [he] using hb
        obtain ⟨_,_,hc⟩ := hp
        simp [he,he'] at hc
      rw [abs_of_nonpos h0] at hb
      refine ⟨by dsimp [f]; omega,by simpa [f] using hb,?_,hp.neg_left.neg_right⟩
      have := ht.2
      rw [abs_of_nonpos (by exact_mod_cast h0 : (x.2:ℝ) ≤ 0)] at this
      simpa [f] using this
  · apply wedge6 _ hr hz
    · exact fun _ ha _ hb => hf _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    · intro a ha
      obtain ⟨hm,hs⟩ := mem_filter.mp ha
      have h0 : 0 < a.2 := by simpa [s] using hs
      obtain ⟨hp,ht,hb⟩ := hx a hm
      rw [abs_of_pos h0] at hb
      exact ⟨h0,hb,(le_abs_self _).trans ht.2,hp⟩

set_option maxHeartbeats 2800000 in
theorem four6 (X : Finset Pair6) (hr : 0 < R) (hz : 0 < z) (hf : apart6 z X)
    (hx : ∀ x ∈ X, prim x ∧ box6 R x) :
    (X.card:ℝ) ≤ 4*bound6 R z := by
  let s (x : Pair6) := decide (|x.1| ≤ |x.2|)
  suffices hh : (X.card:ℝ) ≤ ((univ : Finset Bool).card:ℝ)*(2*bound6 R z) by
    simpa [← mul_assoc] using hh.trans_eq
      (show ((univ : Finset Bool).card:ℝ)*(2*bound6 R z) = 4*bound6 R z by norm_num;ring)
  refine per6 X s univ _ (fun _ _ => mem_univ _) ?_
  rintro (_|_) _
  · rw [← card_image_of_injective _ (Prod.swap_injective (α:=ℤ) (β:=ℤ))]
    apply signed6 _ hr hz
    · intro a ha b hb
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hb
      rw [show det6 x.swap y.swap = -det6 x y by simp [det6,neg_sub],dvd_neg]
      exact hf x (mem_filter.mp hx').1 y (mem_filter.mp hy').1
    · intro a ha
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hs⟩ := mem_filter.mp hx'
      obtain ⟨hp,ht⟩ := hx x hm
      have hn : |x.2| < |x.1| := by simpa [s] using hs
      exact ⟨hp.symm,⟨ht.2,ht.1⟩,hn.le⟩
  · apply signed6 _ hr hz
    · exact fun _ ha _ hb => hf _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    · intro a ha
      obtain ⟨hm,hs⟩ := mem_filter.mp ha
      exact ⟨(hx a hm).1,(hx a hm).2,by simpa [s] using hs⟩

set_option maxHeartbeats 2800000 in
theorem slice6 (X : Finset Pair6) (hr : 0 < R) (hz : 0 < z)
    (hx : ∀ x ∈ X, prim x ∧ sqpart z x ∧ box6 R x) :
    (X.card:ℝ) ≤ (3:ℝ)^z.primeFactors.card * (4 * bound6 R z) := by
  apply perRoots z _ (Subset.refl _) _ (fun a ha => ⟨(hx a ha).1,(hx a ha).2.1⟩)
    _ (by unfold bound6;positivity)
  intro Y hy he
  apply four6 _ hr hz
  · intro a ha b hb
    obtain ⟨h1,h2,_⟩ := hx a (hy ha)
    obtain ⟨h3,h4,_⟩ := hx b (hy hb)
    exact detHigh h1 h2 h3 h4 hz.ne' (he a ha b hb)
  exact fun a ha => ⟨(hx a (hy ha)).1,(hx a (hy ha)).2.2⟩

end
end CubicPhase
end


-- Module Weighted6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

set_option maxHeartbeats 2800000 in
def estimate6 (C T : ℝ) := 1 ≤ T ∧ ∀ (K n a : ℝ), 1 ≤ K → 0 < n → K^6 ≤ n →
      n^2 ≤ 3*(C*K^162)^3 → a^12 ≤ loss 3 12*n →
      a^12*n^13 ≤ (T*K^319)^12 ∧ (a*(C*K^162)^2)^12*n^13 ≤ (T*K^319*n^2)^12

set_option maxHeartbeats 2800000 in
theorem cell6 {C T : ℝ} (hC : 0 < C) (hT : estimate6 C T)
    {k z K : ℕ} (hk : 0 < k) (hz : 0 < z) (hK : (1:ℝ) ≤ K)
    (hlo : K^6 < k*z) (hhi : ((k:ℝ)*z)^2 ≤ 3*(C*(K:ℝ)^162)^3) :
    (3:ℝ)^z.primeFactors.card*(4*bound6 (C*K^162/k) z) ≤
      12*T*(K:ℝ)^319*wt6 k*wt6 z := by
  let n : ℝ := (k:ℝ)*z
  let A := (3:ℝ)^z.primeFactors.card
  let R := C*(K:ℝ)^162
  let Y := T*(K:ℝ)^319
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  have hY : 0 < Y := by unfold Y; positivity
  have hn : 0 < n := by unfold n; positivity
  have ha : A^12 ≤ loss 3 12*n := by
    have h := radical_power 12 (by decide : 1 ≤ 3) hz
    norm_num only [Nat.cast_ofNat] at h
    apply h.trans
    refine mul_le_mul_of_nonneg_left ?_ (by unfold loss;positivity)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have hl : (K:ℝ)^6 ≤ n := by unfold n;exact_mod_cast hlo.le
  obtain ⟨ha1,ha2⟩ := hT.2 _ _ _ hK hn hl hhi ha
  have hw : (wt6 k*wt6 z)^12 = (n^13)⁻¹ := by
    rw [mul_pow,wt_pow,wt_pow,← mul_inv,← mul_pow]
  have hw0 := mul_pos (wt_pos hk) (wt_pos hz)
  have hb1 : A ≤ Y * (wt6 k * wt6 z) := by
    apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
    rw [mul_pow,hw,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ha1
  have hb2 : A*R^2/n^2 ≤ Y * (wt6 k * wt6 z) := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_right_comm Y]
    apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
    rw [mul_pow _ (wt6 k * wt6 z),hw,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ha2
  have hid : A*(4*bound6 (R/k) z) = 8*(A*R^2/n^2)+4*A := by
    unfold bound6 n
    rw [div_pow,mul_pow]
    ring
  rw [hid]
  calc
    _ ≤ 8*(Y*(wt6 k*wt6 z))+4*(Y*(wt6 k*wt6 z)) := by gcongr
    _ = _ := by unfold Y;ring

set_option maxHeartbeats 2800000 in
theorem prodSum6 {α : Type} (X : Finset α)
    (f : α → ℕ × ℕ) (U : ℝ) (hu : 0 ≤ U)
    (hc : ∀ k z : ℕ, ((X.filter (fun x => f x = (k,z))).card:ℝ) ≤ U*wt6 k*wt6 z) :
    (X.card:ℝ) ≤ U*total6*total6 := by
  let I := X.image (fun x => (f x).1)
  let J := X.image (fun x => (f x).2)
  have him : ∀ x ∈ X, f x ∈ I ×ˢ J :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  apply (over6 X f (I ×ˢ J) (fun p => U*wt6 p.1*wt6 p.2) him (fun b _ => hc b.1 b.2)).trans
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (wt_sum I) hu) (wt_sum J)
    (sum_nonneg (fun n _ => wt_nonneg n)) (mul_nonneg hu total_nonneg)

end
end CubicPhase
end


-- Module StripFactor6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

set_option maxHeartbeats 2800000 in
/-- A multiple of a squarefree number with a short contaminating factor.
    Take out its gcd first, then remove the residual shared primes. -/
theorem split6 {M t n : ℕ} (hm : 0 < M) (ht : 0 < t) (hn : Squarefree n)
    (hd : M ∣ t^3*n) :
    ∃ S Q : ℕ, M = S*Q ∧ Squarefree Q ∧ S.Coprime Q ∧
      Q.Coprime (Nat.factorial 26*t) ∧ S ≤ Nat.factorial 26*t^4 := by
  let b := Nat.gcd M (t^3)
  obtain ⟨m,u,hc,h1,h2⟩ := Nat.exists_coprime M (t^3)
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hm
  have hm' : m ∣ n := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hb
    rw [mul_comm b m,← h1,← mul_assoc, mul_comm b u,← h2]
    exact hd
  have hms := hn.squarefree_of_dvd hm'
  let v := Nat.factorial 26*t
  let c := Nat.gcd m v
  let q := m/c
  have hc' : c ∣ m := Nat.gcd_dvd_left m v
  have h3 : c*q = m := Nat.mul_div_cancel' hc'
  have h4 : q.Coprime v := Nat.coprime_div_gcd_of_squarefree hms (by unfold v; positivity)
  have h5 : q.Coprime b := ((h4.of_dvd_right (dvd_mul_left t (Nat.factorial 26))).pow_right 3).of_dvd_right
    (Nat.gcd_dvd_right M (t^3))
  have h6 : Squarefree (c*q) := h3.symm ▸ hms
  refine ⟨b*c,q,?_,hms.squarefree_of_dvd (Nat.div_dvd_of_dvd hc'),
    Nat.coprime_mul_iff_left.mpr ⟨h5.symm,Nat.coprime_of_squarefree_mul h6⟩,h4,?_⟩
  · rw [mul_assoc,h3,mul_comm]; exact h1
  calc
    _ ≤ t^3 * v := Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right ..))
      (Nat.le_of_dvd (by unfold v;positivity) (Nat.gcd_dvd_right ..))
    _ = _ := by unfold v;ring

set_option maxHeartbeats 2800000 in
theorem factor6 {Q r s d e S : ℕ} (hq : Squarefree Q) (hS : S.Coprime Q)
    (ht : Q.Coprime (Nat.factorial 26)) (hd : 0 < d) (he : 0 < e)
    (hr : r.Prime) (hs : s.Prime) (hrd : d < r) (hre : e < r) (hrs : r < s)
    (hu : r*s ∣ Q) :
    ∃ c q, Q = c*(r*(s*q)) ∧ c.Coprime (r*(s*q)) ∧ r.Coprime (s*q) ∧
      s.Coprime q ∧ Squarefree q ∧ c ∣ Nat.factorial 26*S*d*e ∧
      (Nat.factorial 26*S*d*e).Coprime (r*(s*q)) ∧ c ≤ d*e ∧ q ∣ Q := by
  let c := Nat.gcd Q (d*e)
  let u := Q/c
  have hco : u.Coprime (d*e) := Nat.coprime_div_gcd_of_squarefree hq (by positivity)
  have hcu : c*u = Q := Nat.mul_div_cancel' (Nat.gcd_dvd_left Q (d*e))
  have hp : ∀ p : ℕ, p.Prime → r ≤ p → p.Coprime (d*e) := by
    intro p h h'
    exact Nat.coprime_mul_iff_right.mpr
      ⟨h.coprime_iff_not_dvd.mpr (fun h1 => (hrd.trans_le h').not_ge (Nat.le_of_dvd hd h1)),
       h.coprime_iff_not_dvd.mpr (fun h1 => (hre.trans_le h').not_ge (Nat.le_of_dvd he h1))⟩
  have hcp : (r*s).Coprime c := (Nat.coprime_mul_iff_left.mpr
    ⟨hp r hr le_rfl,hp s hs hrs.le⟩).of_dvd_right (Nat.gcd_dvd_right Q (d*e))
  obtain ⟨q,hq'⟩ := hcp.dvd_of_dvd_mul_left (show r*s ∣ c*u from hcu.symm ▸ hu)
  rw [mul_assoc] at hq'
  have hx : Squarefree (c*u) := by rwa [hcu]
  have hq1 : Squarefree u := hx.squarefree_of_dvd (dvd_mul_left _ _)
  have hc1 := Nat.coprime_of_squarefree_mul hx
  have hd1 : u ∣ Q := by rw [← hcu]; exact dvd_mul_left _ _
  have ht1 : u.Coprime (Nat.factorial 26*S*d*e) := by
    rw [mul_assoc _ d e]
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mpr ⟨ht,hS.symm⟩).of_dvd_left hd1,hco⟩
  refine ⟨c,q,?_⟩
  rw [← hq']
  have hq2 : Squarefree (r*(s*q)) := by rwa [← hq']
  have hq3 := hq2.squarefree_of_dvd (dvd_mul_left (s*q) r)
  have hc2 : c ∣ d*e := Nat.gcd_dvd_right .. 
  refine ⟨hcu.symm,hc1,Nat.coprime_of_squarefree_mul hq2,Nat.coprime_of_squarefree_mul hq3,
    hq3.squarefree_of_dvd (dvd_mul_left ..),?_,ht1.symm,Nat.le_of_dvd (by positivity) hc2,?_⟩
  · rw [mul_assoc _ d e];exact dvd_mul_of_dvd_right hc2 _
  · exact dvd_trans (show q ∣ u by rw [hq']; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _) hd1

end
end CubicPhase
end


-- Module Primitive6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

set_option maxHeartbeats 2800000 in
def scale6 (k : ℕ) (a : Pair6) : Pair6 := ((k:ℤ)*a.1,(k:ℤ)*a.2)
set_option maxHeartbeats 2800000 in
def mag6 (i : ℕ) (a : Pair6) : ℕ := (DirectionalCubic.W (i:ℤ) a.1 a.2).natAbs
set_option maxHeartbeats 2800000 in
def img6 (i : ℕ) (a : Pair6) : Pair6 :=
  (2*a.2-(i:ℤ)*a.1,a.1+(i:ℤ)^2*a.2)

set_option maxHeartbeats 2800000 in
theorem idx6 (i : ℕ) (a : Pair6) :
    (form (img6 i a)).natAbs = (i^3+2)*mag6 i a := by
  unfold form img6 mag6
  dsimp only
  rw [DirectionalCubic.indexForm,Int.natAbs_mul,Int.natAbs_neg]
  have hh : (i:ℤ)^3+2 = ((i^3+2:ℕ):ℤ) := by push_cast;rfl
  rw [hh,Int.natAbs_natCast]

set_option maxHeartbeats 2800000 in
theorem divide6 {x : Pair6} (hx : form x ≠ 0) :
    ∃ (k z l : ℕ) (a : Pair6), 0 < k ∧ 0 < z ∧ x = scale6 k a ∧
      prim a ∧ Squarefree l ∧ (form a).natAbs = z^2*l ∧
      (form x).natAbs = k^3*(z^2*l) := by
  have h0 : 0 < Nat.gcd x.1.natAbs x.2.natAbs := by
    by_contra! h
    have ht := Nat.eq_zero_of_le_zero h
    have hu := Nat.gcd_eq_zero_iff.mp ht
    have h1 : x.1 = 0 := Int.natAbs_eq_zero.mp hu.1
    have h2 : x.2 = 0 := Int.natAbs_eq_zero.mp hu.2
    simp [form,h1,h2] at hx
  let k := Nat.gcd x.1.natAbs x.2.natAbs
  let a : Pair6 := (x.1/k,x.2/k)
  have h1 : x.1 = (k:ℤ)*a.1 := (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..))).symm
  have h2 : x.2 = (k:ℤ)*a.2 := (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..))).symm
  have he : x = scale6 k a := Prod.ext h1 h2
  have ha : prim a := by
    have hh : k = k*(Nat.gcd a.1.natAbs a.2.natAbs) := calc
      k = Nat.gcd x.1.natAbs x.2.natAbs := rfl
      _ = _ := by rw [h1,h2,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
    apply Int.isCoprime_iff_nat_coprime.mpr
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left h0 (hh.symm.trans (mul_one k).symm))
  obtain ⟨l,z,ht,hl⟩ := Nat.sq_mul_squarefree (form a).natAbs
  have hh : (form x).natAbs = k^3*(z^2*l) := by
    rw [show form x = (k:ℤ)^3*form a by rw [he];unfold form scale6;dsimp;ring,
      Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,ht]
  have hz : 0 < z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hh
    simp [hx] at hh
  exact ⟨k,z,l,a,h0,hz,he,ha,hl,ht.symm,hh⟩

set_option maxHeartbeats 2800000 in
def rich6 (K : ℕ) (x : Pair6) : Prop :=
  ∃ (k z : ℕ) (a : Pair6), 0 < k ∧ 0 < z ∧ K^6 < k*z ∧ x = scale6 k a ∧
    prim a ∧ sqpart z a ∧ form a ≠ 0

structure Smooth6 (i K : ℕ) (b : Pair6) (S Q : ℕ) : Prop where
  hm : mag6 i b = S*Q
  sf : Squarefree Q
  sep : S.Coprime Q
  small : Q.Coprime (Nat.factorial 26)
  v : IsUnit ((img6 i b).2 : ZMod Q)
  size : S ≤ Nat.factorial 26*K^24

set_option maxHeartbeats 2800000 in
theorem smooth6 {i K : ℕ} {b : Pair6} (hm : 0 < mag6 i b) (hn : ¬ rich6 K (img6 i b)) :
    ∃ S Q, Smooth6 i K b S Q := by
  have hi := idx6 i b
  have hx : form (img6 i b) ≠ 0 := Int.natAbs_pos.mp (by rw [hi];positivity)
  obtain ⟨k,z,l,a,hk,hz,he,ha,hl,hs,hf⟩ := divide6 hx
  have ht : k*z ≤ K^6 := by
    by_contra! h
    have h0 : form a ≠ 0 := by
      intro hh
      apply hx
      exact Int.natAbs_eq_zero.mp (by rw [hf,← hs,hh];simp)
    apply hn
    refine ⟨k,z,a,hk,hz,h,he,ha,?_,h0⟩
    unfold sqpart
    rw [← Nat.cast_pow,Int.natCast_dvd,hs]
    exact dvd_mul_right ..
  have hd : mag6 i b ∣ (k*z)^3*l := by
    have hh : mag6 i b ∣ (form (img6 i b)).natAbs := by rw [hi]; exact dvd_mul_left ..
    rw [hf] at hh
    rw [show (k*z)^3*l = k^3*(z^2*l)*z by ring]
    exact dvd_mul_of_dvd_left hh _
  obtain ⟨S,Q,hM,hq,hc,hQ,hS⟩ := split6 hm (Nat.mul_pos hk hz) hl hd
  obtain ⟨hQ1,hQ2⟩ := Nat.coprime_mul_iff_right.mp hQ
  refine ⟨S,Q,hM,hq,hc,hQ1,unit_cast ?_,hS.trans ?_⟩
  · apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have h3 : p ∣ (form (img6 i b)).natAbs := by
      rw [hi,hM];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _
    have h4 : p ∣ (img6 i b).1.natAbs := by
      apply hp.dvd_of_dvd_pow (m:=(img6 i b).1.natAbs) (n:=3)
      rw [← Int.natAbs_pow,← Int.natCast_dvd]
      have hu := Int.natCast_dvd.mpr h3
      have hv := Int.natCast_dvd.mpr h2
      unfold form at hu
      have hh := dvd_add hu (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 3 ≠ 0)) 2)
      simpa using hh
    have hn' : ¬ p ∣ k := by
      intro hh
      exact hp.not_dvd_one ((Nat.dvd_gcd h1 (dvd_mul_of_dvd_left hh z)).trans
        (by rw [hQ2.gcd_eq_one]))
    rw [he] at h2 h4
    simp only [scale6,Int.natAbs_mul,Int.natAbs_natCast] at h2 h4
    have hu := (hp.dvd_mul.mp h4).resolve_left hn'
    have hv := (hp.dvd_mul.mp h2).resolve_left hn'
    have hc' := (Int.isCoprime_iff_nat_coprime.mp ha).gcd_eq_one
    exact hp.not_dvd_one (hc' ▸ Nat.dvd_gcd hu hv)
  · rw [show K^24 = (K^6)^4 by rw [← pow_mul]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

end
end CubicPhase
end


-- Module Rich6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

variable {k z K : ℕ} {x a : Pair6} {Y C T : ℝ}

set_option maxHeartbeats 2800000 in
def keys6 (K : ℕ) (x : Pair6) : ℕ × ℕ :=
  if h : rich6 K x then (h.choose,h.choose_spec.choose) else (0,0)
set_option maxHeartbeats 2800000 in
def unscale6 (k : ℕ) (x : Pair6) : Pair6 := (x.1/k,x.2/k)

set_option maxHeartbeats 2800000 in
theorem key_spec6 (hx : rich6 K x) (he : keys6 K x = (k,z)) :
    0 < k ∧ 0 < z ∧ K^6 < k*z ∧ x = scale6 k (unscale6 k x) ∧
    prim (unscale6 k x) ∧ sqpart z (unscale6 k x) ∧ form (unscale6 k x) ≠ 0 := by
  rw [keys6,dif_pos hx,Prod.mk.injEq] at he
  have hh := hx.choose_spec.choose_spec
  rw [he.2,he.1] at hh
  obtain ⟨b,hk,hz,h1,h2,ht,hu,hv⟩ := hh
  have ht' : (k:ℤ) ≠ 0 := by positivity
  have ha : unscale6 k x = b := by rw [h2];simp [unscale6,scale6,Int.mul_ediv_cancel_left _ ht']
  rw [ha]
  exact ⟨hk,hz,h1,h2,ht,hu,hv⟩

set_option maxHeartbeats 2800000 in
theorem boxSmaller (hx : box6 Y (scale6 k a)) (hk : 0 < k) : box6 (Y/k) a := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  simp only [box6,scale6,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos h] at hx
  exact ⟨(le_div_iff₀ h).mpr ((mul_comm ..).le.trans hx.1),
    (le_div_iff₀ h).mpr ((mul_comm ..).le.trans hx.2)⟩

set_option maxHeartbeats 2800000 in
theorem limitZ6 (hx : box6 Y (scale6 k a)) (hk : 0 < k)
    (hz : sqpart z a) (hn : form a ≠ 0) : ((k:ℝ)*z)^2 ≤ 3*Y^3 := by
  have ht : (z:ℤ)^2 ≤ |form a| := Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases le_total 0 (form a) with h|h
    · rw [abs_of_nonneg h];exact hz
    · rw [abs_of_nonpos h,dvd_neg];exact hz)
  have hh : (z:ℝ)^2 ≤ |((form a):ℝ)| := by exact_mod_cast ht
  have h0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : |((form (scale6 k a)):ℝ)| ≤ 3*Y^3 := by
    let b := scale6 k a
    change |((b.1^3 - 2*b.2^3:ℤ):ℝ)| ≤ _
    push_cast
    apply (abs_sub ..).trans
    rw [abs_pow,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx.1 3,pow_le_pow_left₀ (abs_nonneg _) hx.2 3]
  have ht' : form (scale6 k a) = (k:ℤ)^3*form a := by unfold form scale6;dsimp;ring
  rw [ht',Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity)] at hb
  rw [mul_pow]
  exact (mul_le_mul (pow_le_pow_right₀ h0 (by decide : 2 ≤ 3)) hh (sq_nonneg _) (by positivity)).trans hb

set_option maxHeartbeats 2800000 in
theorem richBound6 (X : Finset Pair6) (hC : 0 < C) (hT : estimate6 C T) (hK : 1 ≤ K)
    (hx : ∀ x ∈ X, box6 (C*(K:ℝ)^162) x ∧ rich6 K x) :
    (X.card:ℝ) ≤ 12*T*(K:ℝ)^319*total6*total6 := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  let Y := C*(K:ℝ)^162
  apply prodSum6 X (keys6 K) _ (by positivity)
  intro k z
  let Z := X.filter (fun x => keys6 K x = (k,z))
  by_cases h : Z.Nonempty
  · have hs : ∀ x ∈ Z, box6 Y x ∧ 0 < k ∧ 0 < z ∧ K^6 < k*z ∧ x = scale6 k (unscale6 k x) ∧
        prim (unscale6 k x) ∧ sqpart z (unscale6 k x) ∧ form (unscale6 k x) ≠ 0 := by
      intro x hx'
      obtain ⟨hm,he⟩ := mem_filter.mp hx'
      exact ⟨(hx x hm).1,key_spec6 (hx x hm).2 he⟩
    obtain ⟨a,ha⟩ := h
    obtain ⟨hb,hk,hz,hlo,he,_,ht,hn⟩ := hs a ha
    have hi : ((k:ℝ)*z)^2 ≤ 3*Y^3 := limitZ6 (by rw [← he]; exact hb : box6 Y (scale6 k (unscale6 k a))) hk ht hn
    apply le_trans _ (cell6 hC hT hk hz (by exact_mod_cast hK) hlo hi)
    have hinj : Set.InjOn (unscale6 k) Z := by
      intro x hm y hn heq
      exact (hs x hm).2.2.2.2.1.trans ((congrArg (scale6 k) heq).trans (hs y hn).2.2.2.2.1.symm)
    change (Z.card:ℝ) ≤ _
    rw [← card_image_of_injOn hinj]
    apply slice6 _ (by positivity) hz
    intro b hbb
    obtain ⟨x,hm,rfl⟩ := mem_image.mp hbb
    obtain ⟨h1,_,_,_,h2,h3,h4,_⟩ := hs x hm
    exact ⟨h3,h4,boxSmaller (by rw [← h2]; exact h1) hk⟩
  · change (Z.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (wt_nonneg _)) (wt_nonneg _)

end
end CubicPhase
end


-- Module Flat6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section

set_option maxHeartbeats 2800000 in
def amp6 : ℕ := (2^200)^3
set_option maxHeartbeats 2800000 in
def scaleC : ℝ := 10*2^160
set_option maxHeartbeats 2800000 in
theorem scaleCpos : 0 < scaleC := by unfold scaleC;positivity
structure Frame6 (P H K D i : ℕ) : Prop where
  large : amp6 ≤ K
  ph : H^3 ≤ 2*P
  lo : K^160 ≤ H
  hi : H < (K+1)^160
  hd : Cut K D
  dir : i ∈ ShortPencil.Dirs K

set_option maxHeartbeats 2800000 in
def line6 (i : ℕ) (x : Pt) : Pair6 := (x.1-(i:ℤ)*x.2.1,x.2.2)
set_option maxHeartbeats 2800000 in
def loc6 (i : ℕ) (b : Pair6) (u : ℤ) := atU i b.1 b.2 u
set_option maxHeartbeats 2800000 in
def meet6 (H i : ℕ) := (B H).image (line6 i)
set_option maxHeartbeats 2800000 in
def label6 (P H i : ℕ) (b : Pair6) := tag P H i (loc6 i b 0)
set_option maxHeartbeats 2800000 in
def reject6 (i K : ℕ) (b : Pair6) := mag6 i b < K^450 ∨ rich6 K (img6 i b)
set_option maxHeartbeats 2800000 in
def active6 (P H i K : ℕ) (b : Pair6) :=
  b ∈ meet6 H i ∧ label6 P H i b ∧ ¬ reject6 i K b
set_option maxHeartbeats 2800000 in
def axes6 (P H i K : ℕ) := (meet6 H i).filter (fun b => active6 P H i K b)
set_option maxHeartbeats 2800000 in
def except6 (H i K : ℕ) := (B H).filter (fun x => reject6 i K (line6 i x))

variable {P H K D i : ℕ} {b : Pair6} {x : Pt}

set_option maxHeartbeats 2800000 in
@[simp] theorem line_loc6 (i : ℕ) (b : Pair6) (u : ℤ) : line6 i (loc6 i b u) = b := by
  simp [line6,loc6,atU]
set_option maxHeartbeats 2800000 in
@[simp] theorem loc_line6 (i : ℕ) (x : Pt) : loc6 i (line6 i x) x.2.1 = x := by
  simp [line6,loc6,atU]
set_option maxHeartbeats 2800000 in
theorem tagLine6 (P H i : ℕ) (x : Pt) : label6 P H i (line6 i x) ↔ tag P H i x := by
  simp only [label6,loc6,line6,atU,tag,DirectionalCount.tag,DirectionalCount.pass,
    DirectionalCount.W,mul_zero,add_zero,sub_zero]
set_option maxHeartbeats 2800000 in
theorem lineMag6 (i : ℕ) (x : Pt) : mag6 i (line6 i x) = (W i x).natAbs := rfl
set_option maxHeartbeats 2800000 in
theorem lineV6 (i : ℕ) (x : Pt) : (img6 i (line6 i x)).2 = V i x := rfl
set_option maxHeartbeats 2800000 in
theorem inAxes6 : b ∈ axes6 P H i K ↔ active6 P H i K b :=
  mem_filter.trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
set_option maxHeartbeats 2800000 in
theorem miss6 (hx : x ∈ B H \ except6 H i K) (ht : tag P H i x) :
    active6 P H i K (line6 i x) := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  exact ⟨mem_image_of_mem _ h1,(tagLine6 ..).mpr ht,fun h => h2 (mem_filter.mpr ⟨h1,h⟩)⟩

namespace Frame6
variable (h : Frame6 P H K D i)
include h
set_option maxHeartbeats 2800000 in
theorem hk : 1 ≤ K := le_trans (by unfold amp6;decide) h.large
set_option maxHeartbeats 2800000 in
theorem hH : 1 ≤ H := (Nat.one_le_pow _ _ h.hk).trans h.lo
set_option maxHeartbeats 2800000 in
theorem hD : 1 ≤ D := h.hd.low (by simpa using h.hk : 1^32 ≤ K)
set_option maxHeartbeats 2800000 in
theorem hs : K < i := (mem_Ioc.mp h.dir).1
set_option maxHeartbeats 2800000 in
theorem ht : i ≤ 2*K := (mem_Ioc.mp h.dir).2
set_option maxHeartbeats 2800000 in
theorem high : H ≤ 2^160*K^160 := by
  rw [← mul_pow]
  exact h.hi.le.trans (Nat.pow_le_pow_left (by have := h.hk;omega) _)
set_option maxHeartbeats 2800000 in
theorem smallD : D ≤ K :=
  (Nat.le_self_pow (by decide : 32 ≠ 0) D).trans h.hd.1
set_option maxHeartbeats 2800000 in
theorem mag_le (hb : b ∈ meet6 H i) : mag6 i b ≤ amp6*K^483 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  rw [lineMag6]
  calc
    _ ≤ 1000*K^3*H^3 := ShortPencil.sizeW h.hk h.dir hx
    _ ≤ 1000*K^3*(2^160*K^160)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.high _)
    _ = (1000*(2^160)^3)*K^483 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold amp6;decide)

set_option maxHeartbeats 2800000 in
theorem coord_bounds (hb : b ∈ meet6 H i) :
    |b.1| ≤ 3*(K:ℤ)*H ∧ |b.2| ≤ H := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have hx' := inside.mp hx
  refine ⟨?_,abs_le.mpr hx'.2.2⟩
  have hi : (i:ℤ) ≤ 2*K := by exact_mod_cast h.ht
  have hk' : (1:ℤ) ≤ K := by exact_mod_cast h.hk
  have hh : (H:ℤ) ≤ K*(H:ℤ) := le_mul_of_one_le_left (by positivity) hk'
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  linarith only [hh,abs_le.mpr hx'.1,mul_le_mul hi (abs_le.mpr hx'.2.1)
    (abs_nonneg _) (by positivity)]

set_option maxHeartbeats 2800000 in
theorem imgBox (hb : b ∈ meet6 H i) : box6 (scaleC*(K:ℝ)^162) (img6 i b) := by
  obtain ⟨hw,hv⟩ := h.coord_bounds hb
  have hi : (i:ℤ) ≤ 2*K := by exact_mod_cast h.ht
  have hk : (1:ℤ) ≤ K := by exact_mod_cast h.hk
  have hn : (K:ℤ)*H ≤ (K:ℤ)^2*H :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide)) (by positivity)
  have ht : (H:ℤ) ≤ K*(H:ℤ) := le_mul_of_one_le_left (by positivity) hk
  have h1 : |(img6 i b).1| ≤ 10*(K:ℤ)^2*H := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_of_nonneg (Int.natCast_nonneg _)]
    linarith only [ht,hn,hv,mul_le_mul hi hw (abs_nonneg _) (by positivity),Int.natCast_nonneg H]
  have h2 : |(img6 i b).2| ≤ 10*(K:ℤ)^2*H := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg _)]
    linarith only [hn,hw,mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg _) hi 2) hv
      (abs_nonneg _) (by positivity), show (0:ℤ) ≤ (K:ℤ)^2*H by positivity]
  have hu : 10*(K:ℝ)^2*H ≤ scaleC*(K:ℝ)^162 := calc
    _ ≤ 10*(K:ℝ)^2*(2^160*K^160) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast h.high) (by positivity)
    _ = _ := by unfold scaleC;ring
  exact ⟨le_trans (by exact_mod_cast h1) hu,le_trans (by exact_mod_cast h2) hu⟩
end Frame6

end
end CubicPhase
end


-- Module Counts6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}

set_option maxHeartbeats 2800000 in
theorem extent6 (Y : Finset ℤ) (a : ℤ) {b J : ℕ} (hb : J ≤ b) (hj : J ≤ H)
    (hj0 : 0 < J) (hy : ∀ y ∈ Y, |a+(b:ℤ)*y| ≤ H) :
    (Y.card:ℝ) ≤ 4*H/(J:ℝ) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < J)).mpr
  by_cases he : Y.Nonempty
  · let l := Y.min' he
    let t := Y.max' he
    have hl : l ∈ Y := min'_mem _ _
    have ht : t ∈ Y := max'_mem _ _
    have hlt : l ≤ t := min'_le Y t ht
    have hs : Y ⊆ Icc l t := fun y h => mem_Icc.mpr ⟨min'_le Y y h,le_max' Y y h⟩
    have hc := card_le_card hs
    rw [Int.card_Icc] at hc
    have h1 := mul_le_mul_of_nonneg_right (by omega : (Y.card:ℤ) ≤ t-l+1) (Int.natCast_nonneg J)
    have h2 := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hb) (sub_nonneg.mpr hlt)
    have h3 : (Y.card:ℤ)*J ≤ 4*(H:ℤ) := by
      linarith only [h1,h2,(abs_le.mp (hy l hl)).1,(abs_le.mp (hy t ht)).2,Int.ofNat_le.mpr hj,
        Int.natCast_nonneg H]
    exact_mod_cast h3
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty];simp

set_option maxHeartbeats 2800000 in
def axis6 (R : ℕ) := Icc (-(R:ℤ)) (R:ℤ)
set_option maxHeartbeats 2800000 in
theorem ax6 {R : ℕ} {a : ℤ} : a ∈ axis6 R ↔ |a| ≤ R := mem_Icc.trans abs_le.symm
set_option maxHeartbeats 2800000 in
theorem axisCount6 {R : ℕ} (hr : 1 ≤ R) : ((axis6 R).card:ℝ) ≤ 3*R := by
  unfold axis6
  rw [Int.card_Icc]
  exact_mod_cast (show (((R+1:ℕ):ℤ) - -(R:ℤ)).toNat ≤ 3*R by omega)

namespace Frame6
variable (h : Frame6 P H K D i)
include h
set_option maxHeartbeats 2800000 in
theorem kH : K ≤ H := (Nat.le_self_pow (by decide : 160 ≠ 0) K).trans h.lo
set_option maxHeartbeats 2800000 in
theorem meetCard : ((meet6 H i).card:ℝ) ≤ 27*K*H^2 := by
  have hs : meet6 H i ⊆ axis6 (3*K*H) ×ˢ axis6 H := by
    intro b hb
    obtain ⟨hl,hr⟩ := h.coord_bounds hb
    exact mem_product.mpr ⟨ax6.mpr (by push_cast;exact hl),ax6.mpr hr⟩
  have hu : 1 ≤ 3*K*H := by have := h.hk;have := h.hH;exact Nat.succ_le_of_lt (by positivity)
  have hh : ((meet6 H i).card:ℝ) ≤ ((axis6 (3*K*H) ×ˢ axis6 H).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card hs)
  rw [card_product,Nat.cast_mul] at hh
  apply hh.trans
  apply (mul_le_mul (axisCount6 hu) (axisCount6 h.hH) (by positivity) (by positivity)).trans
  push_cast
  exact le_of_eq (by ring)
set_option maxHeartbeats 2800000 in
theorem oneLine (X : Finset Pt) (hx : ∀ x ∈ X, x ∈ B H ∧ line6 i x = b) :
    (X.card:ℝ) ≤ 4*H/(K:ℝ) := by
  let f := fun x : Pt => x.2.1
  have hf : Set.InjOn f X := by
    intro x hx' y hy' he
    have h1 := (hx x hx').2.trans (hx y hy').2.symm
    exact (loc_line6 i x).symm.trans ((congrArg₂ (loc6 i) h1 he).trans (loc_line6 i y))
  rw [← card_image_of_injOn hf]
  apply extent6 _ b.1 h.hs.le h.kH h.hk
  intro y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  obtain ⟨hh,rfl⟩ := hx x hx'
  simpa [line6,f] using (abs_le.mpr (inside.mp hh).1)
end Frame6

end
end CubicPhase
end


-- Module Band6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}

structure Pack6 where
  S : ℕ
  Q : ℕ
  r : ℕ
  s : ℕ

set_option maxHeartbeats 2800000 in
def step6 (d e : ℕ) (p : Pack6) := Nat.factorial 26*p.S*d*e
structure Accept6 (i K : ℕ) (b : Pair6) (p : Pack6) : Prop where
  sc : Smooth6 i K b p.S p.Q
  pos : p.S*p.Q ≠ 0
  rp : p.r.Prime
  sp : p.s.Prime
  hrs : p.r < p.s
  hr : K^100 < p.r
  hq : p.r*p.s ∣ p.Q
  lo : K^232 ≤ p.r*p.s
  hi : p.r*p.s ≤ K^236
  top : p.s ≤ K^119
  low : K^450 ≤ p.S*p.Q

set_option maxHeartbeats 2800000 in
theorem ifact6 : Nat.factorial 26 ≤ amp6 := by unfold amp6;decide
set_option maxHeartbeats 2800000 in
theorem sa6 {S : ℕ} (h : amp6 ≤ K) (hh : S ≤ Nat.factorial 26*K^24) : S ≤ K^25 :=
  hh.trans ((Nat.mul_le_mul_right _ (ifact6.trans h)).trans (le_of_eq (by ring)))
set_option maxHeartbeats 2800000 in
theorem index6 (hd : d ∈ indices D) : 1 ≤ d ∧ d ≤ D :=
  ⟨Nat.pos_of_ne_zero (mem_filter.mp hd).2.1.ne_zero,mem_Iic.mp (mem_filter.mp hd).1⟩
set_option maxHeartbeats 2800000 in
theorem act6 (ha : active6 P H i K b) : K^450 ≤ mag6 i b ∧ ¬ rich6 K (img6 i b) :=
  ⟨le_of_not_gt fun hx => ha.2.2 (Or.inl hx),fun hx => ha.2.2 (Or.inr hx)⟩
set_option maxHeartbeats 2800000 in
theorem ltPow6 {a b n : ℕ} (h : a^n < b^n) : a < b :=
  lt_of_not_ge fun h1 => h.not_ge (Nat.pow_le_pow_left h1 _)
set_option maxHeartbeats 2800000 in
theorem lePow6 {a b n : ℕ} (hn : n ≠ 0) (h : a^n ≤ b^n) : a ≤ b :=
  le_of_not_gt fun h1 => h.not_gt (Nat.pow_lt_pow_left h1 hn)

namespace Frame6
variable (h : Frame6 P H K D i)
include h

set_option maxHeartbeats 2800000 in
theorem powHi {n : ℕ} (hn : n ≤ 147) : H^n ≤ K^(160*n+40) := by
  apply (Nat.pow_le_pow_left h.high n).trans
  rw [mul_pow,← pow_mul,← pow_mul,pow_add,mul_comm]
  have h2 : 2^(160*n) ≤ amp6^40 := by
    unfold amp6
    rw [← pow_mul (2:ℕ) 200 3, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mul_le_mul_left _ (h2.trans (Nat.pow_le_pow_left h.large _))

set_option maxHeartbeats 2800000 in
theorem pack (ha : active6 P H i K b) : ∃ p, Accept6 i K b p := by
  obtain ⟨hlo,hn⟩ := act6 ha
  have hk := h.hk
  have hm : 0 < mag6 i b := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨S,Q,hc⟩ := smooth6 hm hn
  rw [hc.hm] at hm hlo
  have hS : 0 < S := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  obtain ⟨r,s,rp,_,sp,_,hr1,hr2,hs1,hs2,_,_,hd,_⟩ := ha.2.1
  have hrs : r < s := ltPow6 (hr2.trans_lt hs1)
  have hr : K^100 < r := by
    apply ltPow6 (n:=100)
    rw [← pow_mul]
    apply lt_of_le_of_lt _ hr1
    apply le_trans _ (Nat.pow_le_pow_left h.lo 72)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hk (by decide)
  have hsr : S < r := lt_of_le_of_lt ((sa6 h.large hc.size).trans
    (Nat.pow_le_pow_right hk (by decide : 25 ≤ 100))) hr
  have hcop : (r*s).Coprime S := Nat.coprime_mul_iff_left.mpr
    ⟨rp.coprime_iff_not_dvd.mpr fun hh => hsr.not_ge (Nat.le_of_dvd hS hh),
     sp.coprime_iff_not_dvd.mpr fun hh => (hsr.trans hrs).not_ge (Nat.le_of_dvd hS hh)⟩
  have hdv : r*s ∣ S*Q := by
    rw [← hc.hm,← line_loc6 i b 0,lineMag6]
    exact Int.natCast_dvd.mp hd
  refine ⟨⟨S,Q,r,s⟩,hc,hm.ne',rp,sp,hrs,hr,hcop.dvd_of_dvd_mul_left hdv,?_,?_,?_,hlo⟩
  · change K^232 ≤ r*s
    apply lePow6 (n:=100) (by decide)
    rw [mul_pow]
    apply le_trans _ (Nat.mul_le_mul hr1.le hs1.le)
    rw [← pow_add,← pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left h.lo _)
    rw [← pow_mul]
  · change r*s ≤ K^236
    apply lePow6 (n:=100) (by decide)
    rw [mul_pow,← pow_mul]
    apply (Nat.mul_le_mul hr2 hs2).trans
    rw [← pow_add]
    exact (h.powHi (n:=147) (by decide)).trans (Nat.pow_le_pow_right hk (by decide))
  · change s ≤ K^119
    apply lePow6 (n:=100) (by decide)
    rw [← pow_mul]
    exact hs2.trans ((h.powHi (by decide)).trans (Nat.pow_le_pow_right hk (by decide)))
end Frame6

end
end CubicPhase
end


-- Module Choice6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}

set_option maxHeartbeats 2800000 in
def Selected6 (P H i K : ℕ) (f : Pair6 → Pack6) (σ : Choice i) : Prop :=
  ∀ b : Pair6, active6 P H i K b → Accept6 i K b (f b) ∧
    ∀ u : ℤ, ∃ a : Split i (loc6 i b u), σ _ = some a ∧ a.S = (f b).S ∧ a.Q = (f b).Q

set_option maxHeartbeats 2800000 in
theorem Accept6.small (h : Accept6 i K b p) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 26) :
    m.Coprime p.Q := h.sc.small.symm.of_dvd_left (Nat.dvd_factorial hm hm')

set_option maxHeartbeats 2800000 in
theorem Accept6.Spos (h : Accept6 i K b p) : 1 ≤ p.S :=
  Nat.pos_of_ne_zero fun he => h.pos (by simp [he])
set_option maxHeartbeats 2800000 in
theorem Accept6.stepPos (h : Accept6 i K b p) (hd : d ∈ indices D) (he : e ∈ indices D) :
    0 < step6 d e p := by
  have h1 := (index6 hd).1
  have h2 := (index6 he).1
  have h3 := h.Spos
  unfold step6
  positivity

set_option maxHeartbeats 2800000 in
theorem Accept6.split (h : Accept6 i K (line6 i x) p) :
    ∃ a : Split i x, a.S = p.S ∧ a.Q = p.Q :=
  ⟨⟨p.S,p.Q,h.pos,h.sc.sep,h.sc.hm,h.small,h.sc.v⟩,rfl,rfl⟩

namespace Frame6
variable (h : Frame6 P H K D i)
include h
set_option maxHeartbeats 2800000 in
theorem smallStep (hp : Accept6 i K b p) (hd : d ∈ indices D) (he : e ∈ indices D) :
    K*step6 d e p ≤ H := by
  apply le_trans _ h.lo
  calc
    _ ≤ K*(K*K^25*K*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (ifact6.trans h.large) (sa6 h.large hp.sc.size))
        ((index6 hd).2.trans h.smallD)) ((index6 he).2.trans h.smallD))
    _ = K^29 := by ring
    _ ≤ _ := Nat.pow_le_pow_right h.hk (by decide)

set_option maxHeartbeats 2800000 in
theorem select : ∃ (f : Pair6 → Pack6) (σ : Choice i), Selected6 P H i K f σ := by
  have ht : ∀ b, ∃ p, active6 P H i K b → Accept6 i K b p := by
    intro b
    by_cases ha : active6 P H i K b
    · obtain ⟨p,hp⟩ := h.pack ha
      exact ⟨p,fun _ => hp⟩
    · exact ⟨⟨0,0,0,0⟩,fun hh => False.elim (ha hh)⟩
  choose f hf using ht
  have hu : ∀ x : Pt, ∃ t : Option (Split i x), active6 P H i K (line6 i x) →
      ∃ a : Split i x, t = some a ∧ a.S = (f (line6 i x)).S ∧ a.Q = (f (line6 i x)).Q := by
    intro x
    by_cases ha : active6 P H i K (line6 i x)
    · obtain ⟨a,h1,h2⟩ := (hf _ ha).split
      exact ⟨some a,fun _ => ⟨a,rfl,h1,h2⟩⟩
    · exact ⟨none,fun h => False.elim (ha h)⟩
  choose σ hσ using hu
  refine ⟨f,σ,fun b hb => ⟨hf _ hb,?_⟩⟩
  intro u
  have ht := hσ (loc6 i b u)
  rw [line_loc6] at ht
  exact ht hb
end Frame6

set_option maxHeartbeats 2800000 in
theorem pointMult6 (hu : usePoint σ x) {a : Split i x} (hs : σ x = some a) :
    1 ≤ mult (F x) ∧ mult (F x) ≤ 26 := by
  simp only [usePoint,hs] at hu
  exact ⟨hu.1,hu.2.1⟩

end
end CubicPhase
end


-- Module Segment6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}
variable {L : Pair6 → ℕ} {z : Pair6 × ℤ} {y : ℤ}

set_option maxHeartbeats 2800000 in
def mark6 (i : ℕ) (L : Pair6 → ℕ) (x : Pt) : Pair6 × ℤ :=
  (line6 i x,x.2.1 % (L (line6 i x):ℤ))
set_option maxHeartbeats 2800000 in
def put6 (i : ℕ) (L : Pair6 → ℕ) (z : Pair6 × ℤ) (y : ℤ) :=
  loc6 i z.1 (z.2+(L z.1:ℤ)*y)
set_option maxHeartbeats 2800000 in
def width6 (H K : ℕ) (L : Pair6 → ℕ) (z : Pair6 × ℤ) : ℝ := 4*H/((K:ℝ)*L z.1)
set_option maxHeartbeats 2800000 in
def residue6 (L : Pair6 → ℕ) (z : Pair6 × ℤ) := 0 ≤ z.2 ∧ z.2 < (L z.1:ℤ)
set_option maxHeartbeats 2800000 in
def seg6 (H i : ℕ) (L : Pair6 → ℕ) (z : Pair6 × ℤ) :=
  ((B H).image fun x => x.2.1 / (L z.1:ℤ)).filter (fun y => put6 i L z y ∈ B H)

set_option maxHeartbeats 2800000 in
theorem markResidue6 (h : 0 < L (line6 i x)) : residue6 L (mark6 i L x) :=
  ⟨Int.emod_nonneg _ (by positivity : (L (line6 i x):ℤ) ≠ 0),
    Int.emod_lt_of_pos _ (by positivity : (0:ℤ) < L (line6 i x))⟩

set_option maxHeartbeats 2800000 in
@[simp] theorem put_line6 : line6 i (put6 i L z y) = z.1 := line_loc6 _ _ _
set_option maxHeartbeats 2800000 in
theorem put_mark6 (i : ℕ) (L : Pair6 → ℕ) (x : Pt) :
    put6 i L (mark6 i L x) (x.2.1 / (L (line6 i x):ℤ)) = x := by
  simp only [put6,mark6,Int.emod_add_mul_ediv,loc_line6]
set_option maxHeartbeats 2800000 in
theorem mark_put6 (h : residue6 L z) (i : ℕ) (y : ℤ) : mark6 i L (put6 i L z y) = z := by
  rw [mark6,put_line6]
  exact Prod.ext rfl ((Int.add_mul_emod_self_left ..).trans (Int.emod_eq_of_lt h.1 h.2))
set_option maxHeartbeats 2800000 in
theorem read_put6 (h : residue6 L z) (i : ℕ) (y : ℤ) : (put6 i L z y).2.1 / (L z.1:ℤ) = y := by
  change (z.2+(L z.1:ℤ)*y)/(L z.1:ℤ) = y
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt (h.1.trans_lt h.2)),
    Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]

set_option maxHeartbeats 2800000 in
theorem segIff6 (h : residue6 L z) : y ∈ seg6 H i L z ↔ put6 i L z y ∈ B H :=
  mem_filter.trans ⟨And.right,fun hh => ⟨mem_image.mpr ⟨_,hh,read_put6 h i y⟩,hh⟩⟩

set_option maxHeartbeats 2800000 in
theorem segRange6 (h : residue6 L z) (hne : (seg6 H i L z).Nonempty) :
    ∃ l t, seg6 H i L z = Icc l t := by
  let Y := seg6 H i L z
  let l := Y.min' hne
  let t := Y.max' hne
  refine ⟨l,t,Subset.antisymm (fun y hy => mem_Icc.mpr
    ⟨min'_le Y y hy, le_max' Y y hy⟩) ?_⟩
  intro y hy
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  have hl := inside.mp ((segIff6 h).mp (show l ∈ Y from min'_mem _ _))
  have ht := inside.mp ((segIff6 h).mp (show t ∈ Y from max'_mem _ _))
  apply (segIff6 h).mpr
  apply inside.mpr
  have hu : Monotone (fun y : ℤ => z.2 + (L z.1:ℤ)*y) :=
    fun _ _ he => add_le_add_right (mul_le_mul_of_nonneg_left he (Int.natCast_nonneg _)) _
  have ha : Monotone (fun y : ℤ => z.1.1 + (i:ℤ)*(z.2+(L z.1:ℤ)*y)) :=
    fun _ _ he => add_le_add_right (mul_le_mul_of_nonneg_left (hu he) (Int.natCast_nonneg _)) _
  exact ⟨⟨hl.1.1.trans (ha hy1),(ha hy2).trans ht.1.2⟩,
    ⟨hl.2.1.1.trans (hu hy1),(hu hy2).trans ht.2.1.2⟩,hl.2.2⟩

set_option maxHeartbeats 2800000 in
theorem Frame6.segCard (h : Frame6 P H K D i) (hz : residue6 L z)
    (hs : K*L z.1 ≤ H) : ((seg6 H i L z).card:ℝ) ≤ width6 H K L z := by
  have hk := h.hk
  have hL : 0 < L z.1 := by exact_mod_cast hz.1.trans_lt hz.2
  unfold width6
  rw [← Nat.cast_mul]
  apply extent6 _ (z.1.1 + (i:ℤ)*z.2) (Nat.mul_le_mul_right _ h.hs.le) hs (by positivity)
  intro y hy
  have hh := abs_le.mpr (inside.mp ((segIff6 hz).mp hy)).1
  rw [Nat.cast_mul,add_assoc,mul_assoc,← mul_add]
  exact hh

end
end CubicPhase
end


-- Module Classes6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}
variable {L : Pair6 → ℕ} {z : Pair6 × ℤ} {y : ℤ}

set_option maxHeartbeats 2800000 in
def delta6 (f : Pair6 → Pack6) (d e : ℕ) (b : Pair6) := step6 d e (f b)
set_option maxHeartbeats 2800000 in
def classes6 (P H i K : ℕ) (σ : Choice i) (L : Pair6 → ℕ) :=
  (((B H \ except6 H i K).filter (fun x => tag P H i x ∧ usePoint σ x))).image (mark6 i L)

set_option maxHeartbeats 2800000 in
theorem read6 (hz : z ∈ classes6 P H i K σ L) :
    active6 P H i K z.1 ∧ ∃ y, y ∈ seg6 H i L z ∧ usePoint σ (put6 i L z y) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hh,ht,hu⟩ := mem_filter.mp hx
  have hb := (mem_sdiff.mp hh).1
  refine ⟨miss6 hh ht, x.2.1/(L (line6 i x):ℤ),mem_filter.mpr ⟨mem_image.mpr ⟨x,hb,rfl⟩,?_⟩,?_⟩
  · rwa [put_mark6]
  · rwa [put_mark6]

set_option maxHeartbeats 2800000 in
theorem repr6 (sel : Selected6 P H i K f σ) (hd : d ∈ indices D) (he : e ∈ indices D)
    (hz : z ∈ classes6 P H i K σ (delta6 f d e)) : residue6 (delta6 f d e) z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hh,ht,_⟩ := mem_filter.mp hx
  exact markResidue6 ((sel _ (miss6 hh ht)).1.stepPos hd he)

set_option maxHeartbeats 2800000 in
theorem residueCount6 (Y : Finset (Pair6 × ℤ)) (b : Pair6) (h : ∀ z ∈ Y, residue6 L z) :
    ∑ z ∈ Y.filter (fun z => z.1 = b), width6 H K L z ≤ 4*H/(K:ℝ) := by
  let X := Y.filter (fun z => z.1 = b)
  have hinj : Set.InjOn (fun z : Pair6 × ℤ => z.2) X := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hs : X.image Prod.snd ⊆ Ico (0:ℤ) (L b:ℤ) := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hy,hb⟩ := mem_filter.mp hz
    rw [← hb]
    exact mem_Ico.mpr (h _ hy)
  have hc : X.card ≤ L b := by
    rw [← card_image_of_injOn hinj]
    apply (card_le_card hs).trans
    rw [Int.card_Ico,sub_zero,Int.toNat_natCast]
  calc
    _ = ∑ _z ∈ X, 4*H/((K:ℝ)*L b) := by
      apply sum_congr rfl
      intro z hz
      rw [width6,(mem_filter.mp hz).2]
    _ = (X.card:ℝ) * (4*H/((K:ℝ)*L b)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (L b:ℝ) * (4*H/((K:ℝ)*L b)) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hc) (by positivity)
    _ ≤ _ := by
      by_cases hl : L b = 0
      · rw [hl,Nat.cast_zero,zero_mul];positivity
      · rw [← div_div, mul_div_cancel₀ _ (by exact_mod_cast hl : (L b:ℝ) ≠ 0)]

set_option maxHeartbeats 2800000 in
theorem Frame6.sumWidth (h : Frame6 P H K D i) (sel : Selected6 P H i K f σ)
    (hd : d ∈ indices D) (he : e ∈ indices D) :
    ∑ z ∈ classes6 P H i K σ (delta6 f d e), width6 H K (delta6 f d e) z ≤ 216*P := by
  let Y := classes6 P H i K σ (delta6 f d e)
  have hf : ∀ z ∈ Y, z.1 ∈ meet6 H i := fun z hz => (read6 hz).1.1
  have hk : 0 < (K:ℝ) := by exact_mod_cast h.hk
  rw [← sum_fiberwise_of_maps_to hf]
  apply (sum_le_sum (fun b _ => residueCount6 (H:=H) (K:=K) Y b
    (fun _ hz => repr6 sel hd he hz))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h.meetCard (by positivity : (0:ℝ) ≤ 4*H/K)).trans
  have hph : (H:ℝ)^3 ≤ 2*P := by exact_mod_cast h.ph
  calc
    _ = 108*(H:ℝ)^3 := by field_simp;ring
    _ ≤ _ := by linarith only [hph]

end
end CubicPhase
end


-- Module Link6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}
variable {L : Pair6 → ℕ} {z : Pair6 × ℤ} {y : ℤ}

set_option maxHeartbeats 2800000 in
theorem Accept6.largePrime (hp : Accept6 i K b p) {q : ℕ} (hq : q ∣ p.Q) :
    ∀ u ∈ q.primeFactors, 5 < u := by
  intro u hu
  obtain ⟨hu',hud,_⟩ := Nat.mem_primeFactors.mp hu
  by_contra! ht
  have hc := hp.small u hu'.pos (ht.trans (by decide))
  exact hu'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl u) (dvd_trans hud hq))

set_option maxHeartbeats 2800000 in
theorem unit6 (sel : Selected6 P H i K f σ) (hz : z ∈ classes6 P H i K σ (delta6 f d e)) :
    IsUnit (mult (F (loc6 i z.1 z.2)) : ZMod (f z.1).Q) ∧
    IsUnit (V i (loc6 i z.1 z.2) : ZMod (f z.1).Q) := by
  obtain ⟨ha,y,_,hu⟩ := read6 hz
  obtain ⟨hp,hs⟩ := sel _ ha
  have hh := hs (z.2+(delta6 f d e z.1:ℤ)*y)
  obtain ⟨a,ha',_,_⟩ := hh
  obtain ⟨hl,ht⟩ := pointMult6 hu ha'
  have hc := along i (delta6 f d e z.1) z.1.1 z.1.2 z.2 y
  have he : mult (F (put6 i (delta6 f d e) z y)) = mult (F (loc6 i z.1 z.2)) :=
    (constants (S:=(f z.1).S) (d:=d) (e:=e) (dvd_refl _) hc.1 hc.2).1
  have hv : V i (loc6 i z.1 z.2) = (img6 i z.1).2 := by
    simpa only [line_loc6] using (lineV6 i (loc6 i z.1 z.2)).symm
  rw [hv,← he]
  exact ⟨(ZMod.isUnit_iff_coprime ..).mpr (hp.small _ hl ht),hp.sc.v⟩

set_option maxHeartbeats 2800000 in
theorem good6 (sel : Selected6 P H i K f σ) (hz : z ∈ classes6 P H i K σ L)
    (hy : y ∈ seg6 H i L z) :
    put6 i L z y ∈ B H ∧ tag P H i (put6 i L z y) ∧
    ∃ a : Split i (put6 i L z y), σ _ = some a ∧ a.S = (f z.1).S ∧ a.Q = (f z.1).Q := by
  have ha := (read6 hz).1
  refine ⟨(mem_filter.mp hy).2,(tagLine6 ..).mp ?_,(sel _ ha).2 _⟩
  rw [put_line6]; exact ha.2.1

set_option maxHeartbeats 2800000 in
theorem Frame6.less6 (h : Frame6 P H K D i) (hp : Accept6 i K b p) (hd : d ∈ indices D) :
    d < p.r :=
  (((index6 hd).2.trans h.smallD).trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)).trans_lt hp.hr

set_option maxHeartbeats 2800000 in
theorem stepSize6 (p : Pack6) (hd : d ∈ indices D) (he : e ∈ indices D) :
    step6 d e p ≤ amp6*p.S*D^2 := by
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ ifact6)
    (index6 hd).2) (index6 he).2

end
end CubicPhase
end


-- Module Make6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}
variable {L : Pair6 → ℕ} {z : Pair6 × ℤ} {y : ℤ}

structure Chart6 (P H i K D d e : ℕ) (σ : Choice i) (L : Pair6 → ℕ)
    (z : Pair6 × ℤ) (a : Strip) : Prop where
  fits : a.Fits σ P H K D d e (amp6:ℝ)
  wide : a.width H K = width6 H K L z
  dom : a.dom = seg6 H i L z
  coord : ∀ y, a.coord i y = put6 i L z y

set_option maxHeartbeats 2800000 in
def strip6 (d e : ℕ) (p : Pack6) (z : Pair6 × ℤ) (c q : ℕ) (l t : ℤ) : Strip :=
  ⟨z.1.1,z.1.2,z.2,step6 d e p,l,t,p.S,c,p.r,p.s,q⟩

set_option maxHeartbeats 2800000 in
theorem Frame6.make (h : Frame6 P H K D i) (sel : Selected6 P H i K f σ)
    (hd : d ∈ indices D) (he : e ∈ indices D)
    (hz : z ∈ classes6 P H i K σ (delta6 f d e)) :
    ∃ a : Strip, Chart6 P H i K D d e σ (delta6 f d e) z a := by
  obtain ⟨ha,y,hy,_⟩ := read6 hz
  have hr := repr6 sel hd he hz
  let p := f z.1
  have hp : Accept6 i K z.1 p := (sel _ ha).1
  obtain ⟨l,t,hdom⟩ := segRange6 hr ⟨y,hy⟩
  obtain ⟨c,q,heq,hc,h1,h2,hq,hcΛ,hΛ,hcsize,hqd⟩ :=
    factor6 hp.sc.sf hp.sc.sep hp.sc.small (index6 hd).1 (index6 he).1 hp.rp hp.sp
      (h.less6 hp hd) (h.less6 hp he) hp.hrs hp.hq
  have hpos : 1 ≤ c := Nat.pos_of_ne_zero fun he => hp.pos (by rw [heq,he];simp)
  have hm : p.S*c*(p.r*p.s)*q = p.S*p.Q := by rw [heq];ring
  have hlo : K^450 ≤ p.S*c*(p.r*p.s)*q := hm.symm ▸ hp.low
  have hhi : p.S*c*(p.r*p.s)*q ≤ amp6*K^483 := by
    rw [hm,← hp.sc.hm]
    exact h.mag_le ha.1
  have hc2 : c ≤ D^2 := by rw [sq];exact hcsize.trans (Nat.mul_le_mul (index6 hd).2 (index6 he).2)
  have hS : p.S ≤ amp6*K^24 := hp.sc.size.trans (Nat.mul_le_mul_right _ ifact6)
  have hL : 1 ≤ step6 d e p := hp.stepPos hd he
  have hI := h.segCard hr (h.smallStep hp hd he)
  rw [hdom] at hI
  have hu : IsUnit (mult (F (loc6 i z.1 z.2)) : ZMod p.Q) ∧
      IsUnit (V i (loc6 i z.1 z.2) : ZMod p.Q) := unit6 sel hz
  rw [heq] at hu
  refine ⟨strip6 d e p z c q l t,?_,rfl,hdom.symm,fun _ => rfl⟩
  refine ⟨?_,?_,hc,h1,h2,hq,hp.largePrime hqd,hcΛ,hΛ,dvd_refl _,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,hI,?_⟩ <;> dsimp only [strip6,Strip.base,Strip.coord,Strip.Q,Strip.dom]
  · rw [← heq];exact hp.pos
  · rw [← heq];exact hp.sc.sep
  · exact hu.1
  · exact hu.2
  · exact_mod_cast hp.Spos
  · exact_mod_cast hpos
  · exact_mod_cast hL
  · exact_mod_cast hS
  · exact_mod_cast hc2
  · exact_mod_cast stepSize6 p hd he
  · exact_mod_cast hlo
  · exact_mod_cast hhi
  · exact_mod_cast hp.lo
  · exact_mod_cast hp.hi
  · exact_mod_cast hp.hrs.le
  · exact_mod_cast hp.top
  · rw [← heq,← hdom]
    intro a hy'
    exact good6 sel hz hy'

end
end CubicPhase
end


-- Module Cover6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}
variable {L : Pair6 → ℕ} {z : Pair6 × ℤ} {y : ℤ}

variable {Y : Finset (Pair6 × ℤ)}
set_option maxHeartbeats 2800000 in
theorem sigmaInj6 (E : Fin Y.card ≃ ↥Y) (a : Fin Y.card → Strip)
    (ha : ∀ j, Chart6 P H i K D d e σ L (E j).val (a j)) (hr : ∀ z ∈ Y, residue6 L z) :
    Function.Injective (fun t : Σ _j : Fin Y.card, ℤ => (a t.1).coord i t.2) := by
  rintro ⟨j,y⟩ ⟨k,u⟩ he
  change (a j).coord i y = (a k).coord i u at he
  rw [(ha j).coord,(ha k).coord] at he
  have hj := hr _ (E j).property
  have hk := hr _ (E k).property
  have hm := congrArg (mark6 i L) he
  rw [mark_put6 hj,mark_put6 hk] at hm
  have heq : j = k := E.injective (Subtype.ext hm)
  subst k
  have hu := congrArg (fun x : Pt => x.2.1 / (L (E j).val.1:ℤ)) he
  rw [read_put6 hj,read_put6 hj] at hu
  rw [hu]

set_option maxHeartbeats 2800000 in
theorem sumChart6 (E : Fin Y.card ≃ ↥Y) (a : Fin Y.card → Strip)
    (ha : ∀ j, Chart6 P H i K D d e σ L (E j).val (a j)) :
    ∑ j, (a j).width H K = ∑ z ∈ Y, width6 H K L z := by
  calc
    _ = ∑ j, width6 H K L (E j).val := sum_congr rfl fun j _ => (ha j).wide
    _ = ∑ z : ↥Y, width6 H K L z.val := E.sum_comp (fun z => width6 H K L z.val)
    _ = _ := Y.sum_attach (width6 H K L)

set_option maxHeartbeats 2800000 in
theorem chartHit6 {a : Strip} (ha : Chart6 P H i K D d e σ L z a) (hz : z ∈ classes6 P H i K σ L)
    (hy : y ∈ a.dom) : a.coord i y ∈ B H \ except6 H i K := by
  rw [ha.dom] at hy
  rw [ha.coord]
  have hh := (mem_filter.mp hy).2
  refine mem_sdiff.mpr ⟨hh,fun hx => (read6 hz).1.2.2 ?_⟩
  have h0 := (mem_filter.mp hx).2
  rwa [put_line6] at h0

set_option maxHeartbeats 2800000 in
theorem chartCover6 (sel : Selected6 P H i K f σ) (hd : d ∈ indices D)
    (he : e ∈ indices D) (hY : Y = classes6 P H i K σ (delta6 f d e))
    (E : Fin Y.card ≃ ↥Y) (a : Fin Y.card → Strip)
    (ha : ∀ j, Chart6 P H i K D d e σ (delta6 f d e) (E j).val (a j))
    (hx : x ∈ B H \ except6 H i K) (ht : tag P H i x) (hu : usePoint σ x) :
    x ∈ (univ.sigma (fun j => (a j).dom)).image
      (fun t : Σ _j : Fin Y.card, ℤ => (a t.1).coord i t.2) := by
  let L := delta6 f d e
  have hz : mark6 i L x ∈ Y := by
    rw [hY]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,ht,hu⟩)
  have hr := repr6 sel hd he (show mark6 i L x ∈ classes6 P H i K σ L by rwa [← hY])
  obtain ⟨j,hj⟩ := E.surjective ⟨_,hz⟩
  have hval : (E j).val = mark6 i L x := congrArg Subtype.val hj
  let y := x.2.1 / (L (line6 i x):ℤ)
  have heq : put6 i L (E j).val y = x := by rw [hval];exact put_mark6 .. 
  refine mem_image.mpr ⟨⟨j,y⟩,mem_sigma.mpr ⟨mem_univ _,?_⟩,((ha j).coord y).trans heq⟩
  change y ∈ (a j).dom
  rw [(ha j).dom,hval,segIff6 hr]
  change put6 i L (mark6 i L x) y ∈ B H
  rw [← hval,heq]
  exact (mem_sdiff.mp hx).1

end
end CubicPhase
end


-- Module Except6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}

set_option maxHeartbeats 2800000 in
def cost6 (T : ℝ) := 6*2^160+12*T*total6^2
set_option maxHeartbeats 2800000 in
theorem cost6pos (ht : estimate6 scaleC T) : 0 ≤ cost6 T := by
  have : 0 < T := by linarith only [ht.1]
  unfold cost6;positivity

namespace Frame6
variable (h : Frame6 P H K D i)
include h
set_option maxHeartbeats 2800000 in
theorem shortCount :
    (((meet6 H i).filter fun b => mag6 i b < K^450).card:ℝ) ≤ 6*2^160*K^319 := by
  let X := (meet6 H i).filter (fun b => mag6 i b < K^450)
  have hk := h.hk
  have hf : ∀ b ∈ X, b.2 ∈ axis6 H :=
    fun b hb => ax6.mpr (h.coord_bounds (mem_filter.mp hb).1).2
  apply (per6 X Prod.snd _ (2*(K:ℝ)^150) hf ?_).trans
  · apply (mul_le_mul_of_nonneg_right (axisCount6 h.hH) (by positivity)).trans
    have hu : (H:ℝ) ≤ 2^160*K^169 := by
      exact_mod_cast h.high.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide : 160 ≤ 169)))
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3))
      (by positivity : (0:ℝ) ≤ 2*K^150)).trans
    exact le_of_eq (by ring)
  · intro v _
    let Y := X.filter fun b => b.2 = v
    have hinj : Set.InjOn (fun b : Pair6 => b.1) (↑Y : Set Pair6) := by
      intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [← card_image_of_injOn hinj]
    have hc := smallSlice (Y.image Prod.fst) (v:=v) (Int.natCast_nonneg i)
      (by positivity : 0 < (K:ℤ)^150) (by
        intro w hw
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
        obtain ⟨hb',hbv⟩ := mem_filter.mp hb
        rw [← hbv,← pow_mul,← Int.natCast_natAbs]
        exact_mod_cast (mem_filter.mp hb').2)
    exact_mod_cast hc

set_option maxHeartbeats 2800000 in
theorem rejects (ht : estimate6 scaleC T) :
    (((meet6 H i).filter (reject6 i K)).card:ℝ) ≤ cost6 T*K^319 := by
  let X := (meet6 H i).filter fun b => rich6 K (img6 i b)
  have hh : (X.card:ℝ) ≤ 12*T*K^319*total6*total6 := by
    have hinj : Function.Injective (img6 i) := indexInj (Int.natCast_nonneg i)
    rw [← card_image_of_injective X hinj]
    apply richBound6 _ scaleCpos ht h.hk
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨h.imgBox (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  let Z := (meet6 H i).filter fun b => mag6 i b < K^450
  have hs : (meet6 H i).filter (reject6 i K) ⊆ Z ∪ X := by
    intro b hb
    obtain ⟨hh,h1|h2⟩ := mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,h2⟩)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply (add_le_add h.shortCount hh).trans
  unfold cost6
  exact le_of_eq (by ring)

set_option maxHeartbeats 2800000 in
theorem excBound (ht : estimate6 scaleC T) :
    ((except6 H i K).card:ℝ)*K^2 ≤ 8*cost6 T*P := by
  let Y := (meet6 H i).filter (reject6 i K)
  have hk : 0 < (K:ℝ) := by exact_mod_cast h.hk
  have hf : ∀ x ∈ except6 H i K, line6 i x ∈ Y := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ h1,h2⟩
  have hg : ∀ b ∈ Y, (((except6 H i K).filter fun x => line6 i x = b).card:ℝ) ≤ 4*H/(K:ℝ) := by
    intro b _
    apply h.oneLine (b:=b)
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp h1).1,h2⟩
  have hc := (per6 _ _ _ _ hf hg).trans (mul_le_mul_of_nonneg_right (h.rejects ht) (by positivity))
  have hlo : (K:ℝ)^320 ≤ H^2 := by
    rw [show 320 = 160*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.lo) _
  have hp : (H:ℝ)^3 ≤ 2*P := by exact_mod_cast h.ph
  have hp' : (K:ℝ)^320*H ≤ 2*P := by
    apply (mul_le_mul_of_nonneg_right hlo (by positivity : (0:ℝ) ≤ H)).trans
    rwa [← pow_succ]
  have hpos := cost6pos ht
  apply (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ K^2)).trans
  calc
    _ = 4*cost6 T*(K^320*H) := by field_simp
    _ ≤ 4*cost6 T*(2*P) := mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by ring
end Frame6

end
end CubicPhase
end


-- Module Complete6
section
open Finset BoxImage CosRoute NormTest ZMod
open scoped Classical
namespace CubicPhase
noncomputable section
variable {P H K D i d e : ℕ} {b : Pair6} {x : Pt} {T : ℝ}
variable {p : Pack6} {f : Pair6 → Pack6} {σ : Choice i}

set_option maxHeartbeats 2800000 in
theorem Frame6.parts (h : Frame6 P H K D i) (ht : estimate6 scaleC T)
    (sel : Selected6 P H i K f σ) (hd : d ∈ indices D) (he : e ∈ indices D) :
    Partition (max 2500 (8*cost6 T)) (amp6:ℝ) P H K D d e σ := by
  let L := delta6 f d e
  let Y := classes6 P H i K σ L
  let E : Fin Y.card ≃ ↥Y := Y.equivFin.symm
  have hx : ∀ j, ∃ a : Strip, Chart6 P H i K D d e σ L (E j).val a :=
    fun j => h.make sel hd he (E j).property
  choose a ha using hx
  have hr : ∀ z ∈ Y, residue6 L z := fun _ hz => repr6 sel hd he hz
  refine ⟨except6 H i K,Y.card,a,filter_subset _ _,?_,fun j => (ha j).fits,?_,?_⟩
  · exact (h.excBound ht).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))
  · rw [sumChart6 E a ha]
    exact (h.sumWidth sel hd he).trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (216:ℝ) ≤ 2500) (le_max_left ..)) (Nat.cast_nonneg _))
  · refine ⟨(sigmaInj6 E a ha hr).injOn,?_,fun _ => chartCover6 sel hd he rfl E a ha⟩
    intro x hx'
    obtain ⟨⟨j,y⟩,hj,rfl⟩ := mem_image.mp hx'
    exact chartHit6 (ha j) (E j).property (mem_sigma.mp hj).2

set_option maxHeartbeats 2800000 in
theorem lineCount6 : LineCount := by
  obtain ⟨T,hT⟩ := loss_bounds scaleC scaleCpos
  have ha : (2:ℝ)^160 ≤ amp6 := by
    exact_mod_cast (show (2:ℕ)^160 ≤ amp6 by unfold amp6;decide)
  refine ⟨max 2500 (8*cost6 T),le_max_left ..,amp6,ha,amp6,?_⟩
  intro P H K D hL _ hP _ hlo hhi hd i hi
  have h : Frame6 P H K D i := ⟨hL,hP,hlo,hhi,hd,hi⟩
  obtain ⟨f,σ,sel⟩ := h.select
  exact ⟨σ,fun _ hd _ he => h.parts hT sel hd he⟩

set_option maxHeartbeats 2800000 in
theorem last6 (wb : BoxFourier.FourBound) : NormTest.Last := lineCount6.last wb
set_option maxHeartbeats 2800000 in
theorem step6_proof (wb : BoxFourier.FourBound) : OMA.R_mo_474015_R1_H2_R1_H2_R1.H2 := NormTest.step (last6 wb)
set_option maxHeartbeats 2800000 in
theorem solved6 (wb : BoxFourier.FourBound) : type_of% @OMA.S_mo_474015.main := NormTest.originalFromLast (last6 wb)
set_option maxHeartbeats 2800000 in
theorem density6 (wb : BoxFourier.FourBound) (r : ℝ) (hr : r < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ P : ℕ in Filter.atTop,
      r * P < ((MO474015.Dyadic.shell ε P).ncard : ℝ) * Real.log P :=
  NormTest.densityFromLast (last6 wb) r hr

open Polynomial in
set_option maxHeartbeats 2800000 in
theorem explicit6 (wb : BoxFourier.FourBound) :
    ∃ ε : ℝ, 0 < ε ∧
      {p : ℕ | p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ∧
        ∀ a : ZMod p, a ^ 3 = 2 → ε * (p : ℝ) < (a.val : ℝ)}.Infinite := solved6 wb


end
end CubicPhase
end


-- Half-trace proof: Slots
section
/- MO474015. An elementary half-trace construction. qtyan0721 with OpenAI Codex. -/
namespace HalfTrace
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

theorem independent {f : ι → K[X]} {w : ι → ℕ} (hw : Function.Injective w)
    (hf : ∀ i, ∃ g : K[X], g.eval 0 ≠ 0 ∧ f i = X^(w i)*g)
    (a : ι → K) (ha : a ≠ 0) : ∑ i, C (a i)*f i ≠ 0 := by
  classical
  have ne : (univ.filter fun i => a i ≠ 0).Nonempty := by
    by_contra h
    apply ha
    ext i
    by_contra hi
    apply h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,mi⟩ := exists_min_image _ w ne
  intro e
  have hh := congrArg (fun f : K[X] => f.coeff (w i)) e
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _)] at hh
  · obtain ⟨g,hg,he⟩ := hf i
    have ec : (X^(w i)*g).coeff (w i) = g.coeff 0 := by simpa using coeff_X_pow_mul g (w i) 0
    rw [he,ec] at hh
    exact (mul_ne_zero (mem_filter.mp hi).2 (show g.coeff 0 ≠ 0 by simpa [coeff_zero_eq_eval_zero] using hg)) hh
  · intro j _ hn
    by_cases h : a j = 0
    · simp [h]
    have lt := lt_of_le_of_ne (mi j (mem_filter.mpr ⟨mem_univ _,h⟩)) (fun e => hn (hw e.symm))
    obtain ⟨g,_,e⟩ := hf j
    rw [X_pow_dvd_iff.mp (show X ^ w j ∣ f j from ⟨_,e⟩) _ lt,mul_zero]

theorem kernel [Fintype K] {D M : ℕ} (r : ι → Fin D) (f : ι → K[X])
    (hd : ∀ i, (f i).natDegree < M) (hsize : D*M < Fintype.card ι) :
    ∃ a : ι → K, a ≠ 0 ∧ ∀ u : Fin D,
      (∑ i, if r i = u then C (a i)*f i else 0) = 0 := by
  classical
  let T (a : ι → K) (u : Fin D) := ∑ i, if r i = u then C (a i)*f i else 0
  let E (a : ι → K) (u : Fin D × Fin M) := (T a u.1).coeff u.2
  have card : Fintype.card (Fin D × Fin M → K) < Fintype.card (ι → K) := by
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card hsize
  obtain ⟨a,b,hab,e⟩ := Fintype.exists_ne_map_eq_of_card_lt E card
  refine ⟨a-b,sub_ne_zero.mpr hab,fun u => ?_⟩
  have eq : T a u = T b u := by
    ext n
    by_cases hn : n < M
    · exact congrFun e (u,⟨n,hn⟩)
    have z (c : ι → K) : (T c u).coeff n = 0 := by
      unfold T; rw [finsetSum_coeff]
      refine sum_eq_zero fun i _ => ?_
      split
      · rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((hd _).trans_le (by omega)),mul_zero]
      · simp
    rw [z,z]
  conv_rhs => rw [← sub_eq_zero.mpr eq]
  unfold T
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [sub_mul]

variable {p s D : ℕ}
abbrev Idx (p s D : ℕ) := Fin (D*s) × Fin (s+10) × Fin p
def wt (t : Idx p s D) := t.1.val + D*s*(p*t.2.1.val + (p-1-t.2.2.val))

theorem weight_inj (h : 0 < D*s) (hp : 0 < p) : Function.Injective (@wt p s D) := by
  intro x y hxy
  have unique {i j k l b : ℕ} (hb : 0 < b) (hi : i < b) (hj : j < b)
      (e : i + b*k = j + b*l) : i = j ∧ k = l := by
    have eq : k = l := by
      rcases lt_trichotomy k l with kl|kl|kl
      · have := Nat.mul_le_mul_left b (show k+1 ≤ l from kl)
        rw [Nat.mul_succ] at this
        omega
      · exact kl
      · have := Nat.mul_le_mul_left b (show l+1 ≤ k from kl)
        rw [Nat.mul_succ] at this
        omega
    subst l
    exact ⟨by omega,rfl⟩
  obtain ⟨e,hk⟩ := unique h x.1.isLt y.1.isLt hxy
  rw [add_comm,add_comm (p*_)] at hk
  obtain ⟨e1,e2⟩ := unique hp (show p-1-x.2.2.val < p by omega) (show p-1-y.2.2.val < p by omega) hk
  exact Prod.ext (Fin.ext e) (Prod.ext (Fin.ext e2) (Fin.ext (by omega)))

def pos (t : Idx p s D) (hD : 0 < D) : Fin D := ⟨t.1.val % D,Nat.mod_lt _ hD⟩

def basis (U V : K[X]) (t : Idx p s D) :=
  X^(t.1.val + D*D*t.2.1.val) * ((U^D)^t.2.2.val * (V^D)^(p-1-t.2.2.val))

def test (P V : K[X]) (t : Idx p s D) :=
  X^(D*(t.1.val / D) + t.2.1.val) * (P^t.2.2.val * V^(p-1-t.2.2.val))

theorem basis_ne {U L : K[X]} (hu : U.eval 0 ≠ 0) (hl : L.eval 0 ≠ 0)
    (hp : 0 < p) (hs : 0 < s) (hD : D = p*s) (a : Idx p s D → K) (ha : a ≠ 0) :
    ∑ i, C (a i) * basis U (X^s * L) i ≠ 0 := by
  apply independent (weight_inj (by rw [hD];positivity) hp) _ a ha
  intro i
  refine ⟨(U^D)^i.2.2.val * (L^D)^(p-1-i.2.2.val),by simp [hu,hl],?_⟩
  unfold basis wt
  rw [mul_pow (X^s),mul_pow ((X^s)^D),← pow_mul,← pow_mul]
  rw [show D*s*(p*i.2.1.val+(p-1-i.2.2.val)) =
      D*D*i.2.1.val+s*D*(p-1-i.2.2.val) by generalize i.2.1.val = b;generalize i.2.2.val = k;rw [hD]; ring,
      ← add_assoc,pow_add X (_+_)]
  ring
end
end HalfTrace
end

-- Half-trace proof: Size
section
namespace HalfTrace
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {p s D : ℕ} {U V : K[X]}

theorem deg {k l i : ℕ} (h : k+l ≤ p) (hu : U.natDegree ≤ 5*s) (hv : V.natDegree ≤ 5*s) :
    (X^i*(U^k * V^l)).natDegree ≤ i + 5*(p*s) := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  refine Nat.add_le_add_left ?_ _
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)).trans
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem get [Fintype K] (hp : 225 < p) (hs : 0 < s) (hd : D = p*s) (hD : 0 < D)
    (hu : U.natDegree ≤ 5*s) (hv : V.natDegree ≤ 5*s) :
    ∃ a : Idx p s D → K, a ≠ 0 ∧ ∀ u : Fin D,
      (∑ i, if pos i hD = u then C (a i)*test U V i else 0) = 0 := by
  apply kernel (M:=D*s+(s+10)+5*D)
  · intro t
    have ht : D*(t.1.val/D) ≤ D*s := (Nat.mul_div_le _ _).trans t.1.isLt.le
    apply (deg (k:=t.2.2.val) (l:=p-1-t.2.2.val) (p:=p) (by omega) hu hv).trans_lt
    rw [← hd]
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt ht t.2.1.isLt) _
  · simp only [Idx,Fintype.card_prod,Fintype.card_fin]
    have le : s+10 < 5*D := by nlinarith
    calc
      _ < D*(D*s+5*D+5*D) := Nat.mul_lt_mul_of_pos_left (by omega) hD
      _ = _ := by rw [hd];ring

theorem bound (hs : 0 < s) (hd : D = p*s) (hD : 0 < D)
    (hu : U.natDegree ≤ 5*s) (hv : V.natDegree ≤ 5*s) (a : Idx p s D → K) :
    (∑ i, C (a i)*basis U V i).natDegree ≤ D*(D*s+16*D) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have du : (U^D).natDegree ≤ 5*(D*s) := by rw [natDegree_pow]; nlinarith
  have dv : (V^D).natDegree ≤ 5*(D*s) := by rw [natDegree_pow]; nlinarith
  apply (deg (k:=i.2.2.val) (l:=p-1-i.2.2.val) (p:=p) (by omega) du dv).trans
  have h1 := i.1.isLt.le
  have h2 := Nat.mul_le_mul_left (D*D) i.2.1.isLt.le
  have hp : 0 < p := by
    by_contra! h
    have hp0 : p = 0 := by omega
    rw [hp0,zero_mul] at hd
    omega
  have h3 : D*s ≤ D*D := Nat.mul_le_mul_left _ (by nlinarith)
  apply (Nat.add_le_add_right (Nat.add_le_add h1 h2) (5*(p*(D*s)))).trans
  nlinarith [congrArg (fun z => D*z) hd]
end
end HalfTrace
end

-- Half-trace proof: TrPoly
section
namespace HalfTrace
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

def tr (p m : ℕ) (x : K) := ∑ i ∈ range m, x^(p^i)
def num (p m : ℕ) (N G : K[X]) :=
  ∑ i ∈ range (m+1), N^(p^i)*G^(p^m-p^i)

theorem num_degree {N G : K[X]} (m : ℕ) (hn : N.natDegree ≤ 5) (hg : G.natDegree ≤ 5) :
    (num p m N G).natDegree ≤ 5*p^m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le : p^i ≤ p^m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.le_of_lt_succ (mem_range.mp hi))
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hn) (Nat.mul_le_mul_left _ hg)).trans
  omega

theorem num_zero {N G : K[X]} (m : ℕ) (hn : N.eval 0 ≠ 0) (hg : G.eval 0 = 0) :
    (num p m N G).eval 0 ≠ 0 := by
  unfold num
  rw [eval_finsetSum,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · simp [hn]
  · intro i hi h
    have lt : p^i < p^m := pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt
      (by simp at hi; omega)
    simp [hg,zero_pow (Nat.sub_pos_of_lt lt).ne']

theorem num_eval (N G : K[X]) (m : ℕ) {x : K} (hg : G.eval x ≠ 0) :
    (num p m N G).eval x = tr p (m+1) (N.eval x/G.eval x) * (G.eval x)^(p^m) := by
  unfold num tr
  rw [eval_finsetSum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have le : p^i ≤ p^m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [eval_mul,eval_pow,eval_pow,div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hg),
      mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem halves [CharP K p] (n : ℕ) (x : K) :
    tr p (n+n) x = tr p n x + (tr p n x)^(p^n) := by
  unfold tr
  rw [sum_range_add,sum_pow_char_pow]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add,mul_comm (p^n),pow_mul]
end
end HalfTrace
end

-- Half-trace proof: Fibre
section
namespace HalfTrace
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {p s D : ℕ} {U P V : K[X]}

theorem replace_zero (hD : 0 < D) (a : Idx p s D → K)
    (ha : ∀ u : Fin D, (∑ i, if pos i hD = u then C (a i)*test P V i else 0)=0) (x : K) :
    (∑ i, C (a i)*(X^(pos i hD).val * C ((test P V i).eval x))) = 0 := by
  have e : (∑ u : Fin D, X^u.val *
      C (eval x (∑ i, if pos i hD = u then C (a i)*test P V i else 0))) = 0 := by simp [ha]
  simp only [eval_finsetSum,apply_ite (eval x),eval_zero,eval_mul,eval_C,map_sum,
    apply_ite (C : K →+* K[X]),map_zero,map_mul,mul_sum,mul_ite,mul_zero] at e
  rw [sum_comm] at e
  simp only [sum_ite_eq,mem_univ,ite_true] at e
  apply Eq.trans _ e
  exact sum_congr rfl fun i _ => by ring

theorem vanish [Fact p.Prime] [CharP K p] (hD : 0 < D) (m : ℕ) (hm : D=p^m)
    (a : Idx p s D → K) (ha : ∀ u : Fin D,
      (∑ i, if pos i hD = u then C (a i)*test P V i else 0)=0)
    (x : K) (hq : x^(D*D)=x) (r : K)
    (hu : (U.eval x)^D = r * P.eval x) (hv : (V.eval x)^D = r * V.eval x) :
    (X-C x)^D ∣ ∑ i, C (a i)*basis U V i := by
  let I : Ideal K[X] := Ideal.span {(X-C x)^D}
  let φ := Ideal.Quotient.mk I
  have h (f : K[X]) : φ (f^D) = φ (C ((f.eval x)^D)) := by
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton, map_pow,hm,← sub_pow_char_pow]
    exact pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval _
  have hh (t : Idx p s D) :
      φ (basis U V t) = φ (C (r^(p-1)) * (X^(pos t hD).val * C ((test P V t).eval x))) := by
    have ex : t.1.val + D*D*t.2.1.val =
        (pos t hD).val + D*(t.1.val/D) + D*D*t.2.1.val := by
      rw [pos,Nat.mod_add_div]
    have hp : t.2.2.val + (p-1-t.2.2.val) = p-1 := by omega
    have z : (x^D)^D = x := by rw [← pow_mul,hq]
    have re : r^(p-1) = r^t.2.2.val*r^(p-1-t.2.2.val) := by rw [← pow_add,hp]
    unfold basis
    rw [ex,pow_add,pow_add,pow_mul X D,pow_mul X (D*D),pow_mul X D D]
    simp only [test,eval_mul,eval_pow,eval_X,pow_add x,pow_mul x D (t.1.val/D)]
    rw [map_mul,map_mul,map_mul,map_pow φ (X^D),map_pow φ ((X^D)^D),map_pow φ (X^D),
        map_mul φ ((U^D)^_),map_pow φ (U^D),map_pow φ (V^D),h X,h U,h V,eval_X,hu,hv,re]
    simp only [← map_pow φ (C (x^D)),← map_pow C (x^D) D,z]
    simp only [map_mul,map_pow,mul_pow]
    ring
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change φ _ = 0
  rw [map_sum]
  simp_rw [map_mul φ, hh]
  have hr := congrArg φ (replace_zero hD a ha x)
  rw [map_sum,map_zero] at hr
  rw [← mul_zero (φ (C (r^(p-1)))),← hr,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul]
  ring

theorem count {A : K[X]} (hne : A ≠ 0) (S : Finset K)
    (hh : ∀ x ∈ S, (X-C x)^D ∣ A) : S.card*D ≤ A.natDegree := by
  have hd : (∏ x ∈ S, (X-C x)^D) ∣ A := by
    apply Finset.prod_dvd_of_coprime _ hh
    intro x _ y _ hxy
    exact (pairwise_coprime_X_sub_C (Function.injective_id (α:=K)) hxy).pow
  have le := natDegree_le_of_dvd hd hne
  rw [natDegree_prod] at le
  · simpa [natDegree_pow] using le
  · exact fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
end
end HalfTrace
end

-- Half-trace proof: Step
section
namespace HalfTrace
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
set_option maxHeartbeats 1200000 in
theorem stepanov (hp : 225 < p) (m : ℕ)
    (hq : Fintype.card K = p^(m+1)*p^(m+1)) (N L : K[X])
    (hn : N.natDegree ≤ 5) (hl : L.natDegree ≤ 3) (hnz : N.eval 0 ≠ 0) (hlz : L.eval 0 ≠ 0)
    (c : K) (S : Finset K) (hS : ∀ x ∈ S,
        (X*L).eval x ≠ 0 ∧ tr p ((m+1)+(m+1)) (N.eval x/(X*L).eval x) = c) :
    S.card ≤ p^(m+1)*p^m + 16*p^(m+1) := by
  let D := p^(m+1)
  let s := p^m
  have hD : 0 < D := by unfold D; positivity
  have hs : 0 < s := by unfold s; positivity
  have hd : D = p*s := by unfold D s; rw [pow_succ']
  let G := X*L
  let U := num p m N G
  let V := G^s
  let P := C c*V - U
  have dg : G.natDegree ≤ 5 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have du : U.natDegree ≤ 5*s := num_degree _ hn dg
  have dv : V.natDegree ≤ 5*s := by unfold V; rw [natDegree_pow];nlinarith
  have dp : P.natDegree ≤ 5*s := natDegree_sub_le _ _ |>.trans
    (max_le (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact dv)) du)
  obtain ⟨a,hne,ha⟩ := get hp hs hd hD dp dv
  have nz : ∑ i, C (a i)*basis U V i ≠ 0 := by
    have u : U.eval 0 ≠ 0 := num_zero _ hnz (by simp [G])
    have l : (L^s).eval 0 ≠ 0 := by simp [hlz]
    have v : V = X^s * L^s := mul_pow _ _ _
    rw [v]
    exact basis_ne u l (by omega) hs hd _ hne
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [mul_comm D S.card]
  apply (count nz S _).trans (bound hs hd hD du dv a)
  intro x hx
  have eq : x^(D*D) = x := by rw [show D*D = Fintype.card K from hq.symm];exact FiniteField.pow_card x
  obtain ⟨hg,hx'⟩ := hS x hx
  let y := tr p (m+1) (N.eval x/G.eval x)
  let v := V.eval x
  have uv : U.eval x = y*v := by
    unfold v V
    rw [eval_pow]
    exact num_eval N G m hg
  have e : y+y^D=c := (halves _ _).symm.trans hx'
  have e' : v^D = v^(D-1)*v := by rw [← pow_succ,Nat.sub_add_cancel hD]
  apply vanish hD (m+1) rfl a ha x eq (v^(D-1)) _ e'
  unfold P
  rw [eval_sub,eval_mul,eval_C,uv,mul_pow,e',← e]
  change _ = _ * ((_+_)*v-_)
  ring
end
end HalfTrace
end

-- Half-trace proof: Deficit
section
namespace HalfTrace
open CubicTone Finset
variable {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ} {ι : Type}

theorem error_sum (hc : ToneOK χ) (S : Finset ι) (g : ι → ZMod p) (R : ℕ)
    (h : ∀ t : ZMod p, (S.filter fun x => g x = t).card ≤ R) :
    ‖∑ x ∈ S, χ (g x)‖ ≤ (p:ℝ)*R-S.card := by
  have z : ∑ t, χ t = 0 := by simpa using hc.cancel one_ne_zero
  let T (t : ZMod p) := S.filter fun x => g x = t
  have hs : ∑ x ∈ S, χ (g x) = ∑ t, ((T t).card:ℂ)*χ t := by
    rw [← sum_fiberwise' S g χ]
    simp [T]
  have ht : ∑ t, ((T t).card:ℝ) = S.card := by
    simpa [T] using sum_fiberwise S g (fun _ => (1:ℝ))
  have he : ∑ x ∈ S, χ (g x) = ∑ t, (((T t).card:ℂ)-R)*χ t := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib,← mul_sum,z,mul_zero,sub_zero,hs]
  rw [he]
  apply (norm_sum_le _ _).trans
  have hn (t : ZMod p) : ‖(((T t).card:ℂ)-R)*χ t‖ = (R:ℝ)-(T t).card := by
    rw [norm_mul,hc.norm,mul_one, norm_sub_rev,
      ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (h t)))]
  simp only [hn,sum_sub_distrib,ht,sum_const,card_univ,ZMod.card,nsmul_eq_mul,le_refl]
end HalfTrace
end

-- Half-trace proof: Growth
section
namespace HalfTrace
open Polynomial CubicTone Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p]
variable {χ : ZMod p → ℂ}

theorem growth (hp : 225 < p) (hc : ToneOK χ) (m : ℕ)
    (hq : Fintype.card K = p^(m+1)*p^(m+1)) (N L : K[X])
    (hn : N.natDegree ≤ 5) (hl : L.natDegree ≤ 3) (hnz : N.eval 0 ≠ 0) (hlz : L.eval 0 ≠ 0) :
    ‖∑ x : K, if (X*L).eval x = 0 then 0 else
      χ (Algebra.trace (ZMod p) K (N.eval x/(X*L).eval x))‖ ≤
       (16*(p:ℝ)+4)*(p:ℝ)^(m+1) := by
  classical
  let G := X*L
  let S := univ.filter fun x => ¬ G.eval x = 0
  let g (x : K) := Algebra.trace (ZMod p) K (N.eval x/G.eval x)
  have hr : Module.finrank (ZMod p) K = (m+1)+(m+1) := by
    apply Nat.pow_right_injective (a:=p) (by omega)
    dsimp only
    rw [FiniteField.pow_finrank_eq_card,hq,pow_add p (m+1) (m+1)]
  have le (t : ZMod p) : (S.filter fun x => g x=t).card ≤ p^(m+1)*p^m+16*p^(m+1) := by
    apply stepanov hp m hq N L hn hl hnz hlz (algebraMap (ZMod p) K t)
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    refine ⟨(mem_filter.mp h).2,?_⟩
    rw [← e]
    unfold g tr
    rw [FiniteField.algebraMap_trace_eq_sum_pow,hr,Nat.card_zmod]
  have hS : Fintype.card K ≤ 4+S.card := by
    have hG : G ≠ 0 := mul_ne_zero X_ne_zero (fun e => hlz (by rw [e,eval_zero]))
    have e : (univ.filter fun x => G.eval x = 0).card ≤ 4 := by
      apply le_trans (b:=G.natDegree)
      · simpa using (count (D:=1) hG (univ.filter fun x => G.eval x = 0)
           fun x hx => by rw [pow_one];exact dvd_iff_isRoot.mpr (mem_filter.mp hx).2)
      exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
    have := card_filter_add_card_filter_not (s:=univ) (fun x => G.eval x = 0)
    rw [card_univ] at this
    unfold S
    omega
  have e : (∑ x : K, if (X*L).eval x = 0 then 0 else χ (g x)) = ∑ x ∈ S, χ (g x) := by
    simp only [S,G,sum_filter,ite_not]
  rw [e]
  apply (error_sum hc S g _ le).trans
  rw [hq] at hS
  have hr' : (p:ℝ)^(m+1)*p^(m+1) ≤ 4+S.card := by exact_mod_cast hS
  have hb : (1:ℝ) ≤ (p:ℝ)^(m+1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  push_cast
  rw [pow_succ] at hr' hb ⊢
  linarith
end
end HalfTrace
end

-- Half-trace proof: Spectral
section
/- Recover the sharp square root from bounds with an arbitrary constant on
   just the even extensions. The filter is a finite difference operator. -/
namespace HalfTrace
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι]

theorem separate (u : ι → ℂ) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (h : ∀ n : ℕ, ‖∑ i, u i^(n+1)‖ ≤ B*R^(n+1)) (j : ι) : ‖u j‖ ≤ R := by
  classical
  have filt (S : Finset ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖∑ i, u i^(n+1)*(∏ z ∈ S, (u i-z))‖ ≤ C*R^(n+1) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨B,hB,by simpa using h⟩
    | @insert z S hz ih =>
      obtain ⟨C,hc,H⟩ := ih
      refine ⟨C*R+‖z‖*C,by positivity,fun n => ?_⟩
      simp_rw [prod_insert hz]
      have e (i : ι) : u i^(n+1)*((u i-z)*∏ t ∈ S, (u i-t)) =
          u i^(n+1+1)*(∏ t ∈ S, (u i-t)) - z*(u i^(n+1)*(∏ t ∈ S, (u i-t))) := by ring
      simp_rw [e]
      rw [sum_sub_distrib,← mul_sum]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact (add_le_add (H (n+1)) (mul_le_mul_of_nonneg_left (H n) (norm_nonneg z))).trans_eq (by ring)
  let S := (univ.image u).erase (u j)
  let F := ∏ z ∈ S, (u j-z)
  let T := univ.filter fun i => u i = u j
  have hf : F ≠ 0 := prod_ne_zero_iff.mpr fun _ hz => sub_ne_zero.mpr (mem_erase.mp hz).1.symm
  have ht : 0 < T.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨C,hc,he⟩ := filt S
  have aux (n : ℕ) : ((T.card:ℝ)*‖F‖)*‖u j‖^(n+1) ≤ C*R^(n+1) := by
    specialize he n
    rw [← sum_subset (show T ⊆ univ from subset_univ T) (by
      intro i _ hi
      have hi' : u i ≠ u j := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [prod_eq_zero (show u i ∈ S from mem_erase.mpr ⟨hi',mem_image_of_mem _ (mem_univ _)⟩)
        (by rw [sub_self]),mul_zero])] at he
    have eq : (∑ i ∈ T, u i^(n+1)*∏ z ∈ S, (u i-z)) = (T.card:ℂ)*(u j^(n+1)*F) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [eq,norm_mul,norm_mul,norm_pow,Complex.norm_natCast] at he
    exact le_trans (le_of_eq (by ring)) he
  by_contra! hlt
  have hr := (one_lt_div hR).mpr hlt
  have hp : 0 < (T.card:ℝ)*‖F‖ := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/((T.card:ℝ)*‖F‖)) hr
  have hn' := hn.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ n))
  rw [div_lt_iff₀ hp,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm _ ((T.card:ℝ)*‖F‖)] at hn'
  exact hn'.not_ge (aux n)

theorem spectral (u : ι → ℂ) (p : ℕ) (hp : 0 < p) (hn : Fintype.card ι ≤ 15)
    (h : ∀ n : ℕ, ‖∑ i, u i^((n+1)+(n+1))‖ ≤ (16*(p:ℝ)+4)*p^(n+1)) :
    ‖∑ i, u i‖ ≤ 15 * √(p:ℝ) := by
  have hc : ∀ n : ℕ, ‖∑ i, (u i^2)^(n+1)‖ ≤ (16*(p:ℝ)+4)*p^(n+1) := by
    simpa only [← pow_mul,two_mul] using h
  apply (norm_sum_le_of_le _ (n:=fun _ => √(p:ℝ)) ?_).trans
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  · intro i _
    have e := separate _ (by positivity) (by positivity) hc i
    rw [norm_pow] at e
    exact Real.le_sqrt_of_sq_le e
end
end HalfTrace
end

-- Half-trace proof: Rec
section
namespace HalfTrace
open Polynomial Finset Real
noncomputable section
def Newton (P : ℂ[X]) (S : ℕ → ℂ) :=
  ∀ n : ℕ, (n:ℂ)*P.coeff n = ∑ i ∈ range n, P.coeff (n-1-i)*S i

theorem peel {P Q : ℂ[X]} {S : ℕ → ℂ} (u : ℂ)
    (h : Newton P S) (e : P = Q-C u*Q*X) :
    Newton Q (fun i => S i + u^(i+1)) := by
  have cf (n : ℕ) : P.coeff (n+1) = Q.coeff (n+1)-u*Q.coeff n := by
    rw [e,coeff_sub,coeff_mul_X,coeff_C_mul]
  have cz : P.coeff 0 = Q.coeff 0 := by rw [e,coeff_sub,coeff_mul_X_zero,sub_zero]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have t := h (n+1)
    rw [Nat.add_sub_cancel,cf,Finset.sum_range_succ,Nat.sub_self,cz,Nat.cast_add,Nat.cast_one] at t
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Finset.sum_range_succ',Nat.sub_zero]
    simp only [Nat.zero_add,pow_one]
    have aux : (∑ i ∈ range n, P.coeff (n-i)*S i) + Q.coeff 0*S n +
        u * (∑ i ∈ range n, Q.coeff (n-1-i)*(S i+u^(i+1))) =
        Q.coeff n * S 0 + ∑ i ∈ range n, Q.coeff (n-(i+1))*(S (i+1)+u^(i+1+1)) := by
      have part : (∑ i ∈ range n, P.coeff (n-i)*S i) + Q.coeff 0*S n +
          u*(∑ i ∈ range n, Q.coeff (n-1-i)*S i) = ∑ i ∈ range (n+1), Q.coeff (n-i)*S i := by
        rw [Finset.sum_range_succ,Nat.sub_self,mul_sum,add_right_comm,← sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show n-i=n-1-i+1 by omega,cf]
        ring
      simp_rw [mul_add,sum_add_distrib]
      rw [mul_add,← add_assoc,part,Finset.sum_range_succ',Nat.sub_zero,add_comm _ (Q.coeff n * S 0),add_assoc]
      congr 1
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [show n-(i+1)=n-1-i by omega]; ring
    rw [← t,← ih] at aux
    linear_combination aux

theorem split_one {P : ℂ[X]} (hz : P.coeff 0 = 1) (hd : P.natDegree ≠ 0) :
    ∃ u : ℂ, ∃ Q : ℂ[X], Q.coeff 0 = 1 ∧ Q.natDegree + 1 = P.natDegree ∧ P = Q-C u*Q*X := by
  have hp : P ≠ 0 := by intro h;simpa [h] using hz
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (fun e => hd (by simpa [natDegree,e]))
  have hn : x ≠ 0 := by
    intro e
    subst x
    rw [coeff_zero_eq_eval_zero] at hz
    exact one_ne_zero (hz.symm.trans hx)
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr hx
  have hT : T ≠ 0 := fun e => hp (by rw [ht,e,mul_zero])
  refine ⟨x⁻¹,C (-x)*T,?_,?_,?_⟩
  · simpa [ht,coeff_mul,coeff_zero_eq_eval_zero] using hz
  · rw [ht,natDegree_mul (X_sub_C_ne_zero _) hT,natDegree_X_sub_C,
      natDegree_mul (C_ne_zero.mpr (neg_ne_zero.mpr hn)) hT,natDegree_C,zero_add,add_comm]
  · rw [ht,map_neg,← mul_assoc, mul_neg, ← map_mul, inv_mul_cancel₀ hn,map_one]
    ring

theorem eig {P : ℂ[X]} {S : ℕ → ℂ} (hz : P.coeff 0 = 1) (h : Newton P S) :
    ∃ u : Fin P.natDegree → ℂ, ∀ n, ∑ i, u i^(n+1) = -S n := by
  generalize hd : P.natDegree = d
  induction d generalizing P S with
  | zero =>
    have he : P = 1 := by rw [eq_C_of_natDegree_eq_zero hd,hz,map_one]
    subst P
    refine ⟨fun _ => 0, fun n => ?_⟩
    specialize h (n+1)
    rw [Nat.add_sub_cancel,Finset.sum_range_succ,Nat.sub_self] at h
    have z : (∑ i ∈ range n, (1:ℂ[X]).coeff (n-i)*S i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.mp hi
      simp [coeff_one,show n-i ≠ 0 by omega,show 0 ≠ n-i by omega]
    rw [z] at h
    simp at h
    simp [← h,coeff_one]
  | succ d ih =>
    obtain ⟨u,Q,hQ,e,f⟩ := split_one hz (by omega)
    obtain ⟨v,hv⟩ := ih hQ (peel u h f) (by omega)
    refine ⟨Fin.cons u v,fun n => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hv]
    ring
end
end HalfTrace
end

-- Half-trace proof: Marks
section
namespace HalfTrace
open Finset Polynomial
open scoped Classical
noncomputable section
variable (K : Type) [Field K] [Fintype K]

def box (n : ℕ) : Finset K[X] :=
  (show {P : K[X] | P.natDegree ≤ n}.Finite by
    let e := fun P : K[X] => fun i : Fin (n+1) => P.coeff i.val
    apply Set.Finite.of_injOn (f:=e) (Set.mapsTo_univ _ _) _ (Set.toFinite _)
    intro P hp Q hq he
    change P.natDegree ≤ n at hp
    change Q.natDegree ≤ n at hq
    ext j
    by_cases hj : j ≤ n
    · exact congrFun he ⟨j,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]).toFinset

def monos (n : ℕ) := (box K n).filter fun P => P.Monic ∧ P.natDegree=n
def primes (n : ℕ) := (box K n).filter fun P => P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n
variable {K}
@[simp] theorem mem_monos {n : ℕ} {P : K[X]} : P ∈ monos K n ↔ P.Monic ∧ P.natDegree=n := by
  simp only [monos,mem_filter,box,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  exact and_iff_right_of_imp fun h => h.2.le
theorem mem_primes {n : ℕ} (hn : 0 < n) {P : K[X]} :
    P ∈ primes K n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n := by
  simp only [primes,mem_filter,box,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  exact and_iff_right_of_imp fun h => Nat.le_of_dvd hn h.2.2

def power (i : ℕ) (P : K[X]) := P^((i+1)/P.natDegree)
theorem power_spec {i : ℕ} {P : K[X]} (hp : P ∈ primes K (i+1)) :
    (power i P).Monic ∧ (power i P).natDegree = i+1 := by
  obtain ⟨hm,_,hd⟩ := (mem_primes (by omega)).mp hp
  exact ⟨hm.pow _,by rw [power,natDegree_pow,Nat.div_mul_cancel hd]⟩

def mark (F : K[X]) (i : ℕ) (Q : K[X]) := if power i Q ∣ F then Q.natDegree else 0

theorem inc {P G : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (i : ℕ) (Q : K[X]) (hq : Q ∈ primes K (i+1)) :
    mark (P*G) i Q = mark G i Q +
      if Q=P ∧ i+1=(multiplicity P G+1)*P.natDegree ∧ G ≠ 0 then P.natDegree else 0 := by
  obtain ⟨qm,qi,qd⟩ := (mem_primes (by omega)).mp hq
  by_cases e : Q=P
  · subst Q
    by_cases hG : G=0
    · simp [hG,mark]
    have fm := finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hi) hm hG
    obtain ⟨k,hk⟩ := qd
    have hpos : k ≠ 0 := by intro h;rw [h,mul_zero] at hk;omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have e : power i P = P*P^l := by
      rw [power,hk,Nat.mul_div_cancel_left _ hi.natDegree_pos,pow_succ']
    have eq : i+1=(multiplicity P G+1)*P.natDegree ↔ l=multiplicity P G := by
      rw [hk,mul_comm (multiplicity P G+1),Nat.mul_right_inj hi.natDegree_pos.ne',Nat.succ_inj]
    unfold mark
    rw [e,mul_dvd_mul_iff_left hi.ne_zero,← pow_succ',fm.pow_dvd_iff_le_multiplicity,
      fm.pow_dvd_iff_le_multiplicity]
    simp [eq,hG]
    split_ifs <;> omega
  · have cp : IsCoprime Q P := by
      rcases qi.isCoprime_or_dvd P with h|h
      · exact h
      exact False.elim (e (eq_of_monic_of_associated qm hm ((qi.dvd_irreducible_iff_associated hi).mp h)))
    have eq : power i Q ∣ P*G ↔ power i Q ∣ G :=
      ⟨(cp.pow_left).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h P⟩
    simp only [mark,eq,e,false_and,if_false,add_zero]

theorem marked (n : ℕ) (F : K[X]) (hf : F.Monic) (hb : F.natDegree ≤ n) :
    (∑ i ∈ range n, ∑ P ∈ primes K (i+1), mark F i P) = F.natDegree := by
  induction F using WellFounded.induction (measure (fun p : K[X] => p.natDegree)).wf with
  | h F ih =>
    by_cases hz : F.natDegree = 0
    · rw [hz]
      refine sum_eq_zero fun i _ => sum_eq_zero fun Q hq => if_neg fun e => ?_
      have := natDegree_le_of_dvd e hf.ne_zero
      rw [(power_spec hq).2] at this
      omega
    obtain ⟨P,hm,hi,G,rfl⟩ := exists_monic_irreducible_factor F (not_isUnit_of_natDegree_pos F (by omega))
    have hg := hm.of_mul_monic_left hf
    have hp := hi.natDegree_pos
    rw [natDegree_mul hm.ne_zero hg.ne_zero] at hb ⊢
    have hg' := ih G (show G.natDegree < (P*G).natDegree by rw [natDegree_mul hm.ne_zero hg.ne_zero];omega) hg (by omega)
    let k := (multiplicity P G + 1)*P.natDegree
    have hk : k ≤ n := by
      have := natDegree_le_of_dvd (pow_multiplicity_dvd P G) hg.ne_zero
      rw [natDegree_pow] at this
      unfold k;rw [add_mul,one_mul];omega
    have kp : 0 < k := Nat.mul_pos (Nat.succ_pos _) hp
    have inner (i : ℕ) : (∑ Q ∈ primes K (i+1),mark (P*G) i Q) =
        (∑ Q ∈ primes K (i+1),mark G i Q) + if i+1=k then P.natDegree else 0 := by
      trans ∑ Q ∈ primes K (i+1), (mark G i Q + if Q=P ∧ i+1=k ∧ G ≠ 0 then P.natDegree else 0)
      · exact sum_congr rfl (inc hm hi i)
      rw [sum_add_distrib]
      by_cases e : i+1=k
      · have mem : P ∈ primes K (i+1) := (mem_primes (by omega)).mpr ⟨hm,hi,e.symm ▸ dvd_mul_left _ _⟩
        rw [e] at mem; simp [e,hg.ne_zero,mem]
      simp [e]
    simp_rw [inner]
    rw [sum_add_distrib,hg',add_comm]
    congr 1
    rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro i _ h;exact if_neg (by omega)
end
end HalfTrace
end

-- Half-trace proof: Zeta
section
namespace HalfTrace
open Finset Polynomial Real
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] (W : K[X] → ℂ)

def coeffs (n : ℕ) := ∑ F ∈ monos K n, W F
def lifted (i : ℕ) := ∑ Q ∈ primes K (i+1), (Q.natDegree:ℂ)*W (power i Q)

theorem coeffs_zero (h : W 1=1) : coeffs W 0 = 1 := by
  have e : monos K 0 = {1} := by
    ext P
    rw [mem_singleton,mem_monos]
    refine ⟨?_,by rintro rfl;exact ⟨monic_one,natDegree_one⟩⟩
    rintro ⟨m,d⟩
    have hc : P.coeff 0 = 1 := by rw [← d];exact m
    rw [eq_C_of_natDegree_eq_zero d,hc,map_one]
  rw [coeffs,e,sum_singleton,h]

variable (hm : ∀ P Q, Monic P → Monic Q → W (P*Q) = W P*W Q)
include hm in
theorem weighted {n i : ℕ} (hi : i < n) {Q : K[X]} (hq : Q ∈ primes K (i+1)) :
    (∑ F ∈ monos K n, (mark F i Q:ℂ)*W F) = coeffs W (n-1-i)*((Q.natDegree:ℂ)*W (power i Q)) := by
  obtain ⟨mp,dp⟩ := power_spec hq
  simp only [mark,ite_mul,apply_ite Nat.cast,Nat.cast_zero,zero_mul]
  rw [← sum_filter,coeffs,sum_mul]
  symm
  apply sum_bij (fun G _ => power i Q*G)
  · intro G hg
    obtain ⟨mg,dg⟩ := mem_monos.mp hg
    exact mem_filter.mpr ⟨mem_monos.mpr ⟨mp.mul mg,by rw [natDegree_mul mp.ne_zero mg.ne_zero,dp,dg];omega⟩,
      dvd_mul_right _ _⟩
  · intro A _ B _ e
    exact mul_left_cancel₀ mp.ne_zero e
  · intro F hF
    obtain ⟨h,⟨G,rfl⟩⟩ := mem_filter.mp hF
    obtain ⟨m,d⟩ := mem_monos.mp h
    have mg := mp.of_mul_monic_left m
    rw [natDegree_mul mp.ne_zero mg.ne_zero,dp] at d
    exact ⟨G,mem_monos.mpr ⟨mg,by omega⟩,rfl⟩
  · intro G hg
    rw [hm _ _ mp (mem_monos.mp hg).1]
    ring

include hm in
theorem recurrence (n : ℕ) :
    (n:ℂ)*coeffs W n = ∑ i ∈ range n,coeffs W (n-1-i)*lifted W i := by
  unfold coeffs
  rw [mul_sum]
  have e (F : K[X]) (hF : F ∈ monos K n) :
      (n:ℂ)*W F = ∑ i ∈ range n, ∑ Q ∈ primes K (i+1), (mark F i Q:ℂ)*W F := by
    obtain ⟨m,d⟩ := mem_monos.mp hF
    have eq := (marked n F m d.le).trans d
    conv_lhs => lhs; rw [← eq]
    simp only [Nat.cast_sum,sum_mul]
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,lifted,mul_sum]
  exact sum_congr rfl fun _ hq => weighted W hm (mem_range.mp hi) hq

include hm in
theorem descend (ho : W 1=1) (hv : ∀ n, 15 < n → coeffs W n = 0) (p : ℕ) (hp : 0 < p)
    (hg : ∀ n, ‖lifted W (n+n+1)‖ ≤ (16*(p:ℝ)+4)*p^(n+1)) :
    ‖lifted W 0‖ ≤ 15*√(p:ℝ) := by
  let L := ∑ n ∈ range 16, C (coeffs W n)*X^n
  have deg : L.natDegree ≤ 15 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := mem_range.mp hi
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow];omega)
  have h (n : ℕ) : L.coeff n = coeffs W n := by
    unfold L
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases e : n < 16
    · simp [e]
    · simp [e,hv n (by omega)]
  have hn : Newton L (lifted W) := by
    intro n
    simp only [h]
    exact recurrence W hm n
  obtain ⟨u,hu⟩ := eig ((h 0).trans (coeffs_zero W ho)) hn
  have he : ‖∑ i, u i‖ = ‖lifted W 0‖ := by simpa using congrArg norm (hu 0)
  rw [← he]
  apply spectral u p hp (by simpa)
  intro n
  rw [show n+1+(n+1) = n+n+1+1 by omega,hu,norm_neg]
  exact hg n
end
end HalfTrace
end

-- Half-trace proof: Orbits
section
namespace HalfTrace
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p]
variable {i : ℕ} {P : (ZMod p)[X]}
theorem periods {x : K} (hi : Irreducible P) (hx : (aeval x) P=0) (n : ℕ) :
    P.natDegree ∣ n ↔ x^(p^n)=x := by
  rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,← hi.dvd_iff_aeval_eq_zero hx]
  simp [Nat.card_zmod,sub_eq_zero]

theorem cyclic {x : K} (hm : P.Monic) (hi : Irreducible P) (hx : (aeval x) P=0) :
    P.map (algebraMap (ZMod p) K) = ∏ i ∈ range P.natDegree, (X-C (x^(p^i))) := by
  let f (i : ℕ) := x^(p^i)
  have inj : Set.InjOn f ↑(range P.natDegree) := by
    have aux (i j : ℕ) (h : i < j) (hj : j < P.natDegree) (e : f i=f j) : False := by
      have e' : x^(p^(j-i))=x := by
        apply (iterateFrobenius K p i).injective
        simp only [iterateFrobenius_def,← pow_mul,← pow_add,Nat.sub_add_cancel h.le]
        exact e.symm
      have := Nat.le_of_dvd (by omega : 0 < j-i) ((periods hi hx _).mpr e')
      omega
    intro a ha b hb e
    rcases lt_trichotomy a b with h|h|h
    · exact (aux a b h (mem_range.mp hb) e).elim
    · exact h
    exact (aux b a h (mem_range.mp ha) e.symm).elim
  let S := (range P.natDegree).image f
  rw [← prod_image inj (f:=fun t => X-C t)]
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _))
    (hm.map _)
  · apply prod_dvd_of_coprime
    · exact (pairwise_coprime_X_sub_C (Function.injective_id (α:=K))).set_pairwise _
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    rw [dvd_iff_isRoot,IsRoot]
    let φ := iterateFrobenius K p j
    have he : φ.comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K := by
      apply RingHom.ext;intro z
      rw [RingHom.comp_apply,show φ = iterateFrobenius K p j from rfl,iterateFrobenius_def,← map_pow,ZMod.pow_card_pow]
    have h := eval_map_apply (p:=P.map (algebraMap (ZMod p) K)) φ x
    rw [Polynomial.map_map,he,eval_map_algebraMap P x,hx,map_zero] at h
    exact h
  · rw [natDegree_map,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
    simp [card_image_of_injOn inj]

theorem orbit {x : K} (hp : P ∈ primes (ZMod p) (i+1)) (hx : (aeval x) P=0) :
    (power i P).map (algebraMap (ZMod p) K) =
      ∏ j ∈ range (i+1), (X-C (x^(p^j))) := by
  obtain ⟨hm,hi,hd⟩ := (mem_primes (by omega)).mp hp
  have per := (periods hi hx P.natDegree).mp dvd_rfl
  have eq (k : ℕ) : (P.map (algebraMap (ZMod p) K))^k =
      ∏ j ∈ range (P.natDegree*k), (X-C (x^(p^j))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ih,Nat.mul_succ,add_comm,prod_range_add]
      simp only [pow_add p P.natDegree,pow_mul x (p^P.natDegree),per]
      rw [cyclic hm hi hx]
  rw [power,Polynomial.map_pow,eq,Nat.mul_div_cancel' hd]

theorem roots_count (hq : Fintype.card K = p^(i+1)) (hp : P ∈ primes (ZMod p) (i+1)) :
    (univ.filter fun x : K => minpoly (ZMod p) x = P).card = P.natDegree := by
  obtain ⟨hm,hi,hd⟩ := (mem_primes (by omega)).mp hp
  let a := algebraMap (ZMod p) K
  have dv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [Nat.card_zmod,← hq] at dv
  have ne : (X ^ Fintype.card K-X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
  have dv' : P.map a ∣ X^Fintype.card K-X := by simpa using Polynomial.map_dvd a dv
  have sp := FiniteField.splits_X_pow_card_sub_X p (K:=K)
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X] at sp
  have eq : (P.map a).roots.card = P.natDegree :=
    (sp.of_dvd ne dv').natDegree_eq_card_roots.symm.trans (natDegree_map a)
  have sub := Polynomial.roots.le_of_dvd ne dv'
  rw [FiniteField.roots_X_pow_card_sub_X] at sub
  have nd := Multiset.nodup_of_le sub (univ (α:=K)).nodup
  let S := (P.map a).roots.toFinset
  have he : (univ.filter fun x : K => minpoly (ZMod p) x = P) = S := by
    ext x
    simp only [S,mem_filter,mem_univ,true_and,Multiset.mem_toFinset,
      mem_roots (hm.map a).ne_zero,IsRoot,a,eval_map_algebraMap]
    exact ⟨fun h => h ▸ minpoly.aeval _ _,fun h => (minpoly.eq_of_irreducible_of_monic hi h hm).symm⟩
  rw [he,Multiset.toFinset_card_of_nodup nd,eq]
end
end HalfTrace
end

-- Half-trace proof: LogWave
section
namespace HalfTrace
open Polynomial Finset CubicTone
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Field K]

def clean (w : K) (P : K[X]) :=
  P.eval 0 ≠ 0 ∧ P.eval (-1) ≠ 0 ∧ P.eval (-w) ≠ 0 ∧ P.eval (-(w+1)) ≠ 0

def ld (P : K[X]) (t : K) := (derivative P).eval t / P.eval t
def val (a b w : K) (P : K[X]) :=
  -a * ((ld P (-(w+1)) - ld P (-w)) - (ld P (-1) - ld P 0)) - b*P.nextCoeff

def regular (w x : K) := x≠0 ∧ x+1≠0 ∧ x+w≠0 ∧ x+w+1≠0
def rat (a b w x : K) := (a/(x+w+1)-a/(x+w))-(a/(x+1)-a/x)+b*x

theorem clean_mul (w : K) (P Q : K[X]) :
    clean w (P*Q) ↔ clean w P ∧ clean w Q := by
  simp only [clean,eval_mul,ne_eq,mul_eq_zero]
  tauto

theorem ld_mul {P Q : K[X]} {t : K} (hp : P.eval t ≠ 0) (hq : Q.eval t ≠ 0) :
    ld (P*Q) t = ld P t + ld Q t := by
  simp only [ld,derivative_mul,eval_add,eval_mul]
  field_simp

theorem val_mul (a b w : K) {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (ep : clean w P) (eq : clean w Q) :
    val a b w (P*Q) = val a b w P + val a b w Q := by
  rw [val,ld_mul ep.2.2.2 eq.2.2.2,ld_mul ep.2.2.1 eq.2.2.1,
      ld_mul ep.2.1 eq.2.1,ld_mul ep.1 eq.1,hp.nextCoeff_mul hq]
  unfold val
  ring

theorem clean_one (w : K) : clean w 1 := by simp [clean]
theorem val_one (a b w : K) : val a b w 1 = 0 := by simp [val,ld,nextCoeff]
theorem clean_lin (w x : K) : clean w (X-C x) ↔ regular w x := by
  have h (z : K) : -z-x = -(x+z) := by ring
  simp only [clean,regular,eval_sub,eval_X,eval_C,h,zero_sub,ne_eq,neg_eq_zero,add_assoc]
theorem val_lin (a b w x : K) : val a b w (X-C x) = rat a b w x := by
  have h (z : K) : -z-x = -(x+z) := by ring
  simp only [val,ld,derivative_sub,derivative_C,derivative_X,sub_zero,eval_one,
    eval_sub,eval_C,eval_X,nextCoeff_X_sub_C,zero_sub,h,rat,add_assoc,div_neg_eq_neg_div]
  simp only [div_eq_mul_inv];ring

theorem clean_map (f : F →+* K) (w : F) (P : F[X]) :
    clean (f w) (P.map f) ↔ clean w P := by
  have h (x : F) : (P.map f).eval (f x) ≠ 0 ↔ P.eval x ≠ 0 := by
    rw [eval_map_apply,ne_eq,ne_eq,map_eq_zero_iff f f.injective]
  have h0 := h 0
  have h1 := h (-1)
  have hw := h (-w)
  have ht := h (-(w+1))
  simp only [map_zero,map_neg,map_add,map_one] at h0 h1 hw ht
  rw [clean,clean,h0,h1,hw,ht]

theorem val_map (f : F →+* K) (a b w : F) (P : F[X]) :
    val (f a) (f b) (f w) (P.map f) = f (val a b w P) := by
  have h (t : F) : ld (P.map f) (f t) = f (ld P t) := by
    rw [ld,ld,derivative_map,eval_map_apply,eval_map_apply,map_div₀]
  have h0 := h 0
  have h1 := h (-1)
  have hw := h (-w)
  have ht := h (-(w+1))
  simp only [map_zero,map_neg,map_add,map_one] at h0 h1 hw ht
  rw [val,val,h0,h1,hw,ht,nextCoeff_map f.injective]
  simp only [map_mul,map_neg,map_sub]

variable {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ}
def wtChar (χ : ZMod p → ℂ) (a b w : ZMod p) (P : (ZMod p)[X]) :=
  if clean w P then χ (val a b w P) else 0

theorem wt_one (hc : ToneOK χ) (a b w : ZMod p) : wtChar χ a b w 1 = 1 := by
  rw [wtChar,if_pos (clean_one _),val_one,hc.zero]
theorem wt_mul (hc : ToneOK χ) (a b w : ZMod p) (P Q : (ZMod p)[X]) (hp : P.Monic) (hq : Q.Monic) :
    wtChar χ a b w (P*Q) = wtChar χ a b w P * wtChar χ a b w Q := by
  by_cases e : clean w P ∧ clean w Q
  · simp [wtChar,clean_mul,e.1,e.2,val_mul a b w hp hq e.1 e.2,hc.add]
  rcases not_and_or.mp e with h|h <;> simp [wtChar,clean_mul,h]
end
end HalfTrace
end

-- Half-trace proof: Kill
section
namespace HalfTrace
open Polynomial Finset CubicTone
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ}
set_option maxHeartbeats 1800000 in
theorem kill (hp : 225 < p) (hc : ToneOK χ) {a w : ZMod p} (b : ZMod p)
    (ha : a ≠ 0) (hw : w ≠ 0) (n : ℕ) (hn : 15 < n) :
    coeffs (wtChar χ a b w) n = 0 := by
  have two : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  let u := if w+1=0 then (1:ZMod p) else w+1
  let D : (ZMod p)[X] := (X+1)*(X+C w)*(X+C u)
  have du : u ≠ 0 := by unfold u; split <;> simp_all only [one_ne_zero,ne_eq,not_false_eq_true]
  have d0 : D.eval 0 ≠ 0 := by simp [D,hw,du]
  have d1 : D.eval (-1) = 0 := by simp [D]
  have dw : D.eval (-w) = 0 := by simp [D]
  have de : w+1=0 ∨ D.eval (-(w+1)) = 0 := by
    by_cases e : w+1=0
    · exact Or.inl e
    exact Or.inr (by simp [D,u,e])
  let z := if w+1=0 then (2:ZMod p) else 1
  have hz : z ≠ 0 := by unfold z;split <;> first | assumption | exact one_ne_zero
  let k := (-a*z)⁻¹
  let R : (ZMod p)[X] := C (k/(D.eval 0)^2)*X*D^2
  have dr : R.natDegree ≤ 7 := by unfold R D;compute_degree
  let T := fun P : (ZMod p)[X] => P + C (P.eval 0)*R
  have at0 (P : (ZMod p)[X]) : (T P).eval 0 = P.eval 0 := by simp [T,R]
  have fix (P : (ZMod p)[X]) {t : ZMod p} (e : D.eval t = 0) :
      (T P).eval t = P.eval t ∧ ld (T P) t = ld P t := by
    simp [T,R,ld,derivative_mul,derivative_pow,e]
  have step (P : (ZMod p)[X]) (h : clean w P) : ld (T P) 0 = ld P 0 + k := by
    have e := h.1
    rw [ld,at0,ld]
    simp [T,R,derivative_mul,derivative_pow]
    field_simp
    <;> ring
  have cleanT (P : (ZMod p)[X]) : clean w (T P) ↔ clean w P := by
    unfold clean
    rw [at0,(fix P d1).1,(fix P dw).1]
    rcases de with e|e
    · simp only [e,neg_zero,at0]
    rw [(fix P e).1]
  have deg (P : (ZMod p)[X]) : (C (P.eval 0)*R).natDegree ≤ 7 :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact dr)
  have mon (P : (ZMod p)[X]) (h : P ∈ monos (ZMod p) n) :
      T P ∈ monos (ZMod p) n ∧ (T P).nextCoeff = P.nextCoeff := by
    obtain ⟨m,f⟩ := mem_monos.mp h
    have lo : (C (P.eval 0)*R).natDegree < P.natDegree := (deg P).trans_lt (by omega)
    have eq : (T P).natDegree = P.natDegree := natDegree_add_eq_left_of_natDegree_lt lo
    refine ⟨mem_monos.mpr ⟨m.add_of_left (degree_lt_degree lo),eq.trans f⟩,?_⟩
    rw [nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),eq,
        show T P = P+C (P.eval 0)*R from rfl,coeff_add,coeff_eq_zero_of_natDegree_lt
          (show (C (P.eval 0)*R).natDegree < P.natDegree-1 from (deg P).trans_lt (by omega)),add_zero]
  have rise (P : (ZMod p)[X]) (h : P ∈ monos (ZMod p) n) (c : clean w P) :
      val a b w (T P) = val a b w P + 1 := by
    have eq : -a*z*k = 1 := mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.mpr ha) hz)
    rw [val,val,(mon P h).2,(fix P d1).2,(fix P dw).2,step P c]
    rcases de with e|e
    · simp only [z,e,ite_true,neg_zero,step P c] at eq ⊢
      linear_combination eq
    rw [(fix P e).2]
    have ne : w+1 ≠ 0 := fun h => d0 (by simpa [h] using e)
    simp only [z,if_neg ne] at eq
    linear_combination eq
  have inj : Function.Injective T := by
    intro P Q h
    have e : P.eval 0 = Q.eval 0 := by rw [← at0 P,← at0 Q,h]
    unfold T at h
    rw [e] at h
    exact add_right_cancel h
  let A := monos (ZMod p) n
  have perm : A.image T = A := eq_of_subset_of_card_le (image_subset_iff.mpr (fun P hp => (mon P hp).1))
    (card_image_of_injective A inj).ge
  let W := wtChar χ a b w
  have id : (∑ P ∈ A, W P) = (∑ P ∈ A, W P)*χ 1 := by
    conv_lhs => rw [← perm,sum_image inj.injOn]
    rw [sum_mul]
    refine sum_congr rfl fun P hP => ?_
    by_cases c : clean w P
    · simp only [W,wtChar,if_pos c,if_pos ((cleanT P).mpr c),rise P hP c,hc.add]
    simp [W,wtChar,cleanT,c]
  exact (mul_eq_zero.mp (show (∑ P ∈ A, W P)*(χ 1-1)=0 by rw [mul_sub,mul_one,← id,sub_self])).resolve_right
    (sub_ne_zero.mpr hc.nontrivial)
end
end HalfTrace
end

-- Half-trace proof: Lift
section
namespace HalfTrace
open Polynomial Finset CubicTone
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p]
variable {i : ℕ}

theorem trace_poly (a b w : ZMod p) (x : K) (n : ℕ) :
    let e := algebraMap (ZMod p) K
    let A := ∏ j ∈ range n, (X-C (x^(p^j)))
    (0 < n → (clean (e w) A ↔ regular (e w) x)) ∧
    (regular (e w) x → clean (e w) A ∧ val (e a) (e b) (e w) A =
      ∑ j ∈ range n, (rat (e a) (e b) (e w) x)^(p^j)) := by
  let e := algebraMap (ZMod p) K
  let A (n : ℕ) := ∏ j ∈ range n, (X-C (x^(p^j)))
  have hm (n : ℕ) : (A n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  induction n with
  | zero => simp [clean_one,val_one]
  | succ n ih =>
    let φ := iterateFrobenius K p n
    have he (z : ZMod p) : φ (e z) = e z := by
      unfold φ;rw [iterateFrobenius_def,← map_pow,ZMod.pow_card_pow]
    have cf : (X-C x).map φ = X-C (x^(p^n)) := by rw [Polynomial.map_sub,map_X,map_C];rfl
    have cg := clean_map φ (e w) (X-C x)
    rw [cf,he,clean_lin (e w) x] at cg
    have cv := val_map φ (e a) (e b) (e w) (X-C x)
    rw [cf,he,he,he,val_lin (e a) (e b) (e w) x] at cv
    dsimp only
    rw [prod_range_succ,Finset.sum_range_succ]
    constructor
    · intro _
      rw [clean_mul]
      exact ⟨fun h => cg.mp h.2,fun h => ⟨(ih.2 h).1,cg.mpr h⟩⟩
    intro h
    obtain ⟨hA,hv⟩ := ih.2 h
    refine ⟨(clean_mul _ _ _).mpr ⟨hA,cg.mpr h⟩,?_⟩
    rw [val_mul _ _ _ (hm n) (monic_X_sub_C _) hA (cg.mpr h),hv,cv]
    rfl

theorem prime_value (hq : Fintype.card K = p^(i+1)) (χ : ZMod p → ℂ) (a b w : ZMod p)
    (x : K) {P : (ZMod p)[X]} (hP : P ∈ primes (ZMod p) (i+1)) (hx : minpoly (ZMod p) x=P) :
    let e := algebraMap (ZMod p) K
    (if regular (e w) x then χ (Algebra.trace (ZMod p) K (rat (e a) (e b) (e w) x)) else 0) =
      wtChar χ a b w (power i P) := by
  let e := algebraMap (ZMod p) K
  have hr : Module.finrank (ZMod p) K = i+1 := by
    apply Nat.pow_right_injective (a:=p) (Fact.out : p.Prime).one_lt
    dsimp only
    rw [FiniteField.pow_finrank_eq_card,hq]
  have ro := orbit hP (x:=x) (by rw [← hx];exact minpoly.aeval _ _)
  have H := trace_poly a b w x (i+1)
  dsimp only at H ⊢
  rw [← ro,clean_map,val_map] at H
  unfold wtChar
  by_cases h : regular (e w) x
  · rw [if_pos h,if_pos ((H.2 h).1)]
    congr 1
    apply e.injective
    rw [(H.2 h).2]
    exact (FiniteField.algebraMap_trace_eq_sum_pow _ _ _).trans (by rw [hr,Nat.card_zmod])
  rw [if_neg h,if_neg (mt (H.1 (by omega)).mp h)]

theorem lift_eq (hq : Fintype.card K = p^(i+1)) (χ : ZMod p → ℂ) (a b w : ZMod p) :
    let e := algebraMap (ZMod p) K
    lifted (wtChar χ a b w) i = ∑ x : K, if regular (e w) x then
      χ (Algebra.trace (ZMod p) K (rat (e a) (e b) (e w) x)) else 0 := by
  let f := fun x : K => minpoly (ZMod p) x
  have h (x : K) (_ : x ∈ univ) : f x ∈ primes (ZMod p) (i+1) := by
    have hx := Algebra.IsIntegral.isIntegral (R:=ZMod p) x
    have hi := minpoly.irreducible hx
    refine (mem_primes (by omega)).mpr ⟨minpoly.monic hx,hi,?_⟩
    exact (periods hi (minpoly.aeval _ x) _).mpr (by rw [← hq];exact FiniteField.pow_card x)
  dsimp only
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro P hP
  have e := roots_count hq hP
  rw [← e,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  exact fun x hx => (prime_value hq χ a b w x hP (mem_filter.mp hx).2).symm
end
end HalfTrace
end

-- Half-trace proof: Finish
section
namespace HalfTrace
open Polynomial Finset CubicTone BoxFourier Real
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K]
def cut (χ : K → ℂ) (a b w x : K) :=
  if x=0 ∨ x+1=0 ∨ x+w=0 ∨ x+w+1=0 then 0 else χ (rat a b w x)
def low (χ : K → ℂ) (N L : K[X]) (b x : K) :=
  if x*L.eval x=0 then 0 else χ (N.eval x/(x*L.eval x)+b*x)

set_option maxHeartbeats 1100000 in
theorem short_all (hp : 225 < p) (χ : K → ℂ) (a b w : K)
    (ha : a ≠ 0) (hw : w ≠ 0) :
    ∃ N D : (K)[X], N.natDegree ≤ 1 ∧ D.natDegree ≤ 3 ∧
      N.eval 0 ≠ 0 ∧ D.eval 0 ≠ 0 ∧ cut χ a b w = low χ N D b := by
  have two : (2:K) ≠ 0 := by
    have h : ((2:ℕ):K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff (K) p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  by_cases hm : w = -1
  · subst w
    refine ⟨C (-2*a),(X-1)*(X+1),by compute_degree; decide,by compute_degree; decide,
      by simp [two,ha], by simp,?_⟩
    funext x
    simp only [cut,rat,low,eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_add,
      ← sub_eq_add_neg,sub_add_cancel,mul_eq_zero]
    by_cases h : x = 0 ∨ x+1 = 0 ∨ x-1 = 0
    · rw [if_pos (by tauto),if_pos (by tauto)]
    rw [if_neg (by tauto),if_neg (by tauto)]
    push Not at h
    obtain ⟨h0,h1,h2⟩ := h
    congr 2
    field_simp
    <;> ring
  by_cases he : w = 1
  · subst w
    refine ⟨C (2*a),(X+1)*(X+1+1),by compute_degree; decide,by compute_degree; decide,
      by simp [two,ha],by simp [show (1:K)+1 = 2 by ring,two],?_⟩
    funext x
    simp only [cut,rat,low,eval_mul,eval_C,eval_X,eval_one,eval_add,mul_eq_zero]
    by_cases h : x = 0 ∨ x+1 = 0 ∨ x+1+1 = 0
    · rw [if_pos (by tauto),if_pos (by tauto)]
    rw [if_neg (by tauto),if_neg (by tauto)]
    push Not at h
    obtain ⟨h0,h1,h2⟩ := h
    congr 2
    field_simp
    <;> ring
  have hw1 : w+1 ≠ 0 := by exact mt (add_eq_zero_iff_eq_neg.mp) hm
  refine ⟨C (a*w)*(X+X+C w+1),(X+1)*(X+C w)*(X+C w+1),by compute_degree,
    by compute_degree,by simp [ha,hw,hw1],by simp [hw,hw1],?_⟩
  funext x
  simp only [cut,rat,low,eval_mul,eval_C,eval_X,eval_one,eval_add,mul_eq_zero]
  by_cases h : x=0 ∨ x+1=0 ∨ x+w=0 ∨ x+w+1=0
  · rw [if_pos (by tauto),if_pos (by tauto)]
  rw [if_neg (by tauto),if_neg (by tauto)]
  push Not at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  congr 2
  field_simp
  <;> ring

theorem ext_bound [Fintype K] [Algebra (ZMod p) K] (hp : 225 < p)
    {χ : ZMod p → ℂ} (hc : ToneOK χ) (a b w : K) (ha : a ≠ 0) (hw : w ≠ 0)
    (m : ℕ) (hq : Fintype.card K = p^(m+1)*p^(m+1)) :
    ‖∑ x : K, if regular w x then χ (Algebra.trace (ZMod p) K (rat a b w x)) else 0‖ ≤
    (16*(p:ℝ)+4)*(p:ℝ)^(m+1) := by
  let ψ := fun y => χ (Algebra.trace (ZMod p) K y)
  have he (x : K) : (if regular w x then χ (Algebra.trace (ZMod p) K (rat a b w x)) else 0) =
      cut ψ a b w x := by
    unfold cut regular ψ
    split_ifs <;> first | rfl | tauto
  obtain ⟨N,L,hn,hl,hnz,hlz,h⟩ := short_all hp ψ a b w ha hw
  let F := N + (C b*X)*(X*L)
  have hf : F.natDegree ≤ 5 := by
    unfold F
    apply (natDegree_add_le _ _).trans
    apply max_le (by omega)
    apply natDegree_mul_le.trans
    exact (Nat.add_le_add (natDegree_mul_le (p:=C b) (q:=X)) (natDegree_mul_le (p:=X) (q:=L))).trans (by rw [natDegree_C,natDegree_X];omega)
  have hz : F.eval 0 ≠ 0 := by simpa [F] using hnz
  simp_rw [he,h]
  have et (x : K) : low ψ N L b x = if (X*L).eval x=0 then 0 else
      χ (Algebra.trace (ZMod p) K (F.eval x/(X*L).eval x)) := by
    simp only [low,F,eval_add,eval_mul,eval_C,eval_X]
    split
    · rfl
    next e => rw [add_div,mul_div_cancel_right₀ _ e]
  simp_rw [et]
  exact growth hp hc m hq F L hf hl hz hlz

theorem four : FourBound := by
  intro p inst hp χ hc a b w ha hw
  have h0 := lift_eq (p:=p) (K:=ZMod p) (i:=0) (by simp) χ a b w
  have hz : lifted (wtChar χ a b w) 0 = ∑ x, cutPhase χ a b w x := by
    rw [h0]
    apply sum_congr rfl
    intro x _
    simp only [Algebra.algebraMap_self_apply,Algebra.trace_self_apply,cutPhase,regular,rat]
    split_ifs <;> first | rfl | tauto
  rw [← hz]
  apply descend _ (wt_mul hc a b w) (wt_one hc a b w) (kill hp hc b ha hw) p (by omega)
  intro m
  let K := GaloisField p (m+m+1+1)
  letI := Fintype.ofFinite K
  letI := Classical.decEq K
  have hq : Fintype.card K = p^(m+m+1+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p _ (by omega)
  rw [lift_eq hq]
  let e := algebraMap (ZMod p) K
  exact ext_bound hp hc (e a) (e b) (e w) ((map_ne_zero_iff e e.injective).mpr ha)
    ((map_ne_zero_iff e e.injective).mpr hw) m (hq.trans (by rw [← pow_add];congr 1;omega))
end
end HalfTrace
end

theorem OMA.solution : type_of% @OMA.S_mo_474015.main :=
  CubicPhase.explicit6 HalfTrace.four
