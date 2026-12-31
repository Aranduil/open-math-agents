import OMAStatements.S_mo_513659
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Covering.Basic

noncomputable section

namespace SchoutenSoliton513659

open Set Filter Topology Real MeasureTheory
open scoped ContDiff

/-! ### Part 1: Power-series germ at `u = 0` for the desingularized 4D Schouten soliton ODE -/

/-- Step computing `(x_{k+1}, y_{k+1}, z_{k+1})` from `f i = (x_i, y_i, z_i)` (`i ≤ k`). -/
def coeffStep (k : ℕ) (f : ℕ → ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let S1 : ℝ := ∑ i ∈ Finset.range (k + 1),
    ((f i).1 - (f i).2.1) * ((f (k - i)).2.1 - (f (k - i)).2.2)
  let SX : ℝ := ∑ i ∈ Finset.range (k + 1), (f i).1 * (f (k - i)).1
  let SY : ℝ := ∑ i ∈ Finset.range (k + 1), (f i).2.1 * (f (k - i)).2.1
  let SXY : ℝ := ∑ i ∈ Finset.range (k + 1), (f i).1 * (f (k - i)).2.1
  let m : ℝ := 2 * ((k : ℝ) + 1) + 1
  let denom : ℝ := m - 1 / 3 - 2 / (9 * m)
  let yk : ℝ := (-SY + S1 / 3 + ((2 / 3) * SXY + (1 / 3) * SY) / (3 * m)) / denom
  let zk : ℝ := (-(2 / 3) * yk - (2 / 3) * SXY - (1 / 3) * SY) / m
  let qk : ℝ := (yk - zk) / 3 + S1 / 3
  let xk : ℝ := (-SX - 2 * qk) / (m + 2)
  (xk, yk, zk)

/-- Prefix table `i ↦ (x_i, y_i, z_i)` for `i ≤ n`, defined by plain structural recursion. -/
def coeffPrefix : ℕ → ℕ → ℝ × ℝ × ℝ
  | 0 => fun _ => (-1 / 2, 3 / 4, -3 / 2)
  | k + 1 => fun i => if i = k + 1 then coeffStep k (coeffPrefix k) else coeffPrefix k i

theorem coeffPrefix_stable {n i : ℕ} (hi : i ≤ n) : coeffPrefix n i = coeffPrefix i i := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hi; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · simp [coeffPrefix, ne_of_lt hlt, ih (Nat.lt_succ_iff.mp hlt)]

/-- Recursive power-series coefficients `(x_k, y_k, z_k)`. -/
def coeff (k : ℕ) : ℝ × ℝ × ℝ := coeffPrefix k k

theorem coeff_succ (k : ℕ) : coeff (k + 1) = coeffStep k coeff := by
  simp only [coeff, coeffPrefix, ↓reduceIte, coeffStep]
  have h1 : ∀ i ∈ Finset.range (k + 1), coeffPrefix k i = coeffPrefix i i :=
    fun i hi => coeffPrefix_stable (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h2 : ∀ i ∈ Finset.range (k + 1), coeffPrefix k (k - i) = coeffPrefix (k - i) (k - i) :=
    fun i _ => coeffPrefix_stable (Nat.sub_le k i)
  have e1 : (∑ i ∈ Finset.range (k + 1),
      ((coeffPrefix k i).1 - (coeffPrefix k i).2.1) *
        ((coeffPrefix k (k - i)).2.1 - (coeffPrefix k (k - i)).2.2)) =
      ∑ i ∈ Finset.range (k + 1),
      ((coeffPrefix i i).1 - (coeffPrefix i i).2.1) *
        ((coeffPrefix (k - i) (k - i)).2.1 - (coeffPrefix (k - i) (k - i)).2.2) :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi]
  have e2 : (∑ i ∈ Finset.range (k + 1), (coeffPrefix k i).1 * (coeffPrefix k (k - i)).1) =
      ∑ i ∈ Finset.range (k + 1), (coeffPrefix i i).1 * (coeffPrefix (k - i) (k - i)).1 :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi]
  have e3 : (∑ i ∈ Finset.range (k + 1), (coeffPrefix k i).2.1 * (coeffPrefix k (k - i)).2.1) =
      ∑ i ∈ Finset.range (k + 1), (coeffPrefix i i).2.1 * (coeffPrefix (k - i) (k - i)).2.1 :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi]
  have e4 : (∑ i ∈ Finset.range (k + 1), (coeffPrefix k i).1 * (coeffPrefix k (k - i)).2.1) =
      ∑ i ∈ Finset.range (k + 1), (coeffPrefix i i).1 * (coeffPrefix (k - i) (k - i)).2.1 :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi]
  simp only [e1, e2, e3, e4]

def xc (k : ℕ) : ℝ := (coeff k).1
def yc (k : ℕ) : ℝ := (coeff k).2.1
def zc (k : ℕ) : ℝ := (coeff k).2.2

theorem coeff_zero : xc 0 = -1 / 2 ∧ yc 0 = 3 / 4 ∧ zc 0 = -3 / 2 := by
  simp [xc, yc, zc, coeff, coeffPrefix]

/-- Auxiliary coefficient `q_k` of `Q(u) = (1/3) (1 + u (X - Y)) (Y - Z)`. -/
def qc : ℕ → ℝ
  | 0 => (yc 0 - zc 0) / 3
  | k + 1 => (yc (k + 1) - zc (k + 1)) / 3 +
    (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3

theorem coeff_rec (k : ℕ) :
    (2 * ((k : ℝ) + 1) + 3) * xc (k + 1) =
      -(∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) - 2 * qc (k + 1) ∧
    (2 * ((k : ℝ) + 1) + 1) * yc (k + 1) =
      -(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) + qc (k + 1) ∧
    (2 * ((k : ℝ) + 1) + 1) * zc (k + 1) =
      -(2 / 3) * yc (k + 1) -
      (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
      (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) := by
  have hm : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 1 := by positivity
  have hm2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 1 + 2 := by positivity
  have hden : (0 : ℝ) < (2 * ((k : ℝ) + 1) + 1) - 1 / 3 -
      2 / (9 * (2 * ((k : ℝ) + 1) + 1)) := by
    have h1 : 2 / (9 * (2 * ((k : ℝ) + 1) + 1)) ≤ 2 / 27 := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 : (2 * ((k : ℝ) + 1) + 1) * zc (k + 1) =
      -(2 / 3) * yc (k + 1) -
      (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
      (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) := by
    have hne1 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := ne_of_gt hm
    simp only [zc, yc, xc, coeff_succ, coeffStep]
    exact mul_div_cancel₀ _ hne1
  refine ⟨?_, ?_, h3⟩
  · have hne : 2 * ((k : ℝ) + 1) + 1 + 2 ≠ 0 := ne_of_gt hm2
    have hx_eq : (2 * ((k : ℝ) + 1) + 3) * xc (k + 1) =
        (2 * ((k : ℝ) + 1) + 1 + 2) * xc (k + 1) := by ring
    rw [hx_eq]
    simp only [xc, yc, zc, qc, coeff_succ, coeffStep]
    exact mul_div_cancel₀ _ hne
  · set m : ℝ := 2 * ((k : ℝ) + 1) + 1
    set den : ℝ := m - 1 / 3 - 2 / (9 * m)
    have hm0 : m ≠ 0 := ne_of_gt hm
    have hd0 : den ≠ 0 := ne_of_gt hden
    have hy_def : den * yc (k + 1) =
        -(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) +
        (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3 +
        ((2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
          (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m) := by
      simp only [yc, xc, zc, coeff_succ, coeffStep, m, den]
      exact mul_div_cancel₀ _ hd0
    have hz_def : zc (k + 1) =
        (-(2 / 3) * yc (k + 1) -
          (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
          (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / m :=
      (eq_div_iff hm0).mpr (by simpa [m, mul_comm] using h3)
    simp only [qc, hz_def]
    have hden_eq : den = m - 1 / 3 - 2 / (9 * m) := rfl
    rw [hden_eq] at hy_def
    have h3m : (3 : ℝ) * m ≠ 0 := mul_ne_zero (by norm_num) hm0
    have h9m : (9 : ℝ) * m ≠ 0 := mul_ne_zero (by norm_num) hm0
    have hrem : (m - 1 / 3) * yc (k + 1) - (m - 1 / 3 - 2 / (9 * m)) * yc (k + 1) +
        (-(2 / 3) * yc (k + 1) -
          (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
          (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m) +
        ((2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
          (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m) = 0 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hm0) (by
        have h1 : 9 * m * (2 / (9 * m)) = 2 := mul_div_cancel₀ 2 h9m
        have h2 : ∀ a : ℝ, 9 * m * (a / (3 * m)) = 3 * a := fun a => by
          rw [show 9 * m * (a / (3 * m)) = 3 * (3 * m * (a / (3 * m))) by ring,
            mul_div_cancel₀ _ h3m]
        linear_combination yc (k + 1) * h1 +
          h2 (-(2 / 3) * yc (k + 1) -
            (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) +
          h2 ((2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))))
    have hgoal : m * yc (k + 1) -
        (-(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) +
          ((yc (k + 1) -
            (-(2 / 3) * yc (k + 1) -
              (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
              (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / m) / 3 +
          (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3)) =
        ((m - 1 / 3 - 2 / (9 * m)) * yc (k + 1) -
          (-(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) +
            (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3 +
            ((2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
              (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m))) +
        ((m - 1 / 3) * yc (k + 1) - (m - 1 / 3 - 2 / (9 * m)) * yc (k + 1) +
          (-(2 / 3) * yc (k + 1) -
            (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m) +
          ((2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m)) := by
      ring
    exact sub_eq_zero.mp (by rw [hgoal, sub_eq_zero.mpr hy_def, hrem, add_zero])

/-- Elementary one-step Cauchy bound `|x_k|, |y_k|, |z_k| ≤ (3/2) * 4^k`. -/
theorem coeff_bound (k : ℕ) :
    |xc k| ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ k ∧
    |yc k| ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ k ∧
    |zc k| ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ k := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | k
    · rcases coeff_zero with ⟨hx, hy, hz⟩
      rw [hx, hy, hz]
      norm_num
    · have hconv : ∀ (a b : ℕ → ℝ) (ca cb : ℝ), 0 ≤ ca → 0 ≤ cb →
          (∀ i ≤ k, |a i| ≤ ca * (4 : ℝ) ^ i) →
          (∀ i ≤ k, |b i| ≤ cb * (4 : ℝ) ^ i) →
          |∑ i ∈ Finset.range (k + 1), a i * b (k - i)| ≤
            ca * cb * ((k : ℝ) + 1) * (4 : ℝ) ^ k := by
        intro a b ca cb hca hcb ha hb
        calc |∑ i ∈ Finset.range (k + 1), a i * b (k - i)|
            ≤ ∑ i ∈ Finset.range (k + 1), |a i| * |b (k - i)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs
                (fun i => a i * b (k - i)) (Finset.range (k + 1))
          _ ≤ ∑ i ∈ Finset.range (k + 1), ca * cb * (4 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              calc |a i| * |b (k - i)|
                  ≤ (ca * (4 : ℝ) ^ i) * (cb * (4 : ℝ) ^ (k - i)) :=
                    mul_le_mul (ha i hik) (hb (k - i) (Nat.sub_le k i))
                      (abs_nonneg _) (by positivity)
                _ = ca * cb * ((4 : ℝ) ^ i * (4 : ℝ) ^ (k - i)) := by ring
                _ = ca * cb * (4 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
          _ = ca * cb * ((k : ℝ) + 1) * (4 : ℝ) ^ k := by
              simp [Finset.sum_const, Finset.card_range]; ring
      have hx : ∀ i ≤ k, |xc i| ≤ (3 / 2) * (4 : ℝ) ^ i :=
        fun i hi => (ih i (Nat.lt_succ_of_le hi)).1
      have hy : ∀ i ≤ k, |yc i| ≤ (3 / 2) * (4 : ℝ) ^ i :=
        fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.1
      have hz : ∀ i ≤ k, |zc i| ≤ (3 / 2) * (4 : ℝ) ^ i :=
        fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.2
      have hxy : ∀ i ≤ k, |xc i - yc i| ≤ 3 * (4 : ℝ) ^ i := fun i hi =>
        (abs_sub _ _).trans (by linarith [hx i hi, hy i hi])
      have hyz : ∀ i ≤ k, |yc i - zc i| ≤ 3 * (4 : ℝ) ^ i := fun i hi =>
        (abs_sub _ _).trans (by linarith [hy i hi, hz i hi])
      have hS1 := hconv (fun i => xc i - yc i) (fun i => yc i - zc i) 3 3
        (by norm_num) (by norm_num) hxy hyz
      have hSX := hconv xc xc (3 / 2) (3 / 2) (by norm_num) (by norm_num) hx hx
      have hSY := hconv yc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num) hy hy
      have hSXY := hconv xc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num) hx hy
      set n1 : ℝ := (k : ℝ) + 1
      have hn1 : 1 ≤ n1 := by simp [n1]
      set m : ℝ := 2 * n1 + 1
      have hm3 : 3 ≤ m := by linarith
      set den : ℝ := m - 1 / 3 - 2 / (9 * m)
      have hden : 2 * n1 ≤ den := by
        have h2 : 2 / (9 * m) ≤ 2 / 27 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        simp only [den, m]; linarith
      have hden_pos : 0 < den := by linarith
      have hyk : |yc (k + 1)| ≤ (3 / 2) * (4 : ℝ) ^ (k + 1) := by
        have hyk_eq : yc (k + 1) =
            (-(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) +
              (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3 +
              (2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
                1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m)) / den := by
          simp [yc, coeff_succ, coeffStep, xc, zc, den, m, n1]
        rw [hyk_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        have hnum : |-(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) +
            (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3 +
            (2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
              1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m)| ≤
            (11 / 2) * n1 * (4 : ℝ) ^ k := by
          have hA : |-(∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))| ≤
              (9 / 4) * n1 * (4 : ℝ) ^ k := by rw [abs_neg]; linarith [hSY]
          have hB : |(∑ i ∈ Finset.range (k + 1),
              (xc i - yc i) * (yc (k - i) - zc (k - i))) / 3| ≤ 3 * n1 * (4 : ℝ) ^ k := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hS1]
          have hC : |(2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
              1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) / (3 * m)| ≤
              (1 / 4) * n1 * (4 : ℝ) ^ k := by
            have h3m : 0 < 3 * m := by linarith
            rw [abs_div, abs_of_pos h3m, div_le_iff₀ h3m]
            have hC1 : |2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) +
                1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))| ≤
                (9 / 4) * n1 * (4 : ℝ) ^ k :=
              (abs_add_le _ _).trans (by
                have e1 : |2 / 3 * ∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)| =
                    (2 / 3) * |∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)| := by
                  rw [abs_mul]; norm_num
                have e2 : |1 / 3 * ∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)| =
                    (1 / 3) * |∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)| := by
                  rw [abs_mul]; norm_num
                linarith [hSXY, hSY])
            have h9 : 9 ≤ 3 * m := by linarith
            have hn4 : 0 ≤ n1 * (4 : ℝ) ^ k := by positivity
            exact hC1.trans (by nlinarith)
          exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
            (by linarith)
        have hrhs : (11 / 2) * n1 * (4 : ℝ) ^ k ≤ (3 / 2) * (4 : ℝ) ^ (k + 1) * den := by
          rw [pow_succ]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
        exact hnum.trans hrhs
      have hzk : |zc (k + 1)| ≤ (3 / 2) * (4 : ℝ) ^ (k + 1) := by
        have hrec := (coeff_rec k).2.2
        have hmul : m * |zc (k + 1)| ≤ m * ((3 / 2) * (4 : ℝ) ^ (k + 1)) := by
          rw [← abs_of_pos (by positivity : 0 < m), ← abs_mul, hrec]
          have h1 : |-(2 / 3) * yc (k + 1) -
              2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
              1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))| ≤
              (2 / 3) * |yc (k + 1)| + (9 / 4) * n1 * (4 : ℝ) ^ k := by
            refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
            have ha : |-(2 / 3) * yc (k + 1)| = (2 / 3) * |yc (k + 1)| := by
              rw [abs_mul]; norm_num
            have hb : |2 / 3 * ∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)| =
                (2 / 3) * |∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)| := by
              rw [abs_mul]; norm_num
            have hc : |1 / 3 * ∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)| =
                (1 / 3) * |∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)| := by
              rw [abs_mul]; norm_num
            linarith [hSXY, hSY]
          have hmpos : 0 < m := by positivity
          have hp4 : (4 : ℝ) ^ (k + 1) = (4 : ℝ) ^ k * 4 := pow_succ 4 k
          rw [abs_of_pos hmpos]
          rw [hp4] at hyk ⊢
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hxk : |xc (k + 1)| ≤ (3 / 2) * (4 : ℝ) ^ (k + 1) := by
        have hrec := (coeff_rec k).1
        have hqk : |qc (k + 1)| ≤ (4 + 3 * n1) * (4 : ℝ) ^ k := by
          simp only [qc]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have hyz1 : |yc (k + 1) - zc (k + 1)| ≤ 12 * (4 : ℝ) ^ k :=
            (abs_sub _ _).trans (by rw [pow_succ] at hyk hzk; linarith)
          linarith [hS1]
        have hmul : (m + 2) * |xc (k + 1)| ≤ (m + 2) * ((3 / 2) * (4 : ℝ) ^ (k + 1)) := by
          have hm2p : 0 < m + 2 := by linarith
          have hrec' : (m + 2) * xc (k + 1) =
              -(∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) - 2 * qc (k + 1) := by
            simpa only [m, n1, show 2 * ((k : ℝ) + 1) + 1 + 2 = 2 * ((k : ℝ) + 1) + 3 by ring]
              using hrec
          rw [← abs_of_pos hm2p, ← abs_mul, hrec']
          have h1 : |-(∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) - 2 * qc (k + 1)| ≤
              |∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)| + 2 * |qc (k + 1)| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [abs_of_pos hm2p, pow_succ]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k, hSX]
        exact le_of_mul_le_mul_left hmul (by linarith)
      exact ⟨hxk, hyk, hzk⟩

def X0 (u : ℝ) : ℝ := ∑' k : ℕ, xc k * u ^ k
def Y0 (u : ℝ) : ℝ := ∑' k : ℕ, yc k * u ^ k
def Z0 (u : ℝ) : ℝ := ∑' k : ℕ, zc k * u ^ k
def IX0 (u : ℝ) : ℝ := ∑' k : ℕ, (xc k / ((k : ℝ) + 1)) * u ^ (k + 1)
def IY0 (u : ℝ) : ℝ := ∑' k : ℕ, (yc k / ((k : ℝ) + 1)) * u ^ (k + 1)
def phi0 (u : ℝ) : ℝ := (1 / 2) * ∑' k : ℕ, (zc k / ((k : ℝ) + 1)) * u ^ (k + 1)

/-- General helper: a real power series with `|c k| ≤ C * R⁻¹ ^ k` (`0 < R`) is `C^∞` on `(-R, R)`
and may be differentiated term-by-term there. -/
theorem powerSeries_smooth_deriv (c : ℕ → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hc : ∀ k, |c k| ≤ C * R⁻¹ ^ k) :
    ContDiffOn ℝ ∞ (fun u => ∑' k : ℕ, c k * u ^ k) (Ioo (-R) R) ∧
    ∀ u ∈ Ioo (-R) R,
      Summable (fun k : ℕ => c k * u ^ k) ∧
      HasDerivAt (fun v => ∑' k : ℕ, c k * v ^ k)
        (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * u ^ k) u := by
  have hmem : ∀ u ∈ Ioo (-R) R, |u| < R := fun u hu => abs_lt.mpr hu
  have hsum : ∀ u, |u| < R → Summable (fun k : ℕ => |c k| * |u| ^ k) := fun u hu => by
    have hq : R⁻¹ * |u| < 1 := by rw [inv_mul_lt_iff₀ hR]; linarith
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
    calc |c k| * |u| ^ k ≤ C * R⁻¹ ^ k * |u| ^ k := by gcongr; exact hc k
      _ = C * (R⁻¹ * |u|) ^ k := by rw [mul_pow]; ring
  have hfp : HasFPowerSeriesOnBall (fun u : ℝ => ∑' k : ℕ, c k * u ^ k)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal R) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hR, ?_⟩
    · refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr => ?_
      have hrR : (r : ℝ) < R :=
        (ENNReal.ofReal_lt_ofReal_iff hR).mp (by simpa [ENNReal.ofReal_coe_nnreal] using hr)
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (hsum r (by rw [abs_of_nonneg r.coe_nonneg]; exact hrR))
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
        mul_comm]
    · intro u hu
      have huR : |u| < R := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at hu
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hu
      simp only [zero_add]
      have hs : Summable (fun k : ℕ => c k * u ^ k) :=
        (hsum u huR).of_norm_bounded fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have heq : (fun k : ℕ => (FormalMultilinearSeries.ofScalars ℝ c k) fun _ => u) =
          fun k : ℕ => c k * u ^ k := by
        ext k; simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]
      rw [heq]; exact hs.hasSum
  have hball : ∀ u ∈ Ioo (-R) R, u ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := fun u hu => by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (hmem u hu)
  refine ⟨fun u hu =>
      ((hfp.analyticAt_of_mem (hball u hu)).contDiffAt.of_le le_top).contDiffWithinAt,
    fun u hu => ⟨(hsum u (hmem u hu)).of_norm_bounded fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow], ?_⟩⟩
  set r : ℝ := (|u| + R) / 2
  have hur : |u| < r := by simp [r]; linarith [hmem u hu]
  have hrR : r < R := by simp [r]; linarith [hmem u hu]
  have hr0 : 0 < r := (abs_nonneg u).trans_lt hur
  have hq : ‖R⁻¹ * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_lt_iff₀ hR, mul_one]; exact hrR
  have hdsum : Summable (fun k : ℕ => (C / r) * ((k : ℝ) * (R⁻¹ * r) ^ k)) :=
    (by simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq :
      Summable fun k : ℕ => (k : ℝ) * (R⁻¹ * r) ^ k).mul_left (C / r)
  have hd : HasDerivAt (fun v => ∑' k : ℕ, c k * v ^ k)
      (∑' k : ℕ, c k * ((k : ℝ) * u ^ (k - 1))) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k (v : ℝ) => c k * v ^ k)
      (g' := fun k (v : ℝ) => c k * ((k : ℝ) * v ^ (k - 1)))
      (t := Ioo (-r) r) (y₀ := u) hdsum isOpen_Ioo isPreconnected_Ioo
      (fun k v _ => by
        rcases k with _ | k
        · simpa using hasDerivAt_const v (c 0)
        · simpa [Nat.cast_succ] using (hasDerivAt_pow (k + 1) v).const_mul (c (k + 1)))
      (fun k v hv => ?_) (abs_lt.mp hur)
      ((hsum u (hmem u hu)).of_norm_bounded fun k => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
      (abs_lt.mp hur)
    have hvr : |v| ≤ r := le_of_lt (abs_lt.mpr hv)
    rcases k with _ | k
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
        show |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
      calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |v| ^ k)
          ≤ (C * R⁻¹ ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by
            gcongr; exact hc (k + 1)
        _ = (C / r) * (((k + 1 : ℕ) : ℝ) * (R⁻¹ * r) ^ (k + 1)) := by
            rw [mul_pow, pow_succ r]; field_simp
  have hs1 : Summable (fun k : ℕ => c k * ((k : ℝ) * u ^ (k - 1))) :=
    hdsum.of_norm_bounded fun k => by
      rcases k with _ | k
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
          show |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |u| ^ k)
            ≤ (C * R⁻¹ ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by
              exact mul_le_mul (hc (k + 1)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hur.le k) (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = (C / r) * (((k + 1 : ℕ) : ℝ) * (R⁻¹ * r) ^ (k + 1)) := by
              rw [mul_pow, pow_succ r]; field_simp
  have hsh : (∑' k : ℕ, c k * ((k : ℝ) * u ^ (k - 1))) =
      ∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * u ^ k := by
    rw [hs1.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    congr 1 with k; ring
  rwa [hsh] at hd

theorem series_smooth_and_deriv (c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k, |c k| ≤ C * (4 : ℝ) ^ k) :
    ContDiffOn ℝ ∞ (fun u => ∑' k : ℕ, c k * u ^ k) (Ioo (-1 / 4) (1 / 4)) ∧
    ∀ u ∈ Ioo (-1 / 4 : ℝ) (1 / 4),
      Summable (fun k : ℕ => c k * u ^ k) ∧
      HasDerivAt (fun v => ∑' k : ℕ, c k * v ^ k)
        (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * u ^ k) u := by
  simpa [neg_div] using powerSeries_smooth_deriv c C (1 / 4) hC (by norm_num)
    (by simpa using hc)

/-- Entire function `(exp t - 1) / t = ∑' k, t^k / (k + 1)!`. -/
def expDiv (t : ℝ) : ℝ := ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * t ^ k

theorem expDiv_smooth : ContDiff ℝ ∞ expDiv := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  set R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |(((k + 1).factorial : ℝ)⁻¹)| ≤ C * R⁻¹ ^ k := by
    have hs : Summable (fun k : ℕ => R ^ k / ((k + 1).factorial : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)))
        (Real.summable_pow_div_factorial R)
    refine ⟨∑' k : ℕ, R ^ k / ((k + 1).factorial : ℝ), tsum_nonneg fun _ => by positivity,
      fun k => ?_⟩
    have hle : R ^ k / ((k + 1).factorial : ℝ) ≤ ∑' m : ℕ, R ^ m / ((m + 1).factorial : ℝ) :=
      hs.le_tsum k fun _ _ => by positivity
    rw [abs_of_pos (by positivity), inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR k)]
    simpa [div_eq_inv_mul, mul_comm] using hle
  have hmem : t ∈ Ioo (-R) R := abs_lt.mp (by simp [R])
  exact ((powerSeries_smooth_deriv _ C R hC.1 hR hC.2).1 t hmem).contDiffAt
    (Ioo_mem_nhds hmem.1 hmem.2)

theorem mul_expDiv (t : ℝ) : t * expDiv t = Real.exp t - 1 := by
  have h1 : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    have heq : Real.exp t = ∑' k : ℕ, t ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [heq]; exact (Real.summable_pow_div_factorial t).hasSum
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  rw [← h2.tsum_eq, expDiv, ← tsum_mul_left]
  congr 1 with k
  rw [pow_succ', div_eq_mul_inv]
  ring

/-- Local smooth metric coefficient `h_0(u) = (exp(IX0(u)) - 1) / u` around `u = 0`. -/
def h0 (u : ℝ) : ℝ :=
  (∑' k : ℕ, (xc k / ((k : ℝ) + 1)) * u ^ k) * expDiv (IX0 u)

theorem mul_h0 (u : ℝ) : u * h0 u = Real.exp (IX0 u) - 1 := by
  have hux : u * (∑' k : ℕ, (xc k / ((k : ℝ) + 1)) * u ^ k) = IX0 u := by
    rw [IX0, ← tsum_mul_left]
    congr 1 with k
    rw [pow_succ']
    ring
  rw [h0, ← mul_assoc, hux, mul_expDiv]

theorem cauchy_prod_series (a b : ℕ → ℝ) (Ca Cb : ℝ) (_hCa : 0 ≤ Ca) (_hCb : 0 ≤ Cb)
    (ha : ∀ k, |a k| ≤ Ca * (4 : ℝ) ^ k) (hb : ∀ k, |b k| ≤ Cb * (4 : ℝ) ^ k)
    {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    (∑' k, a k * u ^ k) * (∑' k, b k * u ^ k) =
      ∑' k, (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * u ^ k := by
  have hu4 : 4 * |u| < 1 := by
    have : |u| < 1 / 4 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have hsa : Summable (fun k => ‖a k * u ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |a k| * |u| ^ k ≤ Ca * (4 : ℝ) ^ k * |u| ^ k := by gcongr; exact ha k
          _ = Ca * (4 * |u|) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hu4).mul_left Ca)
  have hsb : Summable (fun k => ‖b k * u ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |b k| * |u| ^ k ≤ Cb * (4 : ℝ) ^ k * |u| ^ k := by gcongr; exact hb k
          _ = Cb * (4 * |u|) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hu4).mul_left Cb)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f := fun k => a k * u ^ k) (g := fun k => b k * u ^ k) hsa hsb]
  congr 1 with k
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc a i * u ^ i * (b (k - i) * u ^ (k - i))
      = a i * b (k - i) * (u ^ i * u ^ (k - i)) := by ring
    _ = a i * b (k - i) * u ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]


theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f x = f y := by
  wlog hlt : x < y generalizing x y
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hy hx hgt).symm
  obtain ⟨c, _, hcm⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hlt
    (fun t ht => (hd t ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
  rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt)), zero_mul] at hcm
  linarith

theorem hasDerivAt_series_prim (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ (3 / 2) * (4 : ℝ) ^ k)
    {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    HasDerivAt (fun v => ∑' k : ℕ, (c k / ((k : ℝ) + 1)) * v ^ (k + 1))
      (∑' k : ℕ, c k * u ^ k) u := by
  have hc' : ∀ k, |c k / ((k : ℝ) + 1)| ≤ (3 / 2) * (4 : ℝ) ^ k := fun k => by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_div, abs_of_pos hk1]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hc k)
  have hd1 := (series_smooth_and_deriv _ (3 / 2) (by norm_num) hc').2 u hu
  have hsc := ((series_smooth_and_deriv c (3 / 2) (by norm_num) hc).2 u hu).1
  have hfn : (fun v => ∑' k : ℕ, (c k / ((k : ℝ) + 1)) * v ^ (k + 1)) =
      fun v => v * ∑' k : ℕ, (c k / ((k : ℝ) + 1)) * v ^ k := by
    ext v; rw [← tsum_mul_left]; congr 1 with k; rw [pow_succ']; ring
  rw [hfn]
  refine ((hasDerivAt_id u).mul hd1.2).congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [hsc.tsum_eq_zero_add, hd1.1.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, div_one, pow_zero, mul_one]
  rw [add_assoc]; congr 1
  have htm : u * (∑' k : ℕ, ((k : ℝ) + 1) *
      (c (k + 1) / (((k + 1 : ℕ) : ℝ) + 1)) * u ^ k) =
      ∑' k : ℕ, ((k : ℝ) + 1) * (c (k + 1) / ((k : ℝ) + 2)) * u ^ (k + 1) := by
    rw [← tsum_mul_left]; congr 1 with k; push_cast; rw [pow_succ]; ring
  have hs2 : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * (c (k + 1) / ((k : ℝ) + 2)) * u ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hsc).abs.of_norm_bounded fun k => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos hk1, abs_of_pos hk2]
      have hfr : ((k : ℝ) + 1) * (|c (k + 1)| / ((k : ℝ) + 2)) ≤ |c (k + 1)| := by
        rw [← mul_div_assoc, div_le_iff₀ hk2]; nlinarith [abs_nonneg (c (k + 1))]
      simpa only [abs_mul, abs_pow] using mul_le_mul_of_nonneg_right hfr (pow_nonneg (abs_nonneg u) (k + 1))
  rw [htm, ← ((summable_nat_add_iff 1).mpr hd1.1).tsum_add hs2]
  refine (tsum_congr fun k => ?_).symm
  push_cast
  have hne : (k : ℝ) + 1 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hne2 : (k : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hne, hne2]; ring

theorem isClosed_Icc_le {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsClosed {t ∈ Icc a b | f t ≤ g t} := by
  have h : {t ∈ Icc a b | f t ≤ g t} = Icc a b ∩ (fun t => g t - f t) ⁻¹' Ici 0 := by
    ext t; simp [sub_nonneg]
  rw [h]; exact (hg.sub hf).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

theorem hasDerivAt_sq (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
  simpa using hasDerivAt_pow 2 s

/-- The desingularized ODE identities satisfied by `(X0, Y0, Z0)` on `(-1/4, 1/4)`. -/
theorem series_lhs_eq (c : ℕ → ℝ) (a u : ℝ)
    (hs : Summable (fun k : ℕ => c k * u ^ k))
    (hds : Summable (fun k : ℕ => ((k : ℝ) + 1) * c (k + 1) * u ^ k)) :
    2 * u * (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * u ^ k) + a * (∑' k : ℕ, c k * u ^ k) =
      a * c 0 + ∑' k : ℕ, (2 * ((k : ℝ) + 1) + a) * c (k + 1) * u ^ (k + 1) := by
  rw [hs.tsum_eq_zero_add, pow_zero, mul_one, mul_add, ← add_assoc, add_comm (2 * u * _), add_assoc]
  congr 1
  have hds' : Summable (fun k : ℕ => 2 * ((k : ℝ) + 1) * c (k + 1) * u ^ (k + 1)) :=
    (hds.mul_left (2 * u)).congr fun k => by rw [pow_succ]; ring
  have hs' : Summable (fun k : ℕ => a * c (k + 1) * u ^ (k + 1)) :=
    (((summable_nat_add_iff 1).mpr hs).mul_left a).congr fun k => by ring
  rw [show 2 * u * (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * u ^ k) =
        ∑' k : ℕ, 2 * ((k : ℝ) + 1) * c (k + 1) * u ^ (k + 1) by
        rw [← tsum_mul_left]; congr 1 with k; rw [pow_succ]; ring,
    show a * (∑' k : ℕ, c (k + 1) * u ^ (k + 1)) =
        ∑' k : ℕ, a * c (k + 1) * u ^ (k + 1) by rw [← tsum_mul_left]; congr 1 with k; ring,
    ← hds'.tsum_add hs']
  congr 1 with k; ring

theorem deriv_summ_of_bound {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4))
    (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ (3 / 2) * (4 : ℝ) ^ k) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * c (k + 1) * u ^ k) := by
  have huabs : 4 * |u| < 1 := by
    have : |u| < 1 / 4 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  have hq : ‖4 * |u|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg u))]; exact huabs
  have hk : Summable (fun k : ℕ => (k : ℝ) * (4 * |u|) ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have hg : Summable (fun k : ℕ => 6 * (((k : ℝ) + 1) * (4 * |u|) ^ k)) :=
    ((hk.add (summable_geometric_of_lt_one (mul_nonneg (by norm_num) (abs_nonneg u))
      huabs)).congr fun k => by ring).mul_left 6
  refine hg.of_norm_bounded fun k => ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hk1]
  calc ((k : ℝ) + 1) * |c (k + 1)| * |u| ^ k
      ≤ ((k : ℝ) + 1) * ((3 / 2) * (4 : ℝ) ^ (k + 1)) * |u| ^ k := by gcongr; exact hc (k + 1)
    _ = 6 * (((k : ℝ) + 1) * (4 * |u|) ^ k) := by rw [pow_succ, mul_pow]; ring

theorem conv_summ_of_bound {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4))
    (a b : ℕ → ℝ) (Ca Cb : ℝ) (_hCa : 0 ≤ Ca) (_hCb : 0 ≤ Cb)
    (ha : ∀ k, |a k| ≤ Ca * (4 : ℝ) ^ k) (hb : ∀ k, |b k| ≤ Cb * (4 : ℝ) ^ k) :
    Summable (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * u ^ (k + 1)) := by
  have huabs : 4 * |u| < 1 := by
    have : |u| < 1 / 4 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  have hq : ‖4 * |u|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg u))]; exact huabs
  have hk : Summable (fun k : ℕ => (k : ℝ) * (4 * |u|) ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have hg : Summable (fun k : ℕ => Ca * Cb * |u| * (((k : ℝ) + 1) * (4 * |u|) ^ k)) :=
    ((hk.add (summable_geometric_of_lt_one (mul_nonneg (by norm_num) (abs_nonneg u))
      huabs)).congr fun k => by ring).mul_left (Ca * Cb * |u|)
  refine hg.of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
  have hcs : |∑ i ∈ Finset.range (k + 1), a i * b (k - i)| ≤
      Ca * Cb * ((k : ℝ) + 1) * (4 : ℝ) ^ k := by
    calc |∑ i ∈ Finset.range (k + 1), a i * b (k - i)|
        ≤ ∑ i ∈ Finset.range (k + 1), |a i| * |b (k - i)| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun i => a i * b (k - i)) (Finset.range (k + 1))
      _ ≤ ∑ i ∈ Finset.range (k + 1), Ca * Cb * (4 : ℝ) ^ k := Finset.sum_le_sum fun i hi => by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          calc |a i| * |b (k - i)|
              ≤ (Ca * (4 : ℝ) ^ i) * (Cb * (4 : ℝ) ^ (k - i)) :=
                mul_le_mul (ha i) (hb (k - i)) (abs_nonneg _) (mul_nonneg _hCa (by positivity))
            _ = Ca * Cb * ((4 : ℝ) ^ i * (4 : ℝ) ^ (k - i)) := by ring
            _ = Ca * Cb * (4 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
      _ = Ca * Cb * ((k : ℝ) + 1) * (4 : ℝ) ^ k := by
          simp [Finset.sum_const, Finset.card_range]; ring
  calc |∑ i ∈ Finset.range (k + 1), a i * b (k - i)| * (|u| ^ k * |u|)
      ≤ (Ca * Cb * ((k : ℝ) + 1) * (4 : ℝ) ^ k) * (|u| ^ k * |u|) := by gcongr
    _ = Ca * Cb * |u| * (((k : ℝ) + 1) * (4 * |u|) ^ k) := by rw [mul_pow]; ring

theorem germ_q_eq {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    (1 / 3) * (1 + u * (X0 u - Y0 u)) * (Y0 u - Z0 u) =
      qc 0 + ∑' k : ℕ, qc (k + 1) * u ^ (k + 1) ∧
    Summable (fun k : ℕ => qc (k + 1) * u ^ (k + 1)) := by
  have hx := ((series_smooth_and_deriv xc (3 / 2) (by norm_num) fun k => (coeff_bound k).1).2 u hu).1
  have hy := ((series_smooth_and_deriv yc (3 / 2) (by norm_num) fun k => (coeff_bound k).2.1).2 u hu).1
  have hz := ((series_smooth_and_deriv zc (3 / 2) (by norm_num) fun k => (coeff_bound k).2.2).2 u hu).1
  have hxy_b : ∀ k, |xc k - yc k| ≤ 3 * (4 : ℝ) ^ k := fun k =>
    (abs_sub _ _).trans (by linarith [(coeff_bound k).1, (coeff_bound k).2.1])
  have hyz_b : ∀ k, |yc k - zc k| ≤ 3 * (4 : ℝ) ^ k := fun k =>
    (abs_sub _ _).trans (by linarith [(coeff_bound k).2.1, (coeff_bound k).2.2])
  have hS1 : (X0 u - Y0 u) * (Y0 u - Z0 u) =
      ∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) * u ^ k := by
    rw [show X0 u - Y0 u = ∑' k : ℕ, (xc k - yc k) * u ^ k by
          rw [X0, Y0, ← hx.tsum_sub hy]; exact tsum_congr fun k => by ring,
        show Y0 u - Z0 u = ∑' k : ℕ, (yc k - zc k) * u ^ k by
          rw [Y0, Z0, ← hy.tsum_sub hz]; exact tsum_congr fun k => by ring]
    exact cauchy_prod_series _ _ 3 3 (by norm_num) (by norm_num) hxy_b hyz_b hu
  have hs1 := ((summable_nat_add_iff 1).mpr hy).sub ((summable_nat_add_iff 1).mpr hz)
  have hs2 := conv_summ_of_bound hu _ _ 3 3 (by norm_num) (by norm_num) hxy_b hyz_b
  have h1s := hs1.mul_left (1 / 3 : ℝ)
  have h2s := hs2.mul_left (1 / 3 : ℝ)
  have hstep : ∀ k : ℕ, (1 / 3 : ℝ) * ((yc (k + 1) * u ^ (k + 1) - zc (k + 1) * u ^ (k + 1))) +
      (1 / 3 : ℝ) * ((∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) * u ^ (k + 1)) =
      qc (k + 1) * u ^ (k + 1) := fun k => by unfold qc; ring
  refine ⟨?_, (h1s.add h2s).congr hstep⟩
  have hyz : Y0 u - Z0 u = (yc 0 - zc 0) +
      ∑' k : ℕ, (yc (k + 1) * u ^ (k + 1) - zc (k + 1) * u ^ (k + 1)) := by
    rw [Y0, Z0, hy.tsum_eq_zero_add, hz.tsum_eq_zero_add, pow_zero, mul_one, mul_one,
      add_sub_add_comm, ← ((summable_nat_add_iff 1).mpr hy).tsum_sub ((summable_nat_add_iff 1).mpr hz)]
  have huS1 : u * ((X0 u - Y0 u) * (Y0 u - Z0 u)) =
      ∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) * u ^ (k + 1) := by
    rw [hS1, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ]; ring
  calc (1 / 3) * (1 + u * (X0 u - Y0 u)) * (Y0 u - Z0 u)
      = (1 / 3) * (Y0 u - Z0 u) + (1 / 3) * (u * ((X0 u - Y0 u) * (Y0 u - Z0 u))) := by ring
    _ = qc 0 + ((1 / 3 : ℝ) * (∑' k : ℕ, (yc (k + 1) * u ^ (k + 1) - zc (k + 1) * u ^ (k + 1))) +
        (1 / 3 : ℝ) * (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) * u ^ (k + 1))) := by
        rw [huS1, hyz]; unfold qc; ring
    _ = qc 0 + ∑' k : ℕ, qc (k + 1) * u ^ (k + 1) := by
        congr 1; rw [← tsum_mul_left, ← tsum_mul_left, ← h1s.tsum_add h2s]; exact tsum_congr hstep

theorem germ_ode {u : ℝ} (hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    let q : ℝ := (1 / 3) * (1 + u * (X0 u - Y0 u)) * (Y0 u - Z0 u)
    HasDerivAt X0 (deriv X0 u) u ∧
    HasDerivAt Y0 (deriv Y0 u) u ∧
    HasDerivAt Z0 (deriv Z0 u) u ∧
    2 * u * deriv X0 u + 3 * X0 u = -u * X0 u ^ 2 - 2 * q ∧
    2 * u * deriv Y0 u + Y0 u = -u * Y0 u ^ 2 + q ∧
    2 * u * deriv Z0 u + Z0 u =
      -1 - (2 / 3) * Y0 u - (2 / 3) * u * X0 u * Y0 u - (1 / 3) * u * Y0 u ^ 2 := by
  have hx := (series_smooth_and_deriv xc (3 / 2) (by norm_num) fun k => (coeff_bound k).1).2 u hu
  have hy := (series_smooth_and_deriv yc (3 / 2) (by norm_num) fun k => (coeff_bound k).2.1).2 u hu
  have hz := (series_smooth_and_deriv zc (3 / 2) (by norm_num) fun k => (coeff_bound k).2.2).2 u hu
  change _ at hx hy hz
  have hdx : HasDerivAt X0 (∑' k : ℕ, ((k : ℝ) + 1) * xc (k + 1) * u ^ k) u := hx.2
  have hdy : HasDerivAt Y0 (∑' k : ℕ, ((k : ℝ) + 1) * yc (k + 1) * u ^ k) u := hy.2
  have hdz : HasDerivAt Z0 (∑' k : ℕ, ((k : ℝ) + 1) * zc (k + 1) * u ^ k) u := hz.2
  have hxy_b : ∀ k, |xc k - yc k| ≤ 3 * (4 : ℝ) ^ k := fun k =>
    (abs_sub _ _).trans (by linarith [(coeff_bound k).1, (coeff_bound k).2.1])
  have hyz_b : ∀ k, |yc k - zc k| ≤ 3 * (4 : ℝ) ^ k := fun k =>
    (abs_sub _ _).trans (by linarith [(coeff_bound k).2.1, (coeff_bound k).2.2])
  have hS1 : (X0 u - Y0 u) * (Y0 u - Z0 u) =
      ∑' k, (∑ i ∈ Finset.range (k + 1), (xc i - yc i) * (yc (k - i) - zc (k - i))) * u ^ k := by
    have h1 : X0 u - Y0 u = ∑' k, (xc k - yc k) * u ^ k := by
      rw [X0, Y0, ← hx.1.tsum_sub hy.1]; congr 1 with k; ring
    have h2 : Y0 u - Z0 u = ∑' k, (yc k - zc k) * u ^ k := by
      rw [Y0, Z0, ← hy.1.tsum_sub hz.1]; congr 1 with k; ring
    rw [h1, h2]
    exact cauchy_prod_series _ _ 3 3 (by norm_num) (by norm_num) hxy_b hyz_b hu
  have hSX : X0 u ^ 2 = ∑' k, (∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ k := by
    rw [sq, X0]
    exact cauchy_prod_series xc xc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
      (fun k => (coeff_bound k).1) (fun k => (coeff_bound k).1) hu
  have hSY : Y0 u ^ 2 = ∑' k, (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ k := by
    rw [sq, Y0]
    exact cauchy_prod_series yc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
      (fun k => (coeff_bound k).2.1) (fun k => (coeff_bound k).2.1) hu
  have hSXY : X0 u * Y0 u = ∑' k, (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ k :=
    cauchy_prod_series xc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
      (fun k => (coeff_bound k).1) (fun k => (coeff_bound k).2.1) hu
  -- Helper: shift `u * ∑' k, d k * u^k = ∑' k, d k * u^(k+1)` and assemble `2 u f' + a f`
  have hsS1 := conv_summ_of_bound hu _ _ 3 3 (by norm_num) (by norm_num) hxy_b hyz_b
  have hsSX := conv_summ_of_bound hu xc xc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
    (fun k => (coeff_bound k).1) (fun k => (coeff_bound k).1)
  have hsSY := conv_summ_of_bound hu yc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
    (fun k => (coeff_bound k).2.1) (fun k => (coeff_bound k).2.1)
  have hsSXY := conv_summ_of_bound hu xc yc (3 / 2) (3 / 2) (by norm_num) (by norm_num)
    (fun k => (coeff_bound k).1) (fun k => (coeff_bound k).2.1)
  have hys1 : Summable (fun k => yc (k + 1) * u ^ (k + 1)) := (summable_nat_add_iff 1).mpr hy.1
  have hzs1 : Summable (fun k => zc (k + 1) * u ^ (k + 1)) := (summable_nat_add_iff 1).mpr hz.1
  rcases germ_q_eq hu with ⟨hq_eq, hqs1⟩
  rcases coeff_zero with ⟨hx0, hy0, hz0⟩
  have hdx' := hdx.deriv; have hdy' := hdy.deriv; have hdz' := hdz.deriv
  refine ⟨hdx' ▸ hdx, hdy' ▸ hdy, hdz' ▸ hdz, ?_, ?_, ?_⟩
  · rw [hdx.deriv, hq_eq, hSX]
    have hlhs := series_lhs_eq xc 3 u hx.1 (deriv_summ_of_bound hu xc fun k => (coeff_bound k).1)
    change 2 * u * _ + 3 * X0 u = _ at hlhs
    rw [hlhs]
    have huSX : -u * (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ k) =
        ∑' k : ℕ, -(∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ (k + 1) := by
      rw [← tsum_mul_left]; congr 1 with k; rw [pow_succ]; ring
    have h2q : -(2 * ∑' k : ℕ, qc (k + 1) * u ^ (k + 1)) =
        ∑' k : ℕ, -(2 * (qc (k + 1) * u ^ (k + 1))) := by rw [← tsum_mul_left, ← tsum_neg]
    have hSXn : (∑' k : ℕ, -(∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ (k + 1)) =
        ∑' k : ℕ, -((∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ (k + 1)) :=
      tsum_congr fun k => by ring
    have hs1n : Summable (fun k : ℕ => -((∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ (k + 1))) := hsSX.neg
    have hs2n : Summable (fun k : ℕ => -(2 * (qc (k + 1) * u ^ (k + 1)))) := (hqs1.mul_left (2 : ℝ)).neg
    rw [huSX, hSXn, mul_add, sub_eq_add_neg, neg_add, ← add_assoc,
      add_comm (∑' k : ℕ, -((∑ i ∈ _, _) * _)) (-(2 * qc 0)), add_assoc, h2q, ← Summable.tsum_add (f := fun k : ℕ => -((∑ i ∈ Finset.range (k + 1), xc i * xc (k - i)) * u ^ (k + 1))) (g := fun k : ℕ => -(2 * (qc (k + 1) * u ^ (k + 1)))) hs1n hs2n]
    congr 1
    · simp [qc, hx0, hy0, hz0]; norm_num
    · congr 1 with k; rw [(coeff_rec k).1]; ring
  · rw [hdy.deriv, hq_eq, hSY]
    have hlhs := series_lhs_eq yc 1 u hy.1 (deriv_summ_of_bound hu yc fun k => (coeff_bound k).2.1)
    rw [one_mul, one_mul] at hlhs
    change 2 * u * _ + Y0 u = _ at hlhs
    rw [hlhs]
    have huSY : -u * (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ k) =
        ∑' k : ℕ, -((∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1)) := by
      rw [← tsum_mul_left]; congr 1 with k; rw [pow_succ]; ring
    rw [huSY, ← add_assoc, add_comm (∑' k : ℕ, -_), add_assoc, ← Summable.tsum_add (f := fun k : ℕ => -((∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1))) (g := fun k : ℕ => qc (k + 1) * u ^ (k + 1)) hsSY.neg hqs1]
    congr 1
    · simp [qc, hy0, hz0]; norm_num
    · congr 1 with k; rw [(coeff_rec k).2.1]; ring
  · rw [hdz.deriv]
    have hlhs := series_lhs_eq zc 1 u hz.1 (deriv_summ_of_bound hu zc fun k => (coeff_bound k).2.2)
    rw [one_mul, one_mul] at hlhs
    change 2 * u * _ + Z0 u = _ at hlhs
    rw [hlhs]
    have hy_sp : Y0 u = yc 0 + ∑' k, yc (k + 1) * u ^ (k + 1) := by
      rw [Y0, hy.1.tsum_eq_zero_add, pow_zero, mul_one]
    have huSXY : (2 / 3) * u * X0 u * Y0 u =
        ∑' k, (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1) := by
      rw [mul_assoc ((2 / 3) * u), hSXY, ← tsum_mul_left]; congr 1 with k; rw [pow_succ]; ring
    have huSY : (1 / 3) * u * Y0 u ^ 2 =
        ∑' k, (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1) := by
      rw [hSY, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ]; ring
    rw [huSXY, huSY, hy_sp]
    have hsA : Summable (fun k : ℕ => -(2 / 3) * (yc (k + 1) * u ^ (k + 1))) :=
      hys1.mul_left (-(2 / 3))
    have hsB : Summable (fun k : ℕ => -(2 / 3) *
        ((∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1))) :=
      hsSXY.mul_left (-(2 / 3))
    have hsC : Summable (fun k : ℕ => -(1 / 3) *
        ((∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1))) :=
      hsSY.mul_left (-(1 / 3))
    have hrhs : -1 - 2 / 3 * (yc 0 + ∑' k : ℕ, yc (k + 1) * u ^ (k + 1)) -
        (∑' k : ℕ, 2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1)) -
        (∑' k : ℕ, 1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1)) =
        (-1 - 2 / 3 * yc 0) +
          ∑' k : ℕ, (-(2 / 3) * yc (k + 1) -
            (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) * u ^ (k + 1) := by
      have hsum_eq : (∑' k : ℕ, (-(2 / 3) * yc (k + 1) -
            (2 / 3) * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) -
            (1 / 3) * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i))) * u ^ (k + 1)) =
          -(2 / 3) * (∑' k : ℕ, yc (k + 1) * u ^ (k + 1)) +
          -(2 / 3) * (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1)) +
          -(1 / 3) * (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1)) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add hsA hsB, ← Summable.tsum_add (hsA.add hsB) hsC]
        congr 1 with k; ring
      have e1 : (∑' k : ℕ, 2 / 3 * (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1)) =
          (2 / 3) * ∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), xc i * yc (k - i)) * u ^ (k + 1) := by
        rw [← tsum_mul_left]; congr 1 with k; ring
      have e2 : (∑' k : ℕ, 1 / 3 * (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1)) =
          (1 / 3) * ∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), yc i * yc (k - i)) * u ^ (k + 1) := by
        rw [← tsum_mul_left]; congr 1 with k; ring
      rw [hsum_eq, e1, e2]; ring
    rw [hrhs]
    congr 1
    · rw [hz0, hy0]; norm_num
    · exact tsum_congr fun k => by rw [(coeff_rec k).2.2]


/-! ### Part 2: Global smooth ODE extension on `(0, ∞)`, soliton conservation, and asymptotics -/

/-- State space `ℝ³ = (A, B, w)` as `Fin 3 → ℝ` (sup-norm `‖v‖ = max |v 0| (max |v 1| |v 2|)`). -/
abbrev Vec3 : Type := Fin 3 → ℝ

def mk3 (a b w : ℝ) : Vec3 := ![a, b, w]

def qVal (a b w : ℝ) : ℝ := (1 / 3) * (a - b) * (b - w)

def odeRHS (v : Vec3) : Vec3 :=
  let a := v 0; let b := v 1; let w := v 2
  let q := qVal a b w
  mk3 (-a ^ 2 - 2 * q) (-b ^ 2 + q) (-(2 / 3) * a * b - (1 / 3) * b ^ 2 - 1)

theorem odeRHS_smooth : ContDiff ℝ ∞ odeRHS := by
  have h0 : ContDiff ℝ ∞ (fun v : Vec3 => v 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ ∞ (fun v : Vec3 => v 1) := contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ ∞ (fun v : Vec3 => v 2) := contDiff_apply ℝ ℝ 2
  have hq : ContDiff ℝ ∞ (fun v : Vec3 => qVal (v 0) (v 1) (v 2)) :=
    (contDiff_const.mul (h0.sub h1)).mul (h1.sub h2)
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (h0.pow 2).neg.sub (contDiff_const.mul hq)
  · exact (h1.pow 2).neg.add hq
  · exact ((contDiff_const.mul h0).mul h1).sub (contDiff_const.mul (h1.pow 2)) |>.sub contDiff_const

/-- Soliton defect `I(A, B, w) = Ric_11 + A w - (R / 6 - 1)`. -/
def defectVal (a b w : ℝ) : ℝ :=
  2 * qVal a b w - 2 * a * b + a * w - (-(2 / 3) * a * b - (1 / 3) * b ^ 2 - 1)

/-- Exact differential conservation laws along any solution of `(A, B, w)' = odeRHS (A, B, w)`. -/
theorem hasDerivAt_defect_and_diff {A B w : ℝ → ℝ} {s : ℝ}
    (hA : HasDerivAt A (-(A s) ^ 2 - 2 * qVal (A s) (B s) (w s)) s)
    (hB : HasDerivAt B (-(B s) ^ 2 + qVal (A s) (B s) (w s)) s)
    (hw : HasDerivAt w (-(2 / 3) * A s * B s - (1 / 3) * (B s) ^ 2 - 1) s) :
    HasDerivAt (fun t => defectVal (A t) (B t) (w t))
      (-((A s + 2 * B s) / 3) * defectVal (A s) (B s) (w s)) s ∧
    HasDerivAt (fun t => A t - B t)
      (-(A s + 2 * B s - w s) * (A s - B s)) s := by
  have hq : HasDerivAt (fun t => qVal (A t) (B t) (w t))
      ((1 / 3) * (((-(A s) ^ 2 - 2 * qVal (A s) (B s) (w s)) -
          (-(B s) ^ 2 + qVal (A s) (B s) (w s))) * (B s - w s) +
        (A s - B s) * ((-(B s) ^ 2 + qVal (A s) (B s) (w s)) -
          (-(2 / 3) * A s * B s - (1 / 3) * (B s) ^ 2 - 1)))) s := by
    have h1 : HasDerivAt (fun t => (1 / 3 : ℝ) * ((A t - B t) * (B t - w t))) _ s :=
      (HasDerivAt.mul (hA.sub hB) (hB.sub hw)).const_mul (1 / 3 : ℝ)
    have h2 : (fun t => (1 / 3 : ℝ) * ((A t - B t) * (B t - w t))) = fun t => qVal (A t) (B t) (w t) := by
      ext t; simp only [qVal]; ring
    rwa [h2] at h1
  refine ⟨?_, ?_⟩
  · unfold defectVal
    have hd := ((((hq.const_mul 2).sub ((hA.const_mul 2).mul hB)).add (hA.mul hw)).sub
      ((((hA.const_mul (-(2 / 3))).mul hB).sub
        ((hB.pow 2).const_mul (1 / 3))).sub (hasDerivAt_const s (1 : ℝ))))
    exact hd.congr_deriv (by simp only [qVal]; ring)
  · exact (hA.sub hB).congr_deriv (by simp only [qVal]; ring)

/-- On `[0, 1/5]` (`u ∈ [0, 1/25]`), explicit bounds on `X0, Y0, Z0, IX0, IY0`. -/
theorem germ_bounds {u : ℝ} (hu : |u| ≤ 1 / 20) :
    -7 / 8 ≤ X0 u ∧ X0 u ≤ -1 / 8 ∧
    3 / 8 ≤ Y0 u ∧ Y0 u ≤ 9 / 8 ∧
    -15 / 8 ≤ Z0 u ∧ Z0 u ≤ -9 / 8 ∧
    |IX0 u| ≤ 3 / 32 ∧ (0 ≤ u → 0 ≤ IY0 u) ∧ IY0 u ≤ 3 / 32 := by
  have htail : ∀ (v : ℝ), |v| ≤ 1 / 20 → ∀ c : ℕ → ℝ,
      (∀ k, |c k| ≤ (3 / 2) * (4 : ℝ) ^ k) →
      |(∑' k : ℕ, c k * v ^ k) - c 0| ≤ 3 / 8 := fun v hv c hc => by
    have hv4 : v ∈ Ioo (-1 / 4 : ℝ) (1 / 4) :=
      ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
    have hs := ((series_smooth_and_deriv c (3 / 2) (by norm_num) hc).2 v hv4).1
    rw [hs.tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
    have hg : Summable (fun k : ℕ => (3 / 10 : ℝ) * (1 / 5 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ k : ℕ, |c (k + 1) * v ^ (k + 1)| ≤ (3 / 10 : ℝ) * (1 / 5 : ℝ) ^ k := fun k => by
      rw [abs_mul, abs_pow]
      calc |c (k + 1)| * |v| ^ (k + 1)
          ≤ (3 / 2) * (4 : ℝ) ^ (k + 1) * (1 / 20 : ℝ) ^ (k + 1) := by gcongr; exact hc (k + 1)
        _ = (3 / 10) * (1 / 5 : ℝ) ^ k := by
            calc (3 / 2 : ℝ) * (4 : ℝ) ^ (k + 1) * (1 / 20 : ℝ) ^ (k + 1)
            = (3 / 10) * ((4 : ℝ) * (1 / 20)) ^ k := by rw [pow_succ, pow_succ, mul_pow]; ring
          _ = (3 / 10) * (1 / 5 : ℝ) ^ k := by norm_num
    have hsn : Summable (fun k : ℕ => ‖c (k + 1) * v ^ (k + 1)‖) :=
      ((summable_nat_add_iff 1).mpr hs).norm
    calc |∑' k : ℕ, c (k + 1) * v ^ (k + 1)|
        ≤ ∑' k : ℕ, |c (k + 1) * v ^ (k + 1)| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, (3 / 10 : ℝ) * (1 / 5 : ℝ) ^ k :=
          (by simpa only [Real.norm_eq_abs] using hsn : Summable fun k : ℕ => |c (k + 1) * v ^ (k + 1)|).tsum_le_tsum hle hg
      _ = 3 / 8 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htx := htail u hu xc fun k => (coeff_bound k).1
  have hty := htail u hu yc fun k => (coeff_bound k).2.1
  have htz := htail u hu zc fun k => (coeff_bound k).2.2
  rcases coeff_zero with ⟨hx0, hy0, hz0⟩
  change |X0 u - xc 0| ≤ 3 / 8 at htx
  change |Y0 u - yc 0| ≤ 3 / 8 at hty
  change |Z0 u - zc 0| ≤ 3 / 8 at htz
  rw [hx0] at htx; rw [hy0] at hty; rw [hz0] at htz
  have hI_bound : ∀ c : ℕ → ℝ, (∀ k, |c k| ≤ (3 / 2) * (4 : ℝ) ^ k) →
      |∑' k, (c k / ((k : ℝ) + 1)) * u ^ (k + 1)| ≤ 3 / 32 := fun c hc => by
    have hg : Summable (fun k : ℕ => (3 / 40 : ℝ) * (1 / 5 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ k : ℕ, |(c k / ((k : ℝ) + 1)) * u ^ (k + 1)| ≤
        (3 / 40 : ℝ) * (1 / 5 : ℝ) ^ k := fun k => by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hck : |c k| / ((k : ℝ) + 1) ≤ (3 / 2) * (4 : ℝ) ^ k :=
        (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (hc k)
      calc |c k| / ((k : ℝ) + 1) * |u| ^ (k + 1)
          ≤ (3 / 2) * (4 : ℝ) ^ k * (1 / 20 : ℝ) ^ (k + 1) := by gcongr
        _ = (3 / 40) * (1 / 5 : ℝ) ^ k := by calc (3 / 2 : ℝ) * (4 : ℝ) ^ k * (1 / 20 : ℝ) ^ (k + 1)
          = (3 / 40) * ((4 : ℝ) * (1 / 20)) ^ k := by rw [pow_succ, mul_pow]; ring
        _ = (3 / 40) * (1 / 5 : ℝ) ^ k := by norm_num
    have hs : Summable (fun k : ℕ => |(c k / ((k : ℝ) + 1)) * u ^ (k + 1)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hg
    calc |∑' k, (c k / ((k : ℝ) + 1)) * u ^ (k + 1)|
        ≤ ∑' k, |(c k / ((k : ℝ) + 1)) * u ^ (k + 1)| := by
          have hsn : Summable (fun k : ℕ => ‖(c k / ((k : ℝ) + 1)) * u ^ (k + 1)‖) := hs.congr fun k => (Real.norm_eq_abs _).symm
          have hnt := norm_tsum_le_tsum_norm hsn
          rwa [Real.norm_eq_abs, tsum_congr fun k => Real.norm_eq_abs _] at hnt
      _ ≤ ∑' k : ℕ, (3 / 40 : ℝ) * (1 / 5 : ℝ) ^ k := hs.tsum_le_tsum hle hg
      _ = 3 / 32 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hIX := hI_bound xc fun k => (coeff_bound k).1
  have hIY := hI_bound yc fun k => (coeff_bound k).2.1
  have hIY_nonneg : 0 ≤ u → 0 ≤ IY0 u := fun hu0 => by
    have hId : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt IY0 (Y0 t) t := fun t ht =>
      hasDerivAt_series_prim yc (fun k => (coeff_bound k).2.1)
        ⟨by linarith [ht.1], by linarith [ht.2, (abs_le.mp hu).2]⟩
    have h00 : IY0 0 = 0 := by simp [IY0, zero_pow (Nat.succ_ne_zero _)]
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp [h00]
    obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope IY0 Y0 hupos
      (fun t ht => (hId t ht).continuousAt.continuousWithinAt)
      (fun t ht => hId t ⟨ht.1.le, ht.2.le⟩)
    rw [h00, sub_zero, sub_zero, eq_div_iff (ne_of_gt hupos)] at hcm
    have hcu : |c| ≤ 1 / 20 := by rw [abs_of_pos hc.1]; linarith [hc.2, (abs_le.mp hu).2]
    have hct := htail c hcu yc fun k => (coeff_bound k).2.1
    change |Y0 c - yc 0| ≤ 3 / 8 at hct; rw [hy0] at hct
    nlinarith [(abs_le.mp hct).1]
  exact ⟨by linarith [(abs_le.mp htx).1], by linarith [(abs_le.mp htx).2],
    by linarith [(abs_le.mp hty).1], by linarith [(abs_le.mp hty).2],
    by linarith [(abs_le.mp htz).1], by linarith [(abs_le.mp htz).2],
    hIX, hIY_nonneg, (le_abs_self _).trans hIY⟩

/-- Local solution `sol0 s = (1/s + s X0(s^2), s Y0(s^2), s Z0(s^2))` on `(0, 1/2)`. -/
def sol0 (s : ℝ) : Vec3 := mk3 (1 / s + s * X0 (s ^ 2)) (s * Y0 (s ^ 2)) (s * Z0 (s ^ 2))

theorem sol0_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt sol0 (odeRHS (sol0 s)) s := by
  have hu : s ^ 2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
  rcases germ_ode hu with ⟨hdx, hdy, hdz, heX, heY, heZ⟩
  have hs2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hne : s ≠ 0 := ne_of_gt hs.1
  have hdA : HasDerivAt (fun t => 1 / t + t * X0 (t ^ 2))
      (-(s ^ 2)⁻¹ + (1 * X0 (s ^ 2) + s * (deriv X0 (s ^ 2) * (2 * s)))) s := by
    have hi : HasDerivAt (fun t : ℝ => 1 / t) (-(s ^ 2)⁻¹) s := by simpa only [one_div] using hasDerivAt_inv hne
    exact hi.add ((hasDerivAt_id s).mul (HasDerivAt.comp (h := fun t : ℝ => t ^ 2) s hdx hs2))
  have hdB : HasDerivAt (fun t => t * Y0 (t ^ 2))
      (1 * Y0 (s ^ 2) + s * (deriv Y0 (s ^ 2) * (2 * s))) s :=
    (hasDerivAt_id s).mul (HasDerivAt.comp (h := fun t : ℝ => t ^ 2) s hdy hs2)
  have hdW : HasDerivAt (fun t => t * Z0 (t ^ 2))
      (1 * Z0 (s ^ 2) + s * (deriv Z0 (s ^ 2) * (2 * s))) s :=
    (hasDerivAt_id s).mul (HasDerivAt.comp (h := fun t : ℝ => t ^ 2) s hdz hs2)
  have hq : qVal (sol0 s 0) (sol0 s 1) (sol0 s 2) =
      (1 / 3) * (1 + s ^ 2 * (X0 (s ^ 2) - Y0 (s ^ 2))) * (Y0 (s ^ 2) - Z0 (s ^ 2)) := by
    simp only [qVal, sol0, mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  refine hasDerivAt_pi.mpr fun i => ?_
  have hv0 : sol0 s 0 = 1 / s + s * X0 (s ^ 2) := rfl
  have hv1 : sol0 s 1 = s * Y0 (s ^ 2) := rfl
  have hv2 : sol0 s 2 = s * Z0 (s ^ 2) := rfl
  fin_cases i
  · refine hdA.congr_deriv ?_
    change _ = -(sol0 s 0) ^ 2 - 2 * qVal (sol0 s 0) (sol0 s 1) (sol0 s 2)
    rw [hq, hv0]; field_simp [hne]; linear_combination 3 * s ^ 2 * heX
  · refine hdB.congr_deriv ?_
    change _ = -(sol0 s 1) ^ 2 + qVal (sol0 s 0) (sol0 s 1) (sol0 s 2)
    rw [hq, hv1]; linear_combination heY
  · refine hdW.congr_deriv ?_
    change _ = -(2 / 3) * sol0 s 0 * sol0 s 1 - (1 / 3) * (sol0 s 1) ^ 2 - 1
    rw [hv0, hv1]; have heZ' := congr_arg (fun r => s * r) heZ; field_simp [hne] at heZ' ⊢; linarith

/-- A priori trapping lemma: any ODE solution from `s₁ = 1/5` on `[s₁, T]` obeys
`0 < B s < A s < 1/s` and `-(26 * T + 1) < w s < -s`. -/
theorem pos_at_right_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfa : 0 < f a) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Ioo a b, 0 < f' t) :
    0 < f b := by
  obtain ⟨c, hcm, heq⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))] at heq
  linarith [mul_pos (hp c hcm) (sub_pos.mpr hab)]

theorem sol_w_lower {T t : ℝ} {v : ℝ → Vec3}
    (hw0 : -(1 / 2 : ℝ) < v (1 / 5) 2) (ht1 : (1 / 5 : ℝ) ≤ t) (htT : t ≤ T)
    (hcont : ContinuousOn v (Icc (1 / 5) T))
    (hd2 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun r => v r 2)
      (-(2 / 3) * v s 0 * v s 1 - (1 / 3) * (v s 1) ^ 2 - 1) (Icc (1 / 5) T) s)
    (hb : ∀ c ∈ Ioo (1 / 5 : ℝ) t, 0 < v c 1 ∧ v c 1 < v c 0 ∧ v c 0 < 1 / c) :
    -(26 * T + 1) < v t 2 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · linarith
  · obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope (fun r => v r 2)
      (fun r => -(2 / 3) * v r 0 * v r 1 - (1 / 3) * (v r 1) ^ 2 - 1) hlt
      (fun r hr => ((continuous_apply 2).comp_continuousOn hcont r
        ⟨hr.1, hr.2.trans htT⟩).mono fun x hx => ⟨hx.1, hx.2.trans htT⟩)
      (fun r hr => (hd2 r ⟨hr.1.le, hr.2.le.trans htT⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le htT)))
    rcases hb c hc with ⟨hBc, hBAc, hAc⟩
    have hA5 : v c 0 < 5 := hAc.trans_le (by rw [div_le_iff₀ (by linarith [hc.1])]; linarith [hc.1])
    have hge : -26 ≤ -(2 / 3) * v c 0 * v c 1 - (1 / 3) * (v c 1) ^ 2 - 1 := by
      nlinarith [sq_nonneg (v c 1)]
    rw [eq_div_iff (by linarith : t - 1 / 5 ≠ 0)] at hcm
    linarith [mul_le_mul_of_nonneg_right hge (by linarith : 0 ≤ t - 1 / 5)]

theorem sol_trapping_at_exit {T τ : ℝ} {v : ℝ → Vec3}
    (hτ_gt : (1 / 5 : ℝ) < τ) (hτ_le : τ ≤ T)
    (hinit : 0 < v (1 / 5) 1 ∧ v (1 / 5) 1 < v (1 / 5) 0 ∧ v (1 / 5) 0 < 5 ∧
      v (1 / 5) 2 < -(1 / 5) ∧ -(1 / 2 : ℝ) < v (1 / 5) 2)
    (hcont : ContinuousOn v (Icc (1 / 5) T))
    (hd0 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 0)
      (-(v s 0) ^ 2 - 2 * qVal (v s 0) (v s 1) (v s 2)) (Icc (1 / 5) T) s)
    (hd1 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 1)
      (-(v s 1) ^ 2 + qVal (v s 0) (v s 1) (v s 2)) (Icc (1 / 5) T) s)
    (hd2 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 2)
      (-(2 / 3) * v s 0 * v s 1 - (1 / 3) * (v s 1) ^ 2 - 1) (Icc (1 / 5) T) s)
    (hprev : ∀ t ∈ Ico (1 / 5 : ℝ) τ,
      0 < v t 1 ∧ v t 1 < v t 0 ∧ v t 0 < 1 / t ∧ v t 2 < -t) :
    0 < v τ 1 ∧ v τ 1 < v τ 0 ∧ v τ 0 < 1 / τ ∧ v τ 2 < -τ := by
  have hsub : Icc (1 / 5) τ ⊆ Icc (1 / 5) T := fun t ht => ⟨ht.1, ht.2.trans hτ_le⟩
  have hwτ : v τ 2 < -τ := by
    obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope (fun t => v t 2 + t)
      (fun t => -(2 / 3) * v t 0 * v t 1 - (1 / 3) * (v t 1) ^ 2) hτ_gt
      (fun t ht => (((continuous_apply 2).comp_continuousOn hcont t (hsub ht)).add
        continuousWithinAt_id).mono hsub)
      (fun t ht => (((hd2 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hτ_le))).add (hasDerivAt_id t)).congr_deriv (by ring))
    rcases hprev c ⟨hc.1.le, hc.2⟩ with ⟨hB, hBA, _, _⟩
    have hneg : -(2 / 3) * v c 0 * v c 1 - (1 / 3) * (v c 1) ^ 2 < 0 := by
      linarith [mul_pos (hB.trans hBA) hB, sq_nonneg (v c 1)]
    rw [eq_div_iff (by linarith : τ - 1 / 5 ≠ 0)] at hcm
    linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hτ_gt), hinit.2.2.2.1]
  have hBAτ : v τ 1 < v τ 0 := by
    let M : ℝ := 20 + 26 * T
    have hgt : 0 < Real.exp (M * τ) * (v τ 0 - v τ 1) :=
      pos_at_right_of_deriv_pos (f := fun t => Real.exp (M * t) * (v t 0 - v t 1))
        (f' := fun t => (M - (v t 0 + 2 * v t 1 - v t 2)) * Real.exp (M * t) * (v t 0 - v t 1))
        hτ_gt (mul_pos (Real.exp_pos _) (by linarith [hinit.2.1]))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (((continuous_apply 0).comp_continuousOn (hcont.mono hsub)).sub
            ((continuous_apply 1).comp_continuousOn (hcont.mono hsub))))
        (fun t ht => by
          have hmem : Icc (1 / 5) T ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hτ_le)
          have hdiff : HasDerivAt (fun r => v r 0 - v r 1)
              (-(v t 0 + 2 * v t 1 - v t 2) * (v t 0 - v t 1)) t :=
            (hasDerivAt_defect_and_diff
              (A := fun r => v r 0) (B := fun r => v r 1) (w := fun r => v r 2) (s := t)
              ((hd0 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt hmem)
              ((hd1 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt hmem)
              ((hd2 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt hmem)).2
          have hexp : HasDerivAt (fun r => Real.exp (M * r)) (Real.exp (M * t) * M) t :=
            HasDerivAt.exp (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul M)
          exact (hexp.mul hdiff).congr_deriv (by
            change Real.exp (M * t) * M * (v t 0 - v t 1) +
              Real.exp (M * t) * (-(v t 0 + 2 * v t 1 - v t 2) * (v t 0 - v t 1)) = _
            ring))
        (fun c hc => by
          rcases hprev c ⟨hc.1.le, hc.2⟩ with ⟨_, hBA, hA, _⟩
          have hA5 : v c 0 < 5 := hA.trans_le (by rw [div_le_iff₀ (by linarith [hc.1])]; linarith [hc.1])
          have hwc : -(26 * T + 1) < v c 2 := sol_w_lower hinit.2.2.2.2 hc.1.le
            (hc.2.le.trans hτ_le) hcont hd2 fun r hr =>
              let hp := hprev r ⟨hr.1.le, hr.2.trans hc.2⟩; ⟨hp.1, hp.2.1, hp.2.2.1⟩
          exact mul_pos (mul_pos (by change 0 < 20 + 26 * T - _; linarith) (Real.exp_pos _))
            (sub_pos.mpr hBA))
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos (M * τ))).mp hgt)
  have hBτ : 0 < v τ 1 := by
    have hgt : 0 < Real.exp (5 * τ) * v τ 1 :=
      pos_at_right_of_deriv_pos (f := fun t => Real.exp (5 * t) * v t 1)
        (f' := fun t => Real.exp (5 * t) * ((5 - v t 1) * v t 1 + qVal (v t 0) (v t 1) (v t 2)))
        hτ_gt (mul_pos (Real.exp_pos _) hinit.1)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((continuous_apply 1).comp_continuousOn (hcont.mono hsub)))
        (fun t ht => by
          have hmem : Icc (1 / 5) T ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hτ_le)
          have hexp : HasDerivAt (fun r => Real.exp (5 * r)) (Real.exp (5 * t) * 5) t :=
            HasDerivAt.exp (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (5 : ℝ))
          have h1 : HasDerivAt (fun r => v r 1)
              (-(v t 1) ^ 2 + qVal (v t 0) (v t 1) (v t 2)) t :=
            (hd1 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt hmem
          exact (hexp.mul h1).congr_deriv (by
            change Real.exp (5 * t) * 5 * v t 1 +
              Real.exp (5 * t) * (-(v t 1) ^ 2 + qVal (v t 0) (v t 1) (v t 2)) = _
            ring))
        (fun c hc => by
          rcases hprev c ⟨hc.1.le, hc.2⟩ with ⟨hB, hBA, hA, hw⟩
          have hB5 : v c 1 < 5 := (hBA.trans hA).trans_le
            (by rw [div_le_iff₀ (by linarith [hc.1])]; linarith [hc.1])
          have hqp : 0 < qVal (v c 0) (v c 1) (v c 2) :=
            mul_pos (mul_pos (by norm_num) (sub_pos.mpr hBA)) (by linarith [hc.1])
          exact mul_pos (Real.exp_pos _) (add_pos (mul_pos (sub_pos.mpr hB5) hB) hqp))
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (5 * τ))).mp hgt
  have hAτ : v τ 0 < 1 / τ := by
    have hAp : ∀ t ∈ Icc (1 / 5) τ, 0 < v t 0 := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hBτ.trans hBAτ
      · exact (hprev t ⟨ht.1, hlt⟩).1.trans (hprev t ⟨ht.1, hlt⟩).2.1
    have hgt : 0 < (v τ 0)⁻¹ - τ :=
      pos_at_right_of_deriv_pos (f := fun t => (v t 0)⁻¹ - t)
        (f' := fun t => 2 * qVal (v t 0) (v t 1) (v t 2) / v t 0 ^ 2) hτ_gt
        (sub_pos.mpr (by
          rw [← one_div, lt_div_iff₀ (by linarith [hinit.1, hinit.2.1])]
          linarith [hinit.2.2.1]))
        ((((continuous_apply 0).comp_continuousOn (hcont.mono hsub)).inv₀
          fun t ht => ne_of_gt (hAp t ht)).sub continuousOn_id)
        (fun t ht => by
          have hmem : Icc (1 / 5) T ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hτ_le)
          have hne0 : v t 0 ≠ 0 := ne_of_gt (hAp t ⟨ht.1.le, ht.2.le⟩)
          have h2 : v t 0 ^ 2 ≠ 0 := pow_ne_zero 2 hne0
          have h0 : HasDerivAt (fun r => v r 0)
              (-(v t 0) ^ 2 - 2 * qVal (v t 0) (v t 1) (v t 2)) t :=
            (hd0 t ⟨ht.1.le, ht.2.le.trans hτ_le⟩).hasDerivAt hmem
          exact ((h0.inv hne0).sub (hasDerivAt_id t)).congr_deriv
            (by field_simp [h2]; ring))
        (fun c hc => by
          rcases hprev c ⟨hc.1.le, hc.2⟩ with ⟨hB, hBA, _, hw⟩
          have hqp : 0 < qVal (v c 0) (v c 1) (v c 2) :=
            mul_pos (mul_pos (by norm_num) (sub_pos.mpr hBA)) (by linarith [hc.1])
          exact div_pos (mul_pos (by norm_num) hqp) (sq_pos_of_pos (hB.trans hBA)))
    have hlt : τ < 1 / v τ 0 := by rw [one_div]; exact sub_pos.mp hgt
    have hap : 0 < v τ 0 := hAp τ ⟨hτ_gt.le, le_rfl⟩
    rw [lt_div_iff₀ hap] at hlt
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hBτ, hBAτ, hAτ, hwτ⟩

theorem sol_trapping {T : ℝ} (_hT : (1 / 5 : ℝ) ≤ T) {v : ℝ → Vec3}
    (hv0 : v (1 / 5) = sol0 (1 / 5))
    (hd : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v (odeRHS (v s)) (Icc (1 / 5) T) s) :
    ∀ s ∈ Icc (1 / 5 : ℝ) T,
      0 < v s 1 ∧ v s 1 < v s 0 ∧ v s 0 < 1 / s ∧
      -(26 * T + 1) < v s 2 ∧ v s 2 < -s := by
  have hgb := germ_bounds (u := (1 / 5 : ℝ) ^ 2) (by norm_num)
  have hinit : 0 < v (1 / 5) 1 ∧ v (1 / 5) 1 < v (1 / 5) 0 ∧ v (1 / 5) 0 < 5 ∧
      v (1 / 5) 2 < -(1 / 5) ∧ -(1 / 2 : ℝ) < v (1 / 5) 2 := by
    rw [hv0]; simp only [sol0, mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by nlinarith [hgb.2.2.1], by nlinarith [hgb.1, hgb.2.2.2.1],
      by nlinarith [hgb.2.1], by nlinarith [hgb.2.2.2.2.2.1], by nlinarith [hgb.2.2.2.2.1]⟩
  have hcont : ContinuousOn v (Icc (1 / 5) T) := fun s hs => (hd s hs).continuousWithinAt
  have hd0 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 0)
      (-(v s 0) ^ 2 - 2 * qVal (v s 0) (v s 1) (v s 2)) (Icc (1 / 5) T) s := fun s hs => by
    simpa [odeRHS, mk3] using (hasDerivWithinAt_pi.mp (hd s hs)) 0
  have hd1 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 1)
      (-(v s 1) ^ 2 + qVal (v s 0) (v s 1) (v s 2)) (Icc (1 / 5) T) s := fun s hs => by
    simpa [odeRHS, mk3] using (hasDerivWithinAt_pi.mp (hd s hs)) 1
  have hd2 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt (fun t => v t 2)
      (-(2 / 3) * v s 0 * v s 1 - (1 / 3) * (v s 1) ^ 2 - 1) (Icc (1 / 5) T) s := fun s hs => by
    simpa [odeRHS, mk3] using (hasDerivWithinAt_pi.mp (hd s hs)) 2
  -- First-exit time argument on `P t : 0 < B t ∧ B t < A t ∧ A t < 1/t ∧ w t < -t`
  let bad : Set ℝ := {t ∈ Icc (1 / 5 : ℝ) T |
    ¬ (0 < v t 1 ∧ v t 1 < v t 0 ∧ v t 0 < 1 / t ∧ v t 2 < -t)}
  have hgood : ∀ s ∈ Icc (1 / 5 : ℝ) T,
      0 < v s 1 ∧ v s 1 < v s 0 ∧ v s 0 < 1 / s ∧ v s 2 < -s := by
    by_contra hnot
    simp only [not_forall] at hnot
    rcases hnot with ⟨s_bad, hs_bad, hnb⟩
    have hs_mem : s_bad ∈ bad := ⟨hs_bad, hnb⟩
    have hne : bad.Nonempty := ⟨s_bad, hs_mem⟩
    have hbdd : BddBelow bad := ⟨1 / 5, fun t ht => ht.1.1⟩
    set τ := sInf bad
    have hτ_ge : (1 / 5 : ℝ) ≤ τ := le_csInf hne fun t ht => ht.1.1
    have hτ_le : τ ≤ T := (csInf_le hbdd hs_mem).trans hs_bad.2
    have hτ_mem : τ ∈ Icc (1 / 5 : ℝ) T := ⟨hτ_ge, hτ_le⟩
    have hbad_closed : IsClosed bad := by
      -- Direct: `bad` is closed as `Icc ∩ (open good on Icc)ᶜ`
      have h1 := isClosed_Icc_le (g := fun _ => (0 : ℝ)) ((continuous_apply 1).comp_continuousOn hcont) continuousOn_const
      have h2 := isClosed_Icc_le ((continuous_apply 0).comp_continuousOn hcont)
        ((continuous_apply 1).comp_continuousOn hcont)
      have h3 := isClosed_Icc_le (f := fun t => (1 : ℝ) / t)
        (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) ht.1))
        ((continuous_apply 0).comp_continuousOn hcont)
      have h4 := isClosed_Icc_le (f := fun t => -t) continuousOn_id.neg
        ((continuous_apply 2).comp_continuousOn hcont)
      convert ((h1.union h2).union h3).union h4 using 1
      ext t; constructor
      · rintro ⟨ht, hnot⟩
        by_cases c1 : v t 1 ≤ 0; · exact Or.inl (Or.inl (Or.inl ⟨ht, c1⟩))
        by_cases c2 : v t 0 ≤ v t 1; · exact Or.inl (Or.inl (Or.inr ⟨ht, c2⟩))
        by_cases c3 : 1 / t ≤ v t 0; · exact Or.inl (Or.inr ⟨ht, c3⟩)
        by_cases c4 : -t ≤ v t 2; · exact Or.inr ⟨ht, c4⟩
        exact False.elim (hnot ⟨lt_of_not_ge c1, lt_of_not_ge c2, lt_of_not_ge c3, lt_of_not_ge c4⟩)
      · rintro (((⟨ht, c⟩ | ⟨ht, c⟩) | ⟨ht, c⟩) | ⟨ht, c⟩) <;>
          (dsimp only [Function.comp_apply, id_eq] at c; exact ⟨ht, fun ⟨a, b, d, e⟩ => by linarith⟩)
    have hτ_bad : τ ∈ bad := hbad_closed.csInf_mem hne hbdd
    clear hbad_closed hs_mem hnb hs_bad
    have hτ_gt : (1 / 5 : ℝ) < τ := lt_of_le_of_ne hτ_ge fun heq => by
      rw [← heq] at hτ_bad
      exact hτ_bad.2 ⟨hinit.1, hinit.2.1, by norm_num; exact hinit.2.2.1, hinit.2.2.2.1⟩
    have hprev : ∀ t ∈ Ico (1 / 5 : ℝ) τ,
        0 < v t 1 ∧ v t 1 < v t 0 ∧ v t 0 < 1 / t ∧ v t 2 < -t := fun t ht => by
      by_contra hf
      exact ht.2.not_ge (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hτ_le⟩, hf⟩)
    exact hτ_bad.2 (sol_trapping_at_exit hτ_gt hτ_le hinit hcont hd0 hd1 hd2 hprev)
  intro s hs
  rcases hgood s hs with ⟨hB, hBA, hA, hw⟩
  exact ⟨hB, hBA, hA, sol_w_lower hinit.2.2.2.2 hs.1 hs.2 hcont hd2 fun c hc =>
    let hp := hgood c ⟨hc.1.le, hc.2.le.trans hs.2⟩; ⟨hp.1, hp.2.1, hp.2.2.1⟩, hw⟩

/-- Uniform-step Picard-Lindelof extension: for every `T ≥ 1/5`, there exists a solution `v` on
`[1/5, T]` with `v (1/5) = sol0 (1/5)`. -/
theorem exists_sol_on_Icc (T : ℝ) (hT : (1 / 5 : ℝ) ≤ T) :
    ∃ v : ℝ → Vec3, v (1 / 5) = sol0 (1 / 5) ∧
      ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v (odeRHS (v s)) (Icc (1 / 5) T) s := by
  set B : ℝ := 26 * T + 7
  have hBpos : 0 < B := by linarith
  -- Compact box `closedBall 0 (B + 1)` contains the 1-neighborhood of `closedBall 0 B`
  have hKc : IsCompact (Metric.closedBall (0 : Vec3) (B + 1)) := isCompact_closedBall 0 (B + 1)
  have hKx : Convex ℝ (Metric.closedBall (0 : Vec3) (B + 1)) := convex_closedBall 0 (B + 1)
  obtain ⟨K, hKlip⟩ : ∃ K : NNReal, LipschitzOnWith K odeRHS
      (Metric.closedBall (0 : Vec3) (B + 1)) := by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      (odeRHS_smooth.continuous_fderiv (by norm_num)).continuousOn
    refine ⟨Real.toNNReal (max M 0), ?_⟩
    exact hKx.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (odeRHS_smooth.differentiable (by norm_num)).differentiableAt)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right M 0)]
        exact (hM x hx).trans (le_max_left M 0))
  obtain ⟨L0, hLb⟩ := hKc.exists_bound_of_continuousOn odeRHS_smooth.continuous.continuousOn
  set L : NNReal := ⟨max L0 1, by positivity⟩
  set δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  have hLδ : (L : ℝ) * δ ≤ 1 := by
    simp only [δ]; rw [mul_one_div, div_le_one (by positivity)]; linarith [L.coe_nonneg]
  -- By induction on `m : ℕ`, construct a solution on `[1/5, min T (1/5 + m * δ)]`
  have hstep : ∀ m : ℕ, ∃ v : ℝ → Vec3, v (1 / 5) = sol0 (1 / 5) ∧
      ∀ s ∈ Icc (1 / 5 : ℝ) (min T (1 / 5 + (m : ℝ) * δ)),
        HasDerivWithinAt v (odeRHS (v s))
          (Icc (1 / 5) (min T (1 / 5 + (m : ℝ) * δ))) s := by
    intro m
    induction m with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, min_eq_right hT]
      exact ⟨sol0, rfl, fun s hs => by
        obtain rfl : s = 1 / 5 := le_antisymm hs.2 hs.1
        exact (sol0_hasDerivAt (by norm_num)).hasDerivWithinAt⟩
    | succ m ih =>
      rcases ih with ⟨v, hv0, hvd⟩
      set t1 : ℝ := min T (1 / 5 + (m : ℝ) * δ)
      set t2 : ℝ := min T (1 / 5 + ((m + 1 : ℕ) : ℝ) * δ)
      have ht1_ge : (1 / 5 : ℝ) ≤ t1 := le_min hT (by linarith [mul_nonneg m.cast_nonneg hδpos.le])
      have ht12 : t1 ≤ t2 := min_le_min_left T (by push_cast; linarith)
      rcases eq_or_lt_of_le ht12 with heq | hlt
      · exact ⟨v, hv0, heq ▸ hvd⟩
      have ht2_sub : t2 - t1 ≤ δ := by
        have ht1_eq : t1 = 1 / 5 + (m : ℝ) * δ :=
          min_eq_right (by by_contra h; have : t1 = T := min_eq_left (le_of_not_ge h); linarith [min_le_left T (1 / 5 + ((m + 1 : ℕ) : ℝ) * δ)])
        have ht2_le : t2 ≤ 1 / 5 + ((m + 1 : ℕ) : ℝ) * δ := min_le_right _ _
        rw [ht1_eq]; push_cast at ht2_le; linarith
      -- `v t1` lies in `closedBall 0 B` by `sol_trapping`
      have htrap := sol_trapping ht1_ge hv0 hvd t1 ⟨ht1_ge, le_rfl⟩
      have hvt1_ball : v t1 ∈ Metric.closedBall (0 : Vec3) B := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBpos.le]
        intro i
        have h15 : 1 / t1 ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
        have ht1T : t1 ≤ T := min_le_left _ _
        have h15 : 1 / t1 ≤ 5 := by rw [div_le_iff₀ (by linarith [ht1_ge])]; linarith [ht1_ge]
        have hBdef : B = 26 * T + 7 := rfl
        fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, abs_le] <;>
          constructor <;> linarith [htrap.1, htrap.2.1, htrap.2.2.1, htrap.2.2.2.1, htrap.2.2.2.2, h15, ht1T, hBdef, hT, ht1_ge]
      have hsub_ball : Metric.closedBall (v t1) 1 ⊆ Metric.closedBall (0 : Vec3) (B + 1) :=
        fun x hx => by
          rw [Metric.mem_closedBall] at hx hvt1_ball ⊢
          have hx1 : dist x (v t1) ≤ 1 := by simpa using hx
          linarith [dist_triangle x (v t1) 0]
      have hpl : IsPicardLindelof (fun _ : ℝ => odeRHS)
          (⟨t1, le_rfl, ht12⟩ : Icc t1 t2) (v t1) 1 0 L K :=
        { lipschitzOnWith := fun _ _ => hKlip.mono hsub_ball
          continuousOn := fun _ _ => continuousOn_const
          norm_le := fun _ _ x hx => (hLb x (hsub_ball hx)).trans (le_max_left L0 1)
          mul_max_le := by
            simp only [NNReal.coe_one, NNReal.coe_zero, sub_self, sub_zero,
              max_eq_left (sub_nonneg.mpr ht12)]
            exact (mul_le_mul_of_nonneg_left ht2_sub L.coe_nonneg).trans hLδ }
      obtain ⟨w, hw0, hwd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      refine ⟨fun s => if s ≤ t1 then v s else w s, by dsimp only; rw [if_pos ht1_ge, hv0], fun s hs => ?_⟩
      rcases lt_trichotomy s t1 with hslt | rfl | hsgt
      · have h1 := hvd s ⟨hs.1, hslt.le⟩
        have hev : (fun r => if r ≤ t1 then v r else w r) =ᶠ[𝓝[Icc (1 / 5) t2] s] v :=
          eventually_nhdsWithin_of_eventually_nhds
            ((eventually_lt_nhds hslt).mono fun r hr => if_pos hr.le)
        have h2 : HasDerivWithinAt v (odeRHS (v s)) (Icc (1 / 5) t2) s :=
          (hasDerivWithinAt_congr_set (by
            filter_upwards [Iio_mem_nhds hslt] with r (hr : r < t1)
            exact propext ⟨fun ⟨a, _⟩ => ⟨a, hr.le.trans ht12⟩, fun ⟨a, _⟩ => ⟨a, hr.le⟩⟩)).mp h1
        dsimp only; rw [if_pos hslt.le]; exact h2.congr_of_eventuallyEq hev (if_pos hslt.le)
      · -- Glue left derivative from `v` and right derivative from `w` at `s = t1`
        have hl : HasDerivWithinAt (fun r => if r ≤ t1 then v r else w r)
            (odeRHS (v t1)) (Icc (1 / 5) t1) t1 :=
          (hvd t1 ⟨ht1_ge, le_rfl⟩).congr (fun r hr => if_pos hr.2) (if_pos le_rfl)
        have hr : HasDerivWithinAt (fun r => if r ≤ t1 then v r else w r)
            (odeRHS (v t1)) (Icc t1 t2) t1 :=
          have hw0' : w t1 = v t1 := hw0
          (hw0' ▸ hwd t1 ⟨le_rfl, ht12⟩).congr
            (fun r hr => if h : r ≤ t1 then by rw [if_pos h, le_antisymm h hr.1, hw0'] else if_neg h)
            ((if_pos le_rfl).trans hw0'.symm)
        simpa only [if_pos le_rfl, Icc_union_Icc_eq_Icc ht1_ge ht12] using hl.union hr
      · have h1 := hwd s ⟨hsgt.le, hs.2⟩
        have hev : (fun r => if r ≤ t1 then v r else w r) =ᶠ[𝓝[Icc (1 / 5) t2] s] w :=
          eventually_nhdsWithin_of_eventually_nhds
            ((eventually_gt_nhds hsgt).mono fun r hr => if_neg hr.not_ge)
        have h2 : HasDerivWithinAt w (odeRHS (w s)) (Icc (1 / 5) t2) s :=
          (hasDerivWithinAt_congr_set (by
            filter_upwards [Ioi_mem_nhds hsgt] with r (hr : t1 < r)
            exact propext ⟨fun ⟨_, b⟩ => ⟨ht1_ge.trans hr.le, b⟩, fun ⟨_, b⟩ => ⟨hr.le, b⟩⟩)).mp h1
        dsimp only; rw [if_neg hsgt.not_ge]; exact h2.congr_of_eventuallyEq hev (if_neg hsgt.not_ge)
  obtain ⟨m, hm⟩ := exists_nat_gt ((T - 1 / 5) / δ)
  have hmin : min T (1 / 5 + (m : ℝ) * δ) = T :=
    min_eq_left (by have := (div_lt_iff₀ hδpos).mp hm; linarith)
  simpa only [hmin] using hstep m

/-- Uniqueness of ODE solutions on `[1/5, T]` starting at `sol0 (1/5)`. -/
theorem sol_unique_on_Icc {T : ℝ} (hT : (1 / 5 : ℝ) ≤ T) {v₁ v₂ : ℝ → Vec3}
    (h10 : v₁ (1 / 5) = sol0 (1 / 5)) (h20 : v₂ (1 / 5) = sol0 (1 / 5))
    (hd1 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v₁ (odeRHS (v₁ s)) (Icc (1 / 5) T) s)
    (hd2 : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v₂ (odeRHS (v₂ s)) (Icc (1 / 5) T) s) :
    EqOn v₁ v₂ (Icc (1 / 5) T) := by
  set R : ℝ := 26 * T + 7
  have hR : 0 < R := by linarith
  have hKc : IsCompact (Metric.closedBall (0 : Vec3) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (odeRHS_smooth.continuous_fderiv (by simp)).continuousOn
  have hlip : LipschitzOnWith (Real.toNNReal (max M 0)) odeRHS (Metric.closedBall 0 R) :=
    (convex_closedBall 0 R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (odeRHS_smooth.differentiable (by norm_num)).differentiableAt)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right M 0)]
        exact (hM x hx).trans (le_max_left M 0))
  have hmem : ∀ (v : ℝ → Vec3), v (1 / 5) = sol0 (1 / 5) →
      (∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v (odeRHS (v s)) (Icc (1 / 5) T) s) →
      ∀ s ∈ Ico (1 / 5 : ℝ) T, v s ∈ Metric.closedBall (0 : Vec3) R := fun v hv0 hdv s hs => by
    have ht := sol_trapping hT hv0 hdv s ⟨hs.1, hs.2.le⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    have h15 : 1 / s ≤ 5 := by rw [div_le_iff₀ (by linarith [hs.1])]; linarith [hs.1]
    have hRdef : R = 26 * T + 7 := rfl
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, abs_le] <;>
      constructor <;> linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, h15, hs.1, hs.2, hRdef, hT]
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ : ℝ => odeRHS)
    (s := fun _ : ℝ => Metric.closedBall (0 : Vec3) R)
    (fun _ _ => hlip)
    (fun s hs => (hd1 s hs).continuousWithinAt)
    (fun s hs => ((hd1 s ⟨hs.1, hs.2.le⟩).mono fun r hr => ⟨hs.1.trans hr.1, hr.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hs.2))
    (hmem v₁ h10 hd1)
    (fun s hs => (hd2 s hs).continuousWithinAt)
    (fun s hs => ((hd2 s ⟨hs.1, hs.2.le⟩).mono fun r hr => ⟨hs.1.trans hr.1, hr.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hs.2))
    (hmem v₂ h20 hd2)
    (h10.trans h20.symm)

/-- Global ODE solution on `(0, ∞)` agreeing with `sol0` on `(0, 1/2)`. -/
def solG (s : ℝ) : Vec3 :=
  if h : (1 / 5 : ℝ) ≤ s then (exists_sol_on_Icc (s + 1) (by linarith)).choose s else sol0 s

theorem solG_eq_on_Icc {T : ℝ} (hT : (1 / 5 : ℝ) ≤ T) {v : ℝ → Vec3}
    (hv0 : v (1 / 5) = sol0 (1 / 5))
    (hd : ∀ s ∈ Icc (1 / 5 : ℝ) T, HasDerivWithinAt v (odeRHS (v s)) (Icc (1 / 5) T) s) :
    EqOn solG v (Icc (1 / 5) T) := fun s hs => by
  simp only [solG, dif_pos hs.1]
  have hspec := (exists_sol_on_Icc (s + 1) (by linarith [hs.1])).choose_spec
  set S : ℝ := min T (s + 1)
  have hS : (1 / 5 : ℝ) ≤ S := le_min hT (by linarith [hs.1])
  exact sol_unique_on_Icc hS hspec.1 hv0
    (fun r hr => (hspec.2 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).mono
      fun x hx => ⟨hx.1, hx.2.trans (min_le_right _ _)⟩)
    (fun r hr => (hd r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).mono
      fun x hx => ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    ⟨hs.1, le_min hs.2 (by linarith)⟩

theorem solG_eq_sol0 {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) : solG s = sol0 s := by
  by_cases h : (1 / 5 : ℝ) ≤ s
  · set T : ℝ := (s + 1 / 2) / 2
    have hT : (1 / 5 : ℝ) ≤ T := by simp [T]; linarith [hs.2, h]
    have hT2 : T < 1 / 2 := by simp [T]; linarith [hs.2]
    exact solG_eq_on_Icc hT rfl
      (fun r hr => (sol0_hasDerivAt ⟨by linarith [hr.1], hr.2.trans_lt hT2⟩).hasDerivWithinAt)
      ⟨h, by simp [T]; linarith [hs.2]⟩
  · simp only [solG, dif_neg h]

theorem solG_hasDerivAt {s : ℝ} (hs : 0 < s) : HasDerivAt solG (odeRHS (solG s)) s := by
  by_cases h : s < 1 / 2
  · exact ((sol0_hasDerivAt ⟨hs, h⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs h) fun r hr => solG_eq_sol0 hr)).congr_deriv
      (by rw [solG_eq_sol0 ⟨hs, h⟩])
  · have hs1 : (1 / 5 : ℝ) < s := by linarith
    have hspec := (exists_sol_on_Icc (s + 1) (by linarith)).choose_spec
    have heq := solG_eq_on_Icc (by linarith : (1 / 5 : ℝ) ≤ s + 1) hspec.1 hspec.2
    have hmem : Icc (1 / 5) (s + 1) ∈ 𝓝 s := Icc_mem_nhds hs1 (by linarith)
    exact ((hspec.2 s ⟨hs1.le, by linarith⟩).hasDerivAt hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem heq) |>.congr_deriv (by rw [heq ⟨hs1.le, by linarith⟩])

/-- Bootstrap `C^1 → C^∞`: `solG` is `C^∞` on `(0, ∞)`. -/
theorem solG_smooth : ContDiffOn ℝ ∞ solG (Ioi 0) := by
  have hnat : ∀ m : ℕ, ContDiffOn ℝ m solG (Ioi 0) := fun m => by
    induction m with
    | zero =>
      exact contDiffOn_zero.mpr fun s hs => (solG_hasDerivAt hs).continuousAt.continuousWithinAt
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun s hs => (solG_hasDerivAt hs).differentiableAt.differentiableWithinAt,
        by norm_num, ?_⟩
      have hdeq : EqOn (deriv solG) (odeRHS ∘ solG) (Ioi 0) :=
        fun s hs => (solG_hasDerivAt hs).deriv
      exact ((odeRHS_smooth.of_le (by exact_mod_cast le_top)).comp_contDiffOn ih).congr hdeq
  exact contDiffOn_infty.mpr hnat

def Ag (s : ℝ) : ℝ := solG s 0
def Bg (s : ℝ) : ℝ := solG s 1
def wg (s : ℝ) : ℝ := solG s 2

theorem solG_comp_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt Ag (-(Ag s) ^ 2 - 2 * qVal (Ag s) (Bg s) (wg s)) s ∧
    HasDerivAt Bg (-(Bg s) ^ 2 + qVal (Ag s) (Bg s) (wg s)) s ∧
    HasDerivAt wg (-(2 / 3) * Ag s * Bg s - (1 / 3) * (Bg s) ^ 2 - 1) s :=
  ⟨((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp_hasDerivAt
      s (solG_hasDerivAt hs)),
   ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt
      s (solG_hasDerivAt hs)),
   ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp_hasDerivAt
      s (solG_hasDerivAt hs))⟩

theorem solG_bounds {s : ℝ} (hs : 0 < s) :
    0 < Bg s ∧ Bg s < Ag s ∧ Ag s < 1 / s ∧ wg s < -s := by
  by_cases h : (1 / 5 : ℝ) ≤ s
  · have hspec := (exists_sol_on_Icc (s + 1) (by linarith)).choose_spec
    have heq := solG_eq_on_Icc (by linarith : (1 / 5 : ℝ) ≤ s + 1) hspec.1 hspec.2
      ⟨h, by linarith⟩
    have ht := sol_trapping (by linarith) hspec.1 hspec.2 s ⟨h, by linarith⟩
    simp only [Ag, Bg, wg, heq]
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2⟩
  · have h' := lt_of_not_ge h; clear h; rename' h' => h
    have heq := solG_eq_sol0 ⟨hs, by linarith⟩
    have hgb := germ_bounds (u := s ^ 2) (by rw [abs_of_pos (sq_pos_of_pos hs)]; nlinarith)
    simp only [Ag, Bg, wg, heq, sol0, mk3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine ⟨mul_pos hs (by linarith [hgb.2.2.1]), ?_, ?_, ?_⟩
    · have : 1 / s + s * X0 (s ^ 2) - s * Y0 (s ^ 2) =
          (1 + s ^ 2 * (X0 (s ^ 2) - Y0 (s ^ 2))) / s := by field_simp; ring
      have hnum : 0 < 1 + s ^ 2 * (X0 (s ^ 2) - Y0 (s ^ 2)) := by
        have hs2 : s ^ 2 < 1 / 25 := by nlinarith
        nlinarith [sq_pos_of_pos hs, hgb.1, hgb.2.2.2.1]
      linarith [div_pos hnum hs]
    · nlinarith [hgb.2.1]
    · nlinarith [hgb.2.2.2.2.2.1]

/-- Exact vanishing of the soliton defect `I(s) ≡ 0` on all of `(0, ∞)`. -/
theorem defect_eq_zero {s : ℝ} (hs : 0 < s) : defectVal (Ag s) (Bg s) (wg s) = 0 := by
  let P : ℝ → ℝ := fun t => ∫ r in (1 / 5 : ℝ)..t, (Ag r + 2 * Bg r) / 3
  have hcontAB : ContinuousOn (fun r => (Ag r + 2 * Bg r) / 3) (Ioi 0) :=
    ((((continuous_apply 0).comp_continuousOn solG_smooth.continuousOn).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn
        solG_smooth.continuousOn))).div_const 3)
  have hPd : ∀ t > 0, HasDerivAt P ((Ag t + 2 * Bg t) / 3) t := fun t ht => by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hcontAB.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hcontAB.continuousAt
        (Ioi_mem_nhds ht))
    exact (hcontAB.mono (by
      intro r hr; rw [mem_uIcc] at hr
      rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_of_lt_of_le (by positivity) h1)).intervalIntegrable
  let G : ℝ → ℝ := fun t => Real.exp (P t) * defectVal (Ag t) (Bg t) (wg t)
  have hGd : ∀ t > 0, HasDerivAt G 0 t := fun t ht => by
    rcases solG_comp_hasDerivAt ht with ⟨hA, hB, hw⟩
    have hI := (hasDerivAt_defect_and_diff hA hB hw).1
    exact ((hPd t ht).exp.mul hI).congr_deriv (by ring)
  have hGconst : ∀ t > 0, G t = G s := fun t ht =>
    eq_of_hasDerivAt_zero (a := 0) (b := max t s + 1) (fun r hr => hGd r hr.1)
      ⟨ht, by linarith [le_max_left t s]⟩ ⟨hs, by linarith [le_max_right t s]⟩
  -- Evaluate `G t` at `t = 1/5`? No, take `t → 0⁺`: `defectVal (Ag t) (Bg t) (wg t) → 0` and `P t ≤ 0`!
  have hGs : |G s| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    rw [zero_add]
    -- Show `defectVal (sol0 t) → 0` as `t → 0⁺`, while `exp (P t) ≤ 1` for `0 < t ≤ 1/5`
    have hlim : Tendsto (fun t : ℝ => defectVal (Ag t) (Bg t) (wg t)) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun t : ℝ => defectVal (Ag t) (Bg t) (wg t)) =ᶠ[𝓝[>] 0]
          fun t : ℝ =>
            2 * ((1 / 3) * (1 + t ^ 2 * (X0 (t ^ 2) - Y0 (t ^ 2))) * (Y0 (t ^ 2) - Z0 (t ^ 2))) -
            (4 / 3) * (1 + t ^ 2 * X0 (t ^ 2)) * Y0 (t ^ 2) +
            (1 + t ^ 2 * X0 (t ^ 2)) * Z0 (t ^ 2) + (1 / 3) * t ^ 2 * Y0 (t ^ 2) ^ 2 + 1 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        have heq := solG_eq_sol0 ht
        have hne : t ≠ 0 := ne_of_gt ht.1
        simp only [Ag, Bg, wg, heq, sol0, mk3, defectVal, qVal, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        field_simp; ring
      rw [tendsto_congr' hev]
      have hcX : ContinuousAt X0 0 := ((series_smooth_and_deriv xc (3 / 2) (by norm_num)
        fun k => (coeff_bound k).1).1.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
      have hcY : ContinuousAt Y0 0 := ((series_smooth_and_deriv yc (3 / 2) (by norm_num)
        fun k => (coeff_bound k).2.1).1.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
      have hcZ : ContinuousAt Z0 0 := ((series_smooth_and_deriv zc (3 / 2) (by norm_num)
        fun k => (coeff_bound k).2.2).1.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
      have h0val : X0 0 = -1 / 2 ∧ Y0 0 = 3 / 4 ∧ Z0 0 = -3 / 2 := by
        rcases coeff_zero with ⟨a, b, c⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [X0, Y0, Z0, a, b, c, zero_pow_eq]
      have hcont0 : ContinuousAt (fun t : ℝ =>
          2 * ((1 / 3) * (1 + t ^ 2 * (X0 (t ^ 2) - Y0 (t ^ 2))) * (Y0 (t ^ 2) - Z0 (t ^ 2))) -
          (4 / 3) * (1 + t ^ 2 * X0 (t ^ 2)) * Y0 (t ^ 2) +
          (1 + t ^ 2 * X0 (t ^ 2)) * Z0 (t ^ 2) + (1 / 3) * t ^ 2 * Y0 (t ^ 2) ^ 2 + 1) 0 := by
        have ht2 : ContinuousAt (fun t : ℝ => t ^ 2) 0 := (continuous_pow 2).continuousAt
        have hX2 : ContinuousAt (fun t : ℝ => X0 (t ^ 2)) 0 :=
          ContinuousAt.comp (g := X0) (f := fun t : ℝ => t ^ 2) (by simpa using hcX) ht2
        have hY2 : ContinuousAt (fun t : ℝ => Y0 (t ^ 2)) 0 :=
          ContinuousAt.comp (g := Y0) (f := fun t : ℝ => t ^ 2) (by simpa using hcY) ht2
        have hZ2 : ContinuousAt (fun t : ℝ => Z0 (t ^ 2)) 0 :=
          ContinuousAt.comp (g := Z0) (f := fun t : ℝ => t ^ 2) (by simpa using hcZ) ht2
        fun_prop
      have htarget : (2 * ((1 / 3) * (1 + (0 : ℝ) ^ 2 * (X0 0 - Y0 0)) * (Y0 0 - Z0 0)) -
          (4 / 3) * (1 + 0 ^ 2 * X0 0) * Y0 0 +
          (1 + 0 ^ 2 * X0 0) * Z0 0 + (1 / 3) * 0 ^ 2 * Y0 0 ^ 2 + 1) = 0 := by
        rw [h0val.1, h0val.2.1, h0val.2.2]; norm_num
      have htr := hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      convert htr using 2; simp only [sq, mul_zero, h0val.1, h0val.2.1, h0val.2.2]; norm_num
    have hev := (Metric.tendsto_nhds.mp hlim ε hε).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5))
    rcases hev.exists with ⟨t, hdist, ht⟩
    rw [← hGconst t ht.1]
    simp only [G, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hPle : P t ≤ 0 := by
      simp only [P]
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg ht.2.le fun r hr => by
        rcases solG_bounds (lt_of_lt_of_le ht.1 hr.1) with ⟨hB, hBA, _, _⟩; linarith
    have hexp1 : Real.exp (P t) ≤ 1 := Real.exp_le_one_iff.mpr hPle
    rw [Real.dist_eq, sub_zero] at hdist
    calc Real.exp (P t) * |defectVal (Ag t) (Bg t) (wg t)|
        ≤ 1 * ε := mul_le_mul hexp1 hdist.le (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have : G s = 0 := abs_eq_zero.mp hGs
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (Real.exp_pos _))

/-! ### Smooth global warping profiles `hFn, b2Fn, phiFn : ℝ → ℝ` and uniform lower bound -/

/-- Logarithmic primitives on `(0, ∞)` normalized at `s₁ = 1/5` to match `IX0, IY0, phi0`. -/
def aFn (s : ℝ) : ℝ :=
  (1 / 5) * Real.exp (IX0 ((1 / 5 : ℝ) ^ 2) / 2 + ∫ r in (1 / 5 : ℝ)..s, Ag r)

def bFn (s : ℝ) : ℝ :=
  Real.exp (IY0 ((1 / 5 : ℝ) ^ 2) / 2 + ∫ r in (1 / 5 : ℝ)..s, Bg r)

def fFn (s : ℝ) : ℝ :=
  phi0 ((1 / 5 : ℝ) ^ 2) + ∫ r in (1 / 5 : ℝ)..s, wg r

theorem aFn_pos (s : ℝ) : 0 < aFn s := by unfold aFn; positivity
theorem bFn_pos (s : ℝ) : 0 < bFn s := by unfold bFn; positivity

theorem abf_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt aFn (Ag s * aFn s) s ∧
    HasDerivAt bFn (Bg s * bFn s) s ∧
    HasDerivAt fFn (wg s) s := by
  have hint : ∀ i : Fin 3,
      HasDerivAt (fun t => ∫ r in (1 / 5 : ℝ)..t, solG r i) (solG s i) s := fun i => by
    have hc : ContinuousOn (fun r => solG r i) (Ioi 0) :=
      (continuous_apply i).comp_continuousOn solG_smooth.continuousOn
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (Ioi_mem_nhds hs))
    exact (hc.mono fun r hr => by
      rw [mem_uIcc] at hr
      rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_of_lt_of_le (by positivity) h1).intervalIntegrable
  refine ⟨?_, ?_, ?_⟩
  · unfold aFn
    exact (((hint 0).const_add _).exp.const_mul (1 / 5 : ℝ)).congr_deriv (by simp only [Ag]; ring)
  · unfold bFn
    exact ((hint 1).const_add _).exp.congr_deriv (by simp only [Bg]; ring)
  · unfold fFn
    exact (hint 2).const_add (phi0 ((1 / 5 : ℝ) ^ 2))

theorem abf_smooth :
    ContDiffOn ℝ ∞ aFn (Ioi 0) ∧ ContDiffOn ℝ ∞ bFn (Ioi 0) ∧ ContDiffOn ℝ ∞ fFn (Ioi 0) := by
  have hint_sm : ∀ i : Fin 3,
      ContDiffOn ℝ ∞ (fun t => ∫ r in (1 / 5 : ℝ)..t, solG r i) (Ioi 0) := fun i => by
    have hf : ContDiffOn ℝ ∞ (fun r => solG r i) (Ioi 0) :=
      (contDiff_apply ℝ ℝ i).comp_contDiffOn solG_smooth
    have hd : ∀ s > 0, HasDerivAt (fun t => ∫ r in (1 / 5 : ℝ)..t, solG r i) (solG s i) s :=
      fun s hs => intervalIntegral.integral_hasDerivAt_right
        ((hf.continuousOn.mono fun r hr => by
          rw [mem_uIcc] at hr
          rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_of_lt_of_le (by positivity) h1).intervalIntegrable)
        (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi s hs)
        (hf.continuousOn.continuousAt (Ioi_mem_nhds hs))
    refine contDiffOn_infty.mpr fun m => ?_
    rcases m with _ | m
    · exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by norm_num,
        (hf.of_le (by exact_mod_cast le_top)).congr fun s hs => (hd s hs).deriv⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold aFn
    exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.add (hint_sm 0)))
  · unfold bFn
    exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.add (hint_sm 1))
  · unfold fFn
    exact contDiffOn_const.add (hint_sm 2)

/-- Agreement of `(aFn, bFn, fFn)` with the power-series primitives on `(0, 1/2)`. -/
theorem abf_eq_germ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    aFn s = s * Real.exp (IX0 (s ^ 2) / 2) ∧
    bFn s = Real.exp (IY0 (s ^ 2) / 2) ∧
    fFn s = phi0 (s ^ 2) := by
  have hs1 : (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hAeq : aFn s * (s * Real.exp (IX0 (s ^ 2) / 2))⁻¹ = 1 := by
    have hQd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun r => aFn r * (r * Real.exp (IX0 (r ^ 2) / 2))⁻¹) 0 t := fun t ht => by
      have hu : t ^ 2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
      have hdIX : HasDerivAt (fun r => IX0 (r ^ 2) / 2) (t * X0 (t ^ 2)) t :=
        ((HasDerivAt.comp (h := fun r : ℝ => r ^ 2) t
          (hasDerivAt_series_prim xc (fun k => (coeff_bound k).1) hu)
          (hasDerivAt_sq t)).div_const 2).congr_deriv (by change (∑' k : ℕ, xc k * (t ^ 2) ^ k) * (2 * t) / 2 = t * X0 (t ^ 2); rw [X0]; ring)
      have hdg : HasDerivAt (fun r => r * Real.exp (IX0 (r ^ 2) / 2))
          ((1 + t ^ 2 * X0 (t ^ 2)) * Real.exp (IX0 (t ^ 2) / 2)) t :=
        ((hasDerivAt_id t).mul hdIX.exp).congr_deriv (by simp only [id_eq]; ring)
      have hne : t * Real.exp (IX0 (t ^ 2) / 2) ≠ 0 :=
        mul_ne_zero (ne_of_gt ht.1) (ne_of_gt (Real.exp_pos _))
      have hAg : Ag t = 1 / t + t * X0 (t ^ 2) := by rw [Ag, solG_eq_sol0 ht]; rfl
      refine ((abf_hasDerivAt ht.1).1.mul (hdg.inv hne)).congr_deriv ?_
      rw [hAg]; have h1 : t ≠ 0 := ne_of_gt ht.1; have h2 : Real.exp (IX0 (t ^ 2) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _); dsimp only [Pi.inv_apply]; simp only [one_div]; field_simp [h1, h2]; ring
    have he := eq_of_hasDerivAt_zero hQd hs hs1
    rw [he]; unfold aFn; rw [intervalIntegral.integral_same, add_zero]
    exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) (ne_of_gt (Real.exp_pos _)))
  have hBeq : bFn s * (Real.exp (IY0 (s ^ 2) / 2))⁻¹ = 1 := by
    have hQd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun r => bFn r * (Real.exp (IY0 (r ^ 2) / 2))⁻¹) 0 t := fun t ht => by
      have hu : t ^ 2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
      have hdIY : HasDerivAt (fun r => IY0 (r ^ 2) / 2) (t * Y0 (t ^ 2)) t :=
        ((HasDerivAt.comp (h := fun r : ℝ => r ^ 2) t
          (hasDerivAt_series_prim yc (fun k => (coeff_bound k).2.1) hu)
          (hasDerivAt_sq t)).div_const 2).congr_deriv (by change (∑' k : ℕ, yc k * (t ^ 2) ^ k) * (2 * t) / 2 = t * Y0 (t ^ 2); rw [Y0]; ring)
      have hBg : Bg t = t * Y0 (t ^ 2) := by rw [Bg, solG_eq_sol0 ht]; rfl
      refine ((abf_hasDerivAt ht.1).2.1.mul (hdIY.exp.inv (ne_of_gt (Real.exp_pos _)))).congr_deriv ?_
      rw [hBg]; dsimp only [Pi.inv_apply]; have h2 : Real.exp (IY0 (t ^ 2) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _); field_simp [h2]; ring
    rw [eq_of_hasDerivAt_zero hQd hs hs1]; unfold bFn; rw [intervalIntegral.integral_same, add_zero]
    exact mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))
  have hFeq : fFn s - phi0 (s ^ 2) = 0 := by
    have hQd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun r => fFn r - phi0 (r ^ 2)) 0 t := fun t ht => by
      have hu : t ^ 2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
      have hdP : HasDerivAt (fun r => phi0 (r ^ 2)) (t * Z0 (t ^ 2)) t :=
        ((HasDerivAt.comp (h := fun r : ℝ => r ^ 2) t
          (hasDerivAt_series_prim zc (fun k => (coeff_bound k).2.2) hu)
          (hasDerivAt_sq t)).const_mul (1 / 2)).congr_deriv
          (by change (1 / 2) * ((∑' k : ℕ, zc k * (t ^ 2) ^ k) * (2 * t)) = t * Z0 (t ^ 2); rw [Z0]; ring)
      have hwg : wg t = t * Z0 (t ^ 2) := by rw [wg, solG_eq_sol0 ht]; rfl
      exact ((abf_hasDerivAt ht.1).2.2.sub hdP).congr_deriv (by rw [hwg]; ring)
    rw [eq_of_hasDerivAt_zero hQd hs hs1]; unfold fFn; rw [intervalIntegral.integral_same, add_zero, sub_self]
  exact ⟨(div_eq_one_iff_eq (mul_ne_zero (ne_of_gt hs.1) (ne_of_gt (Real.exp_pos _)))).mp
      (by simpa [div_eq_mul_inv] using hAeq),
    (div_eq_one_iff_eq (ne_of_gt (Real.exp_pos _))).mp (by simpa [div_eq_mul_inv] using hBeq),
    sub_eq_zero.mp hFeq⟩

/-- Smooth global profile functions in `u = x_0^2 + x_1^2` (defined on all of `ℝ`, `C^∞` on
`(-1/4, ∞)`). -/
def hFn (u : ℝ) : ℝ := if 0 < u then (aFn (√u) ^ 2 / u - 1) / u else h0 u
def b2Fn (u : ℝ) : ℝ := if 0 < u then bFn (√u) ^ 2 else Real.exp (IY0 u)
def phiFn (u : ℝ) : ℝ := if 0 < u then fFn (√u) else phi0 u

theorem profiles_smooth :
    ContDiffOn ℝ ∞ hFn (Ioi (-1 / 4)) ∧
    ContDiffOn ℝ ∞ b2Fn (Ioi (-1 / 4)) ∧
    ContDiffOn ℝ ∞ phiFn (Ioi (-1 / 4)) := by
  have h_eq : EqOn hFn h0 (Ioo (-1 / 4) (1 / 4)) := fun u hu => by
    simp only [hFn]; split_ifs with hpos
    · have hs : √u ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨Real.sqrt_pos.mpr hpos, by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt hpos.le (by linarith [hu.2])⟩
      rw [(abf_eq_germ hs).1, mul_pow, Real.sq_sqrt hpos.le, ← Real.exp_nat_mul,
        show (2 : ℕ) * (IX0 u / 2) = IX0 u by push_cast; ring,
        mul_div_cancel_left₀ _ (ne_of_gt hpos), ← mul_h0 u,
        mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    · rfl
  have hb_eq : EqOn b2Fn (fun u => Real.exp (IY0 u)) (Ioo (-1 / 4) (1 / 4)) := fun u hu => by
    simp only [b2Fn]; split_ifs with hpos
    · have hs : √u ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨Real.sqrt_pos.mpr hpos, by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt hpos.le (by linarith [hu.2])⟩
      rw [(abf_eq_germ hs).2.1, ← Real.exp_nat_mul]
      congr 1; rw [Real.sq_sqrt hpos.le]; push_cast; ring
    · rfl
  have hp_eq : EqOn phiFn phi0 (Ioo (-1 / 4) (1 / 4)) := fun u hu => by
    simp only [phiFn]; split_ifs with hpos
    · have hs : √u ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨Real.sqrt_pos.mpr hpos, by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt hpos.le (by linarith [hu.2])⟩
      rw [(abf_eq_germ hs).2.2, Real.sq_sqrt hpos.le]
    · rfl
  have hdiv_sm : ∀ c : ℕ → ℝ, (∀ k, |c k| ≤ (3 / 2) * (4 : ℝ) ^ k) →
      ContDiffOn ℝ ∞ (fun u => ∑' k : ℕ, (c k / ((k : ℝ) + 1)) * u ^ k) (Ioo (-1 / 4) (1 / 4)) :=
    fun c hc => (series_smooth_and_deriv _ (3 / 2) (by norm_num) fun k => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [abs_div, abs_of_pos hk1]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hc k)).1
  have hIX_sm : ContDiffOn ℝ ∞ IX0 (Ioo (-1 / 4) (1 / 4)) :=
    (contDiffOn_id.mul (hdiv_sm xc fun k => (coeff_bound k).1)).congr fun u _ => by
      simp only [id_eq, IX0, ← tsum_mul_left]; congr 1 with k; rw [pow_succ']; ring
  have hIY_sm : ContDiffOn ℝ ∞ IY0 (Ioo (-1 / 4) (1 / 4)) :=
    (contDiffOn_id.mul (hdiv_sm yc fun k => (coeff_bound k).2.1)).congr fun u _ => by
      simp only [id_eq, IY0, ← tsum_mul_left]; congr 1 with k; rw [pow_succ']; ring
  have hphi0_sm : ContDiffOn ℝ ∞ phi0 (Ioo (-1 / 4) (1 / 4)) :=
    (contDiffOn_const.mul (contDiffOn_id.mul
      (hdiv_sm zc fun k => (coeff_bound k).2.2))).congr fun u _ => by
      simp only [id_eq, phi0]; congr 1; rw [← tsum_mul_left]; congr 1 with k; rw [pow_succ']; ring
  have hh0_sm : ContDiffOn ℝ ∞ h0 (Ioo (-1 / 4) (1 / 4)) :=
    (hdiv_sm xc fun k => (coeff_bound k).1).mul (expDiv_smooth.comp_contDiffOn hIX_sm)
  have hsqrt_sm : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) :=
    fun u hu => (contDiffAt_sqrt (ne_of_gt hu)).contDiffWithinAt
  have hsqrt_maps : MapsTo Real.sqrt (Ioi 0) (Ioi 0) := fun u hu => Real.sqrt_pos.mpr hu
  have glue : ∀ {g g1 g2 : ℝ → ℝ},
      ContDiffOn ℝ ∞ g1 (Ioo (-1 / 4) (1 / 4)) → EqOn g g1 (Ioo (-1 / 4) (1 / 4)) →
      ContDiffOn ℝ ∞ g2 (Ioi 0) → EqOn g g2 (Ioi 0) →
      ContDiffOn ℝ ∞ g (Ioi (-1 / 4)) := fun hg1 he1 hg2 he2 u hu => by
    by_cases hpos : 0 < u
    · exact ((hg2.congr he2) u hpos).contDiffAt (Ioi_mem_nhds hpos) |>.contDiffWithinAt
    · have hmem : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨hu, by linarith⟩
      exact ((hg1.congr he1) u hmem).contDiffAt
        (Ioo_mem_nhds hmem.1 hmem.2) |>.contDiffWithinAt
  have hh2_sm : ContDiffOn ℝ ∞ (fun u : ℝ => (aFn (√u) ^ 2 / u - 1) / u) (Ioi 0) :=
    ((((abf_smooth.1.comp hsqrt_sm hsqrt_maps).pow 2).div contDiffOn_id
      fun u hu => ne_of_gt hu).sub contDiffOn_const).div contDiffOn_id fun u hu => ne_of_gt hu
  exact ⟨glue hh0_sm h_eq hh2_sm (fun u (hu : 0 < u) => by simp [hFn, hu]),
    glue (Real.contDiff_exp.comp_contDiffOn hIY_sm) hb_eq
      ((abf_smooth.2.1.comp hsqrt_sm hsqrt_maps).pow 2) (fun u (hu : 0 < u) => by simp [b2Fn, hu]),
    glue hphi0_sm hp_eq (abf_smooth.2.2.comp hsqrt_sm hsqrt_maps)
      (fun u (hu : 0 < u) => by simp [phiFn, hu])⟩

/-- Uniform global Euclidean lower bound: there exists `0 < c₀ ≤ 1` such that
`c₀ ^ 2 ≤ 1 + u * hFn u` and `1 ≤ b2Fn u` for all `u ≥ 0`. -/
theorem exp_poly_bound {c : ℝ} (hc0 : 0 < c) :
    c * (1 + c) * Real.exp (-(c ^ 2 / 2)) ≤ 192 / (1 + c ^ 2) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hexp6 : 1 + c ^ 6 / 48 ≤ Real.exp (c ^ 2 / 2) := by
    have h4 := Real.sum_le_exp_of_nonneg (x := c ^ 2 / 2) (by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    push_cast at h4; linarith [sq_nonneg c, pow_nonneg hc0.le 4]
  have h1 : c ≤ 1 + c ^ 6 := by
    rcases le_or_gt c 1 with h | h
    · linarith [pow_nonneg hc0.le 6]
    · linarith [show c ^ 1 ≤ c ^ 6 from pow_le_pow_right₀ h.le (by norm_num)]
  have h2 : c ^ 2 ≤ 1 + c ^ 6 := by
    rcases le_or_gt c 1 with h | h
    · linarith [pow_le_one₀ (n := 2) hc0.le h, pow_nonneg hc0.le 6]
    · linarith [pow_le_pow_right₀ h.le (by norm_num : 2 ≤ 6)]
  have h3 : c ^ 3 ≤ 1 + c ^ 6 := by nlinarith [sq_nonneg (c ^ 3 - 1)]
  have h4 : c ^ 4 ≤ 1 + c ^ 6 := by
    rcases le_or_gt c 1 with h | h
    · linarith [pow_le_one₀ (n := 4) hc0.le h, pow_nonneg hc0.le 6]
    · linarith [pow_le_pow_right₀ h.le (by norm_num : 4 ≤ 6)]
  calc c * (1 + c) * (1 + c ^ 2) = c + c ^ 2 + c ^ 3 + c ^ 4 := by ring
    _ ≤ 4 + 4 * c ^ 6 := by linarith
    _ ≤ 192 * (1 + c ^ 6 / 48) := by linarith
    _ ≤ 192 * Real.exp (c ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp6 (by norm_num)

theorem b2Fn_zero : b2Fn 0 = 1 := by
  rw [b2Fn, if_neg (lt_irrefl 0), show IY0 0 = 0 by simp only [IY0, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero], Real.exp_zero]

theorem aFn_deriv_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ (∀ s ≥ (1 / 5 : ℝ), c₁ ≤ Ag s * aFn s) ∧ (∀ s > 0, 1 ≤ bFn s) := by
  have hs1_pos : (0 : ℝ) < 1 / 5 := by norm_num
  have hgb1 := germ_bounds (u := (1 / 5 : ℝ) ^ 2) (by norm_num)
  -- Step 1: `bFn s ≥ 1` for all `s > 0`
  have hb_ge1 : ∀ s > 0, 1 ≤ bFn s := fun s hs => by
    by_cases h : s ≤ 1 / 5
    · rw [(abf_eq_germ ⟨hs, by linarith⟩).2.1]
      have hgb := germ_bounds (u := s ^ 2) (by rw [abs_of_pos (sq_pos_of_pos hs)]; nlinarith)
      exact Real.one_le_exp (by linarith [(hgb.2.2.2.2.2.2.2.1 (by positivity))])
    · have h' := lt_of_not_ge h; clear h; rename' h' => h
      have hb1 : 1 ≤ bFn (1 / 5) := by
        rw [(abf_eq_germ (by norm_num : (1 / 5 : ℝ) ∈ Ioo 0 (1 / 2))).2.1]
        exact Real.one_le_exp (by linarith [(hgb1.2.2.2.2.2.2.2.1 (by positivity))])
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope bFn (fun t => Bg t * bFn t) h
        (fun t ht => (abf_hasDerivAt (by linarith [ht.1])).2.1.continuousAt.continuousWithinAt)
        (fun t ht => (abf_hasDerivAt (by linarith [ht.1])).2.1)
      have hdpos : 0 < Bg c * bFn c := mul_pos (solG_bounds (by linarith [hc.1])).1 (bFn_pos c)
      rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
      nlinarith
  -- Step 2: `bFn' s = Bg s * bFn s` is strictly increasing on `[1/5, ∞)`, and `bFn s ≤ K_b * s`
  set db1 : ℝ := Bg (1 / 5) * bFn (1 / 5)
  have hdb1_pos : 0 < db1 := mul_pos (solG_bounds hs1_pos).1 (bFn_pos _)
  have hdb_mono : ∀ s ≥ (1 / 5 : ℝ), db1 ≤ Bg s * bFn s := fun s hs => by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · have hdd : ∀ t > 0, HasDerivAt (fun r => Bg r * bFn r)
          (qVal (Ag t) (Bg t) (wg t) * bFn t) t := fun t ht => by
        have hBd : HasDerivAt Bg (-(Bg t) ^ 2 + qVal (Ag t) (Bg t) (wg t)) t := by
          simpa [Ag, Bg, wg, odeRHS, mk3] using (solG_comp_hasDerivAt ht).2.1
        exact (hBd.mul (abf_hasDerivAt ht).2.1).congr_deriv (by ring)
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope (fun r => Bg r * bFn r)
        (fun r => qVal (Ag r) (Bg r) (wg r) * bFn r) hlt
        (fun t ht => (hdd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => hdd t (by linarith [ht.1]))
      rcases solG_bounds (by linarith [hc.1] : 0 < c) with ⟨hBc, hBAc, _, hwc⟩
      have hq0 : 0 < qVal (Ag c) (Bg c) (wg c) := by
        unfold qVal; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith [hc.1])
      have hqp : 0 < qVal (Ag c) (Bg c) (wg c) * bFn c := mul_pos hq0 (bFn_pos c)
      rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
      nlinarith
  set Kb : ℝ := 5 * bFn (1 / 5)
  have hKb_pos : 0 < Kb := mul_pos (by norm_num) (bFn_pos _)
  have hb_upper : ∀ s ≥ (1 / 5 : ℝ), bFn s ≤ Kb * s := fun s hs => by
    have hq : bFn s / s ≤ bFn (1 / 5) / (1 / 5) := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope (fun r => bFn r / r)
          (fun r => bFn r * (Bg r - 1 / r) / r) hlt
          (fun t ht => ((abf_hasDerivAt (by linarith [ht.1])).2.1.div (hasDerivAt_id t)
            (show t ≠ 0 by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht0 : 0 < t := by linarith [ht.1]
            exact ((abf_hasDerivAt ht0).2.1.div (hasDerivAt_id t) (ne_of_gt ht0)).congr_deriv (by simp only [id_eq]; have hne : t ≠ 0 := ne_of_gt ht0; field_simp [hne]))
        have hc0 : 0 < c := by linarith [hc.1]
        rcases solG_bounds hc0 with ⟨_, hBAc, hAc, _⟩
        have hneg : bFn c * (Bg c - 1 / c) / c < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (bFn_pos c) (by linarith)) hc0
        rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
        nlinarith
    have hs0 : 0 < s := by linarith
    rw [div_le_iff₀ hs0] at hq
    calc bFn s ≤ bFn (1 / 5) / (1 / 5) * s := hq
      _ = Kb * s := by simp only [Kb]; ring
  -- Hence `Ag s ≥ (db1 / Kb) / s` for all `s ≥ 1/5`
  have hA_lb : ∀ s ≥ (1 / 5 : ℝ), (db1 / Kb) / s ≤ Ag s := fun s hs => by
    have hs0 : 0 < s := by linarith
    calc (db1 / Kb) / s = db1 / (Kb * s) := div_div db1 Kb s
      _ ≤ (Bg s * bFn s) / bFn s := div_le_div₀ (hdb1_pos.le.trans (hdb_mono s hs)) (hdb_mono s hs)
          (bFn_pos s) (hb_upper s hs)
      _ = Bg s := mul_div_cancel_right₀ _ (ne_of_gt (bFn_pos s))
      _ ≤ Ag s := (solG_bounds hs0).2.1.le
  -- Step 3: Gaussian decay `Ag s - Bg s ≤ D0 * exp(-s^2 / 2)` for `s ≥ 1/5`
  set D0 : ℝ := Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * (Ag (1 / 5) - Bg (1 / 5))
  have hD0_pos : 0 < D0 :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (solG_bounds hs1_pos).2.1)
  have hdiff_decay : ∀ s ≥ (1 / 5 : ℝ), Ag s - Bg s ≤ D0 * Real.exp (-(s ^ 2 / 2)) :=
    fun s hs => by
      have hle : Real.exp (s ^ 2 / 2) * (Ag s - Bg s) ≤ D0 := by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · exact le_rfl
        · have hdd : ∀ t > 0, HasDerivAt (fun r => Real.exp (r ^ 2 / 2) * (Ag r - Bg r))
              (Real.exp (t ^ 2 / 2) * (Ag t - Bg t) *
                (t - (Ag t + 2 * Bg t - wg t))) t := fun t ht => by
            rcases solG_comp_hasDerivAt ht with ⟨hA, hB, hw⟩
            have hdiff := (hasDerivAt_defect_and_diff hA hB hw).2
            have hexp : HasDerivAt (fun r => Real.exp (r ^ 2 / 2))
                (t * Real.exp (t ^ 2 / 2)) t := by
              exact (((hasDerivAt_sq t).div_const 2).exp).congr_deriv (by ring)
            exact (hexp.mul hdiff).congr_deriv (by ring)
          obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope
            (fun r => Real.exp (r ^ 2 / 2) * (Ag r - Bg r)) (fun t => Real.exp (t ^ 2 / 2) * (Ag t - Bg t) * (t - (Ag t + 2 * Bg t - wg t))) hlt
            (fun t ht => (hdd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
            (fun t ht => hdd t (by linarith [ht.1]))
          rcases solG_bounds (by linarith [hc.1] : 0 < c) with ⟨hBc, hBAc, _, hwc⟩
          have hneg : Real.exp (c ^ 2 / 2) * (Ag c - Bg c) *
              (c - (Ag c + 2 * Bg c - wg c)) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
          rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
          have hDdef : D0 = Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * (Ag (1 / 5) - Bg (1 / 5)) := rfl; linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt), hDdef]
      calc Ag s - Bg s = Real.exp (-(s ^ 2 / 2)) * (Real.exp (s ^ 2 / 2) * (Ag s - Bg s)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(s ^ 2 / 2)) * D0 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = D0 * Real.exp (-(s ^ 2 / 2)) := mul_comm _ _
  -- Step 4: Uniform positive lower bound on `aFn' s = Ag s * aFn s` for all `s ≥ 1/5`
  set da1 : ℝ := Ag (1 / 5) * aFn (1 / 5)
  have hda1_pos : 0 < da1 := mul_pos ((solG_bounds hs1_pos).1.trans (solG_bounds hs1_pos).2.1)
    (aFn_pos _)
  set Cq : ℝ := (2 * D0 * 32 / 3) * (Kb / db1) * 192
  have hCq_pos : 0 < Cq := by positivity
  have hda_lb : ∀ s ≥ (1 / 5 : ℝ),
      da1 * Real.exp (-(Cq * Real.pi)) ≤ Ag s * aFn s := fun s hs => by
    -- Show `log(Ag s * aFn s) + Cq * arctan s ≥ log da1 + Cq * arctan (1/5)`
    have hlog_mono : Real.log da1 + Cq * Real.arctan (1 / 5) ≤
        Real.log (Ag s * aFn s) + Cq * Real.arctan s := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · have hdd : ∀ t > 0, HasDerivAt
            (fun r => Real.log (Ag r * aFn r) + Cq * Real.arctan r)
            (-(2 * qVal (Ag t) (Bg t) (wg t) / Ag t) + Cq / (1 + t ^ 2)) t := fun t ht => by
          have hAp : 0 < Ag t := (solG_bounds ht).1.trans (solG_bounds ht).2.1
          have hAd : HasDerivAt Ag (-(Ag t) ^ 2 - 2 * qVal (Ag t) (Bg t) (wg t)) t := by
            simpa [Ag, Bg, wg, odeRHS, mk3] using (solG_comp_hasDerivAt ht).1
          have hprod := hAd.mul (abf_hasDerivAt ht).1
          have hlog := hprod.log (ne_of_gt (mul_pos hAp (aFn_pos t)))
          exact (hlog.add ((Real.hasDerivAt_arctan t).const_mul Cq)).congr_deriv (by dsimp only [Pi.mul_apply]; field_simp [ne_of_gt hAp, ne_of_gt (aFn_pos t)]; ring)
        obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope
          (fun r => Real.log (Ag r * aFn r) + Cq * Real.arctan r) (fun t => -(2 * qVal (Ag t) (Bg t) (wg t) / Ag t) + Cq / (1 + t ^ 2)) hlt
          (fun t ht => (hdd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => hdd t (by linarith [ht.1]))
        have hc1 : (1 / 5 : ℝ) ≤ c := hc.1.le
        have hc0 : 0 < c := by linarith
        -- Bound `2 * qVal / Ag c ≤ Cq / (1 + c^2)`!
        have hw_c : -(26 * c + 1) < wg c := by
          have hsp := (exists_sol_on_Icc (c + 1) (by linarith)).choose_spec
          have heq := solG_eq_on_Icc (by linarith : (1 / 5 : ℝ) ≤ c + 1) hsp.1 hsp.2
            ⟨hc1, by linarith⟩
          have ht := sol_trapping (by linarith : (1 / 5 : ℝ) ≤ c) hsp.1
            (fun r hr => (hsp.2 r ⟨hr.1, by linarith [hr.2]⟩).mono
              fun x hx => ⟨hx.1, by linarith [hx.2]⟩) c ⟨hc1, le_rfl⟩
          have heq2 := solG_eq_on_Icc (by linarith : (1 / 5 : ℝ) ≤ c) hsp.1
            (fun r hr => (hsp.2 r ⟨hr.1, by linarith [hr.2]⟩).mono
              fun x hx => ⟨hx.1, by linarith [hx.2]⟩) ⟨hc1, le_rfl⟩
          simpa [wg, heq2] using ht.2.2.2.1
        rcases solG_bounds hc0 with ⟨hBc, hBAc, hAc, hwc⟩
        have hB5 : Bg c < 5 := (hBAc.trans hAc).trans_le
          (by rw [div_le_iff₀ hc0]; linarith)
        have hBw : Bg c - wg c ≤ 32 * (1 + c) := by linarith
        have h2q : 2 * qVal (Ag c) (Bg c) (wg c) ≤
            (2 * D0 * 32 / 3) * (1 + c) * Real.exp (-(c ^ 2 / 2)) := by
          unfold qVal
          have hd := hdiff_decay c hc1
          calc 2 * (1 / 3 * (Ag c - Bg c) * (Bg c - wg c))
              ≤ 2 * (1 / 3 * (D0 * Real.exp (-(c ^ 2 / 2))) * (32 * (1 + c))) := by
                gcongr; linarith
            _ = (2 * D0 * 32 / 3) * (1 + c) * Real.exp (-(c ^ 2 / 2)) := by ring
        have hinvA : (Ag c)⁻¹ ≤ (Kb / db1) * c := by
          have := one_div_le_one_div_of_le (div_pos (div_pos hdb1_pos hKb_pos) hc0) (hA_lb c hc1)
          simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
        have hexp_poly := exp_poly_bound hc0
        have hquot : 2 * qVal (Ag c) (Bg c) (wg c) / Ag c ≤ Cq / (1 + c ^ 2) := by
          rw [div_eq_mul_inv]
          have hqp : 0 ≤ 2 * qVal (Ag c) (Bg c) (wg c) := by
            unfold qVal; exact mul_nonneg (by norm_num)
              (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          calc 2 * qVal (Ag c) (Bg c) (wg c) * (Ag c)⁻¹
              ≤ ((2 * D0 * 32 / 3) * (1 + c) * Real.exp (-(c ^ 2 / 2))) * ((Kb / db1) * c) :=
                mul_le_mul h2q hinvA (inv_nonneg.mpr (by linarith)) (by positivity)
            _ = (2 * D0 * 32 / 3) * (Kb / db1) * (c * (1 + c) * Real.exp (-(c ^ 2 / 2))) := by
                ring
            _ ≤ (2 * D0 * 32 / 3) * (Kb / db1) * (192 / (1 + c ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp_poly (by positivity)
            _ = Cq / (1 + c ^ 2) := by simp only [Cq]; ring
        rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
        have hnn : 0 ≤ -(2 * qVal (Ag c) (Bg c) (wg c) / Ag c) + Cq / (1 + c ^ 2) := by linarith
        nlinarith
    have harc : Real.arctan s - Real.arctan (1 / 5) ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two s, Real.neg_pi_div_two_lt_arctan (1 / 5)]
    have hlog2 : Real.log (da1 * Real.exp (-(Cq * Real.pi))) ≤ Real.log (Ag s * aFn s) := by
      rw [Real.log_mul (ne_of_gt hda1_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hmul : Cq * (Real.arctan s - Real.arctan (1 / 5)) ≤ Cq * Real.pi := mul_le_mul_of_nonneg_left harc hCq_pos.le
      linarith
    exact (Real.log_le_log_iff (mul_pos hda1_pos (Real.exp_pos _))
      (mul_pos ((solG_bounds (by linarith)).1.trans (solG_bounds (by linarith)).2.1)
        (aFn_pos s))).mp hlog2
  exact ⟨da1 * Real.exp (-(Cq * Real.pi)), mul_pos hda1_pos (Real.exp_pos _), hda_lb, hb_ge1⟩

theorem profiles_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ u : ℝ, 0 ≤ u → c₀ ^ 2 ≤ 1 + u * hFn u ∧ 1 ≤ b2Fn u := by
  obtain ⟨c₁, hc1_pos, hda_lb, hb_ge1⟩ := aFn_deriv_lower_bound
  have hs1_pos : (0 : ℝ) < 1 / 5 := by norm_num
  set c₀ : ℝ := min (1 / 2) c₁
  have hc0_pos : 0 < c₀ := lt_min (by norm_num) hc1_pos
  have hc0_le1 : c₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ha_small : ∀ s ∈ Ioc (0 : ℝ) (1 / 5), c₀ * s ≤ aFn s := fun s hs => by
    rw [(abf_eq_germ ⟨hs.1, by linarith [hs.2]⟩).1]
    have hgb := germ_bounds (u := s ^ 2) (by rw [abs_of_pos (sq_pos_of_pos hs.1)]; nlinarith [hs.1, hs.2])
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (IX0 (s ^ 2) / 2) := by
      have h1 : -(1 / 2 : ℝ) ≤ IX0 (s ^ 2) / 2 := by linarith [(abs_le.mp hgb.2.2.2.2.2.2.1).1]
      exact (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2))).trans
        (Real.exp_le_exp.mpr h1)
    calc c₀ * s ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1.le
      _ ≤ Real.exp (IX0 (s ^ 2) / 2) * s := mul_le_mul_of_nonneg_right hexp hs.1.le
      _ = s * Real.exp (IX0 (s ^ 2) / 2) := mul_comm _ _
  have ha_all : ∀ s > 0, c₀ * s ≤ aFn s := fun s hs => by
    by_cases h : s ≤ 1 / 5
    · exact ha_small s ⟨hs, h⟩
    · have h' := lt_of_not_ge h; clear h; rename' h' => h
      have h15 := ha_small (1 / 5) ⟨hs1_pos, le_rfl⟩
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope aFn (fun r => Ag r * aFn r) h
        (fun t ht => (abf_hasDerivAt (by linarith [ht.1])).1.continuousAt.continuousWithinAt)
        (fun t ht => (abf_hasDerivAt (by linarith [ht.1])).1)
      have hcd : c₀ ≤ Ag c * aFn c := (min_le_right _ _).trans (hda_lb c hc.1.le)
      rw [eq_div_iff (by linarith : s - 1 / 5 ≠ 0)] at hcm
      linarith [mul_le_mul_of_nonneg_right hcd (sub_pos.mpr h).le]
  refine ⟨c₀, hc0_pos, hc0_le1, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hupos
  · have hc02 : c₀ ^ 2 ≤ 1 + 0 * hFn 0 := by
      rw [zero_mul, add_zero]; nlinarith [hc0_pos, hc0_le1]
    have hb0 : 1 ≤ b2Fn 0 := by
      rw [b2Fn_zero]
    exact ⟨hc02, hb0⟩
  · have hh1 : 1 + u * hFn u = aFn (√u) ^ 2 / u := by
      rw [hFn, if_pos hupos, mul_div_cancel₀ _ (ne_of_gt hupos), add_sub_cancel]
    have hb1' : b2Fn u = bFn (√u) ^ 2 := if_pos hupos
    rw [hh1, hb1']
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hupos]
      have ha := ha_all (√u) (Real.sqrt_pos.mpr hupos)
      calc c₀ ^ 2 * u = (c₀ * √u) ^ 2 := by rw [mul_pow, Real.sq_sqrt hupos.le]
        _ ≤ aFn (√u) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    · exact one_le_pow₀ (hb_ge1 (√u) (Real.sqrt_pos.mpr hupos))


/-! ### Part 3: Smooth complete 4D Riemannian manifold, Levi-Civita connection, Schouten soliton
equation, and non-rigidity -/

open OMA.S_mo_513659 Manifold Bundle VectorField
open scoped Classical

theorem infty_ne_zero : ((∞ : ℕ∞ω)) ≠ 0 := by simp
theorem one_le_infty : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
theorem infty_add_one_le : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
theorem minSmooth2_le_infty : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
open scoped Manifold ContDiff ENNReal

/-- Underlying type of our complete 4-manifold (`ℝ⁴` wrapped in a 1-field structure to carry its
own Riemannian metric and Riemannian path-distance `MetricSpace` without instance conflicts). -/
structure Sol4 : Type where
  vec : Model 4

def sol4Equiv : Sol4 ≃ Model 4 where
  toFun := Sol4.vec
  invFun := Sol4.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance instTopSol4 : TopologicalSpace Sol4 :=
  TopologicalSpace.induced Sol4.vec inferInstance

theorem sol4_isInducing : Topology.IsInducing Sol4.vec := ⟨rfl⟩

def sol4Homeo : Sol4 ≃ₜ Model 4 :=
  sol4Equiv.toHomeomorphOfIsInducing sol4_isInducing

def sol4Chart : OpenPartialHomeomorph Sol4 (Model 4) :=
  sol4Homeo.toOpenPartialHomeomorph

instance instChartedSol4 : ChartedSpace (Model 4) Sol4 where
  atlas := {sol4Chart}
  chartAt _ := sol4Chart
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

instance instManifoldSol4 : IsManifold 𝓘(ℝ, Model 4) ∞ Sol4 :=
  isManifold_of_contDiffOn 𝓘(ℝ, Model 4) ∞ Sol4 fun e e' he he' => by
    obtain rfl : e = sol4Chart := he
    obtain rfl : e' = sol4Chart := he'
    exact contDiff_id.contDiffOn

instance instNonemptySol4 : Nonempty Sol4 := ⟨⟨0⟩⟩
instance instConnectedSol4 : ConnectedSpace Sol4 :=
  sol4Homeo.symm.surjective.connectedSpace sol4Homeo.symm.continuous
instance instSecondCountableSol4 : SecondCountableTopology Sol4 :=
  sol4Homeo.secondCountableTopology
instance instT3Sol4 : T3Space Sol4 :=
  { toT0Space := (t0Space_iff_inseparable Sol4).mpr fun _ _ h =>
      sol4Homeo.injective (Inseparable.eq (h.map sol4Homeo.continuous))
    toRegularSpace := sol4Homeo.isInducing.regularSpace }

/-- Standard basis vector `e_i` of `Model n`. -/
theorem ofLp_add4t {x : Sol4} (a b : TangentSpace 𝓘(ℝ, Model 4) x) (k : Fin 4) :
    (a + b : Model 4).ofLp k = (a : Model 4).ofLp k + (b : Model 4).ofLp k := rfl
theorem ofLp_sub4t {x : Sol4} (a b : TangentSpace 𝓘(ℝ, Model 4) x) (k : Fin 4) :
    (a - b : Model 4).ofLp k = (a : Model 4).ofLp k - (b : Model 4).ofLp k := rfl
theorem ofLp_smul4t {x : Sol4} (c : ℝ) (a : TangentSpace 𝓘(ℝ, Model 4) x) (k : Fin 4) :
    (c • a : Model 4).ofLp k = c * (a : Model 4).ofLp k := rfl
theorem ofLp_sum4t {x : Sol4} {ι : Type*} (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, Model 4) x) (k : Fin 4) :
    ((∑ i ∈ s, f i : TangentSpace 𝓘(ℝ, Model 4) x) : Model 4).ofLp k =
      ∑ i ∈ s, (f i : Model 4).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, ofLp_add4t, ih, Finset.sum_insert ha]
theorem ofLp_add4 (a b : Model 4) (k : Fin 4) : (a + b).ofLp k = a.ofLp k + b.ofLp k := rfl
theorem ofLp_sub4 (a b : Model 4) (k : Fin 4) : (a - b).ofLp k = a.ofLp k - b.ofLp k := rfl
theorem ofLp_smul4 (c : ℝ) (a : Model 4) (k : Fin 4) : (c • a).ofLp k = c * a.ofLp k := rfl
theorem ofLp_sum4 {ι : Type*} (s : Finset ι) (f : ι → Model 4) (k : Fin 4) :
    (∑ i ∈ s, f i).ofLp k = ∑ i ∈ s, (f i).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, ofLp_add4, ih, Finset.sum_insert ha]

def stdE {n : ℕ} (i : Fin n) : Model n := EuclideanSpace.single i 1

@[simp] theorem stdE_apply {n : ℕ} (i j : Fin n) :
    (stdE i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  simp [stdE, Pi.single_apply]

/-- Radial coordinate `u(z) = z_0^2 + z_1^2` on `Model 4`. -/
def radU (z : Model 4) : ℝ := z 0 ^ 2 + z 1 ^ 2

theorem radU_nonneg (z : Model 4) : 0 ≤ radU z := by unfold radU; positivity

theorem coord_smooth {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun z : Model n => z i) :=
  (EuclideanSpace.proj i : Model n →L[ℝ] ℝ).contDiff

theorem radU_smooth : ContDiff ℝ ∞ radU :=
  ((coord_smooth 0).pow 2).add ((coord_smooth 1).pow 2)

theorem h_comp_smooth : ContDiff ℝ ∞ (fun z : Model 4 => hFn (radU z)) :=
  profiles_smooth.1.comp_contDiff radU_smooth fun z => show (-1 / 4 : ℝ) < radU z by linarith [radU_nonneg z]

theorem b2_comp_smooth : ContDiff ℝ ∞ (fun z : Model 4 => b2Fn (radU z)) :=
  profiles_smooth.2.1.comp_contDiff radU_smooth fun z => show (-1 / 4 : ℝ) < radU z by linarith [radU_nonneg z]

theorem phi_comp_smooth : ContDiff ℝ ∞ (fun z : Model 4 => phiFn (radU z)) :=
  profiles_smooth.2.2.comp_contDiff radU_smooth fun z => show (-1 / 4 : ℝ) < radU z by linarith [radU_nonneg z]

/-- Smooth symmetric positive-definite `4 × 4` metric matrix `g_{ij}(z)` on `Model 4`. -/
def gMat (z : Model 4) (i j : Fin 4) : ℝ :=
  let h := hFn (radU z)
  let b2 := b2Fn (radU z)
  match i, j with
  | 0, 0 => 1 + h * z 1 ^ 2
  | 0, 1 => -(h * z 0 * z 1)
  | 1, 0 => -(h * z 0 * z 1)
  | 1, 1 => 1 + h * z 0 ^ 2
  | 2, 2 => b2
  | 3, 3 => b2
  | _, _ => 0

theorem gMat_symm (z : Model 4) (i j : Fin 4) : gMat z i j = gMat z j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gMat_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun z : Model 4 => gMat z i j) := by
  have h0 := coord_smooth (n := 4) 0
  have h1 := coord_smooth (n := 4) 1
  fin_cases i <;> fin_cases j <;> simp only [gMat]
  · exact contDiff_const.add (h_comp_smooth.mul (h1.pow 2))
  · exact ((h_comp_smooth.mul h0).mul h1).neg
  · exact contDiff_const
  · exact contDiff_const
  · exact ((h_comp_smooth.mul h0).mul h1).neg
  · exact contDiff_const.add (h_comp_smooth.mul (h0.pow 2))
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact b2_comp_smooth
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact b2_comp_smooth

/-- Global lower-bound constant `0 < c0Sol ≤ 1` from `profiles_lower_bound`. -/
def c0Sol : ℝ := profiles_lower_bound.choose

theorem c0Sol_spec :
    0 < c0Sol ∧ c0Sol ≤ 1 ∧ ∀ u : ℝ, 0 ≤ u → c0Sol ^ 2 ≤ 1 + u * hFn u ∧ 1 ≤ b2Fn u :=
  profiles_lower_bound.choose_spec

/-- Explicit inverse matrix `g^{ij}(z)` of `gMat z`. -/
def gInv (z : Model 4) (i j : Fin 4) : ℝ :=
  let h := hFn (radU z)
  let d := 1 + radU z * h
  let b2 := b2Fn (radU z)
  match i, j with
  | 0, 0 => (1 + h * z 0 ^ 2) / d
  | 0, 1 => (h * z 0 * z 1) / d
  | 1, 0 => (h * z 0 * z 1) / d
  | 1, 1 => (1 + h * z 1 ^ 2) / d
  | 2, 2 => b2⁻¹
  | 3, 3 => b2⁻¹
  | _, _ => 0

theorem gInv_symm (z : Model 4) (i j : Fin 4) : gInv z i j = gInv z j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gInv_mul_gMat (z : Model 4) (i j : Fin 4) :
    (∑ m : Fin 4, gInv z i m * gMat z m j) = if i = j then 1 else 0 := by
  rcases c0Sol_spec with ⟨hc0, _, hbd⟩
  rcases hbd (radU z) (radU_nonneg z) with ⟨hd, hb⟩
  have hd0 : 1 + radU z * hFn (radU z) ≠ 0 := ne_of_gt ((sq_pos_of_pos hc0).trans_le hd)
  have hb0 : b2Fn (radU z) ≠ 0 := by linarith
  have hb0' : b2Fn (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) ≠ 0 := hb0
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, gInv, gMat, radU] at hd0 ⊢ <;>
    field_simp [hd0, hb0'] <;> try ring

theorem gInv_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun z : Model 4 => gInv z i j) := by
  have h0 := coord_smooth (n := 4) 0
  have h1 := coord_smooth (n := 4) 1
  have hd_sm : ContDiff ℝ ∞ (fun z : Model 4 => 1 + radU z * hFn (radU z)) :=
    contDiff_const.add (radU_smooth.mul h_comp_smooth)
  have hd_ne : ∀ z : Model 4, 1 + radU z * hFn (radU z) ≠ 0 := fun z =>
    ne_of_gt ((sq_pos_of_pos c0Sol_spec.1).trans_le (c0Sol_spec.2.2 _ (radU_nonneg z)).1)
  have hb_ne : ∀ z : Model 4, b2Fn (radU z) ≠ 0 := fun z =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (c0Sol_spec.2.2 _ (radU_nonneg z)).2)
  fin_cases i <;> fin_cases j <;> simp only [gInv]
  · exact (contDiff_const.add (h_comp_smooth.mul (h0.pow 2))).div hd_sm hd_ne
  · exact ((h_comp_smooth.mul h0).mul h1).div hd_sm hd_ne
  · exact contDiff_const
  · exact contDiff_const
  · exact ((h_comp_smooth.mul h0).mul h1).div hd_sm hd_ne
  · exact (contDiff_const.add (h_comp_smooth.mul (h1.pow 2))).div hd_sm hd_ne
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact b2_comp_smooth.inv hb_ne
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact b2_comp_smooth.inv hb_ne

/-- Continuous bilinear Riemannian metric tensor `g_z : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ`. -/
def gBilin (z : Model 4) : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, gMat z i j •
    ((EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ))

theorem gBilin_apply (z v w : Model 4) :
    gBilin z v w = ∑ i : Fin 4, ∑ j : Fin 4, gMat z i j * (v i * w j) := by
  simp [gBilin, mul_comm, mul_left_comm, mul_assoc]

theorem gBilin_formula (z v w : Model 4) :
    gBilin z v w =
      (v 0 * w 0 + v 1 * w 1) +
      hFn (radU z) * (-z 1 * v 0 + z 0 * v 1) * (-z 1 * w 0 + z 0 * w 1) +
      b2Fn (radU z) * (v 2 * w 2 + v 3 * w 3) := by
  rw [gBilin_apply]
  simp only [Fin.sum_univ_four, gMat]
  ring

theorem gBilin_zero_left (x v : Model 4) : gBilin x 0 v = 0 := by
  rw [gBilin_apply]; simp

theorem gBilin_add_left (x u₁ u₂ v : Model 4) :
    gBilin x (u₁ + u₂) v = gBilin x u₁ v + gBilin x u₂ v := by
  simp only [gBilin_apply, ofLp_add4, add_mul, mul_add, Finset.sum_add_distrib]

theorem gBilin_neg_left (x u v : Model 4) : gBilin x (-u) v = -gBilin x u v := by
  have h := gBilin_add_left x u (-u) v
  rw [add_neg_cancel, gBilin_zero_left] at h; linarith

theorem gBilin_smul_left (x : Model 4) (c : ℝ) (u v : Model 4) :
    gBilin x (c • u) v = c * gBilin x u v := by
  simp only [gBilin_apply, ofLp_smul4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gBilin_symm (z v w : Model 4) : gBilin z v w = gBilin z w v := by
  rw [gBilin_formula, gBilin_formula]; ring

/-- Uniform Euclidean coercivity `c0Sol ^ 2 * ‖v‖ ^ 2 ≤ gBilin z v v` everywhere on `ℝ⁴`. -/
theorem gBilin_lower (z v : Model 4) : c0Sol ^ 2 * ‖v‖ ^ 2 ≤ gBilin z v v := by
  rcases c0Sol_spec with ⟨hc0, hc1, hbd⟩
  rcases hbd (radU z) (radU_nonneg z) with ⟨hd, hb⟩
  have hc02 : c0Sol ^ 2 ≤ 1 := by nlinarith
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_four]
    simp [Real.norm_eq_abs]
  rw [hnorm, gBilin_formula]
  have h23 : c0Sol ^ 2 * (v 2 ^ 2 + v 3 ^ 2) ≤ b2Fn (radU z) * (v 2 ^ 2 + v 3 ^ 2) :=
    mul_le_mul_of_nonneg_right (hc02.trans hb) (by positivity)
  have h01 : c0Sol ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤
      (v 0 * v 0 + v 1 * v 1) +
        hFn (radU z) * (-z 1 * v 0 + z 0 * v 1) * (-z 1 * v 0 + z 0 * v 1) := by
    rcases eq_or_lt_of_le (radU_nonneg z) with hu0 | hupos
    · have hz0 : z 0 = 0 := by unfold radU at hu0; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      have hz1 : z 1 = 0 := by unfold radU at hu0; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      rw [hz0, hz1]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · refine le_of_mul_le_mul_left ?_ hupos
      have hlag : radU z * (v 0 ^ 2 + v 1 ^ 2) =
          (z 0 * v 0 + z 1 * v 1) ^ 2 + (-z 1 * v 0 + z 0 * v 1) ^ 2 := by unfold radU; ring
      have hid : radU z * ((v 0 * v 0 + v 1 * v 1) +
            hFn (radU z) * (-z 1 * v 0 + z 0 * v 1) * (-z 1 * v 0 + z 0 * v 1)) =
          (z 0 * v 0 + z 1 * v 1) ^ 2 +
            (1 + radU z * hFn (radU z)) * (-z 1 * v 0 + z 0 * v 1) ^ 2 := by unfold radU; ring
      rw [hid, ← mul_assoc, mul_comm (radU z), mul_assoc, hlag]
      nlinarith [sq_nonneg (z 0 * v 0 + z 1 * v 1), sq_nonneg (-z 1 * v 0 + z 0 * v 1)]
  linarith

def solRiemMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Model 4) ∞ (Model 4)
      (fun x : Sol4 => TangentSpace 𝓘(ℝ, Model 4) x) where
  inner x := gBilin x.vec
  symm x v w := gBilin_symm x.vec v w
  pos x v hv := lt_of_lt_of_le (mul_pos (sq_pos_of_pos c0Sol_spec.1)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))) (gBilin_lower x.vec v)
  isVonNBounded x := by
    refine (NormedSpace.isVonNBounded_ball ℝ (Model 4) c0Sol⁻¹).subset fun v hv => ?_
    change gBilin x.vec v v < 1 at hv
    let vm : Model 4 := v
    have hv' : gBilin x.vec vm vm < 1 := hv
    have hc0 := c0Sol_spec.1
    have h1 : (c0Sol * ‖vm‖) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, one_pow]; exact (gBilin_lower x.vec vm).trans_lt hv'
    have h2 : c0Sol * ‖vm‖ < 1 := by nlinarith [norm_nonneg vm]
    change vm ∈ Metric.ball (0 : Model 4) c0Sol⁻¹
    rw [Metric.mem_ball, dist_zero_right, ← one_div, lt_div_iff₀' hc0]
    exact h2
  contMDiff := by
    have hg_sm : ContDiff ℝ ∞ gBilin := by
      letI ng1 : NormedAddCommGroup (Model 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
      letI ns1 : NormedSpace ℝ (Model 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
      letI ng2 : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI ns2 : NormedSpace ℝ (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedSpace
      unfold gBilin
      refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
      exact (gMat_smooth i j).smul contDiff_const
    intro x
    refine (contMDiffAt_section x).mpr ?_
    have hvec : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ Sol4.vec x :=
      contMDiffAt_iff.mpr ⟨sol4Homeo.continuous.continuousAt,
        contDiffWithinAt_id.congr (fun _ _ => rfl) rfl⟩
    refine (hg_sm.contDiffAt.contMDiffAt.comp x hvec).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => ?_)
    have hsc : Sol4.vec ∘ Sol4.mk = (id : Model 4 → Model 4) := rfl
    let tr := trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x
    have htr : ∀ u : TangentSpace 𝓘(ℝ, Model 4) y, (tr ⟨y, u⟩).2 = (u : Model 4) := fun u => by
      simp [tr, TangentBundle.trivializationAt_apply, sol4Chart, sol4Homeo, sol4Equiv, hsc]; rfl
    have hyb : y ∈ tr.baseSet := trivial
    have hsy : ∀ u : Model 4, (tr.symm y u : Model 4) = u := fun u =>
      (htr (tr.symm y u)).symm.trans (congr_arg Prod.snd (tr.apply_mk_symm hyb u))
    let trR := trivializationAt ℝ (fun _ : Sol4 => ℝ) x
    have hybR : y ∈ trR.baseSet := Set.mem_univ y
    let tr2 := trivializationAt (Model 4 →L[ℝ] ℝ)
      (fun z : Sol4 => TangentSpace 𝓘(ℝ, Model 4) z →L[ℝ] ℝ) x
    have hyb2 : y ∈ tr2.baseSet := ⟨hyb, hybR⟩
    have h2 := congr_fun (tr2.coe_linearMapAt_of_mem (R := ℝ) hyb2)
      ((gBilin y.vec).comp (tr.symmL ℝ y) v)
    have hR : ∀ r : ℝ, trR.continuousLinearMapAt ℝ y r = r := fun r => by
      rw [Trivialization.continuousLinearMapAt_apply]
      exact congr_fun (trR.coe_linearMapAt_of_mem (R := ℝ) hybR) r
    have h3 : (tr2 ⟨y, (gBilin y.vec).comp (tr.symmL ℝ y) v⟩).2 w =
        gBilin y.vec (tr.symm y v : Model 4) (tr.symm y w : Model 4) := by
      simp only [tr2, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply]
      rw [hR _]
      have hvw : tr.symmL ℝ y w = tr.symm y w := tr.symmL_apply hyb w
      have hvv : tr.symmL ℝ y v = tr.symm y v := tr.symmL_apply hyb v
      change gBilin y.vec (tr.symmL ℝ y v) (tr.symmL ℝ y w) = _
      rw [hvv, hvw]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
    exact (congr_arg (fun L : Model 4 →L[ℝ] ℝ => L w) h2).trans
      (h3.trans (by rw [hsy v, hsy w]; rfl))

instance instRiemBundleSol4 : RiemannianBundle (fun x : Sol4 => TangentSpace 𝓘(ℝ, Model 4) x) :=
  ⟨solRiemMetric.toRiemannianMetric⟩

instance instSmoothRiemBundleSol4 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Model 4) ∞ (Model 4)
      (fun x : Sol4 => TangentSpace 𝓘(ℝ, Model 4) x) :=
  ⟨⟨fun x => gBilin x.vec, solRiemMetric.contMDiff, fun _ _ _ => rfl⟩⟩

instance instContRiemBundleSol4 :
    IsContinuousRiemannianBundle (Model 4)
      (fun x : Sol4 => TangentSpace 𝓘(ℝ, Model 4) x) :=
  ⟨⟨fun x => gBilin x.vec, solRiemMetric.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

theorem sol4_inner_eq (x : Sol4) (v w : TangentSpace 𝓘(ℝ, Model 4) x) :
    inner ℝ v w = gBilin x.vec (v : Model 4) (w : Model 4) := rfl

theorem sol4_norm_ge (x : Sol4) (v : TangentSpace 𝓘(ℝ, Model 4) x) :
    c0Sol * ‖(letI vm : Model 4 := v; vm)‖ ≤ ‖v‖ := by
  let vm : Model 4 := v
  calc c0Sol * ‖vm‖
      = √((c0Sol * ‖vm‖) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg c0Sol_spec.1.le (norm_nonneg vm))).symm
    _ ≤ √(gBilin x.vec vm vm) :=
        Real.sqrt_le_sqrt (by rw [mul_pow]; exact gBilin_lower x.vec vm)
    _ = ‖v‖ := by rw [norm_eq_sqrt_real_inner, sol4_inner_eq]

/-- Every pair of points in `Sol4` has finite Riemannian distance, bounded below by `c0Sol` times
the Euclidean distance on `Model 4`. -/
theorem sol4_edist_bounds (x y : Sol4) :
    riemannianEDist 𝓘(ℝ, Model 4) x y ≠ ⊤ ∧
    ENNReal.ofReal (c0Sol * dist x.vec y.vec) ≤ riemannianEDist 𝓘(ℝ, Model 4) x y := by
  refine ⟨?_, ?_⟩
  · -- Straight-line path `γ t = ⟨(1 - t) • x.vec + t • y.vec⟩` has finite length
    let γ : ℝ → Sol4 := fun t => ⟨(1 - t) • x.vec + t • y.vec⟩
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) ∞ γ := by
      intro t
      refine contMDiffAt_iff.mpr ⟨(sol4Homeo.symm.continuous.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousAt, ?_⟩
      change ContDiffWithinAt ℝ ∞ (fun s : ℝ => (1 - s) • x.vec + s • y.vec) _ t
      exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).contDiffAt.contDiffWithinAt
    have hle : riemannianEDist 𝓘(ℝ, Model 4) x y ≤
        pathELength 𝓘(ℝ, Model 4) γ 0 1 :=
      riemannianEDist_le_pathELength (hγ_sm.of_le (by simp)).contMDiffOn
        (by simp [γ]) (by simp [γ]) zero_le_one
    -- Bound the integrand uniformly on `Icc 0 1` by compactness!
    have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (Continuous.continuousOn (by
        have hgs : Continuous (fun t : ℝ => gBilin (γ t).vec (y.vec - x.vec) (y.vec - x.vec)) := by
          simp only [gBilin_apply]
          exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
            ((gMat_smooth i j).continuous.comp
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))).mul continuous_const
        exact Real.continuous_sqrt.comp hgs))
    set B : ℝ := max M 0
    have hfin : pathELength 𝓘(ℝ, Model 4) γ 0 1 ≤ ENNReal.ofReal B := by
      calc pathELength 𝓘(ℝ, Model 4) γ 0 1
          = ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) γ t 1‖ₑ :=
            pathELength_eq_lintegral_mfderiv_Icc
        _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal B := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x.vec + s • y.vec)
                (y.vec - x.vec) t :=
              ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x.vec).add
                ((hasDerivAt_id t).smul_const y.vec)).congr_deriv (by ext i; simp; ring)
            have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) γ t 1 : Model 4) = y.vec - x.vec := by
              have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) γ t :=
                (hγ_sm t).mdifferentiableAt infty_ne_zero
              have hfn : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) t γ =
                  fun s : ℝ => (1 - s) • x.vec + s • y.vec := rfl
              have hmf0 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) γ t 1 : Model 4) =
                  fderiv ℝ (fun s : ℝ => (1 - s) • x.vec + s • y.vec) t 1 := by
                simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; rfl
              rw [hmf0, h1.hasFDerivAt.fderiv]; simp; rfl
            have hMt0 := hM t ht
            rw [Real.norm_eq_abs] at hMt0
            have hMt : √(gBilin (γ t).vec (y.vec - x.vec) (y.vec - x.vec)) ≤ M :=
              (le_abs_self _).trans hMt0
            rw [← ofReal_norm_eq_enorm, norm_eq_sqrt_real_inner, sol4_inner_eq, hmf]
            exact ENNReal.ofReal_le_ofReal (hMt.trans (le_max_left M 0))
        _ = ENNReal.ofReal B := by simp [Real.volume_Icc]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans hfin)
  · -- Lower bound: every C^1 path `γ` on `[0, 1]` from `x` to `y` maps to a C^1 path `Sol4.vec ∘ γ`
    -- in `Model 4`, with pointwise tangent norm ≥ `c0Sol * ‖(vec ∘ γ)'‖`!
    rw [riemannianEDist]
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    let e : ℝ → Sol4 := γ ∘ Set.projIcc 0 1 zero_le_one
    have hv : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) 1 Sol4.vec := fun z =>
      contMDiffAt_iff.mpr ⟨sol4Homeo.continuous.continuousAt,
        contDiffWithinAt_id.congr (fun _ _ => rfl) rfl⟩
    have he_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) 1 e (Icc 0 1) :=
      hγ.comp_contMDiffOn contMDiffOn_projIcc
    have hvec_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) 1 (Sol4.vec ∘ e) (Icc 0 1) :=
      hv.comp_contMDiffOn he_c1
    have heucl : edist x.vec y.vec ≤
        pathELength 𝓘(ℝ, Model 4) (Sol4.vec ∘ e) 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Model 4)) x.vec y.vec]
      exact riemannianEDist_le_pathELength hvec_c1 (by simp [e]) (by simp [e]) zero_le_one
    rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
    change _ ≤ pathELength 𝓘(ℝ, Model 4) e 0 1
    calc ENNReal.ofReal (c0Sol * dist x.vec y.vec)
        = ENNReal.ofReal c0Sol * edist x.vec y.vec := by
          rw [ENNReal.ofReal_mul c0Sol_spec.1.le, edist_dist]
      _ ≤ ENNReal.ofReal c0Sol *
          pathELength 𝓘(ℝ, Model 4) (Sol4.vec ∘ e) 0 1 := by gcongr
      _ = ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal c0Sol *
            ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) (Sol4.vec ∘ e) (Icc 0 1) t 1‖ₑ := by
          rw [pathELength_eq_lintegral_mfderivWithin_Icc,
            ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ pathELength 𝓘(ℝ, Model 4) e 0 1 := by
          rw [pathELength_eq_lintegral_mfderivWithin_Icc]
          refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have hveq : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) (Sol4.vec ∘ e) (Icc 0 1) t 1 : Model 4) =
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) e (Icc 0 1) t 1 : Model 4) := by
            have hu := uniqueDiffOn_Icc zero_lt_one t ht
            have hvd : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (e t) :=
              (hv (e t)).mdifferentiableAt one_ne_zero
            rw [mfderivWithin_comp t hvd ((he_c1 t ht).mdifferentiableWithinAt one_ne_zero)
              (mapsTo_univ _ _) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)]
            have hvid : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (e t) =
                (ContinuousLinearMap.id ℝ (Model 4) :
                  TangentSpace 𝓘(ℝ, Model 4) (e t) →L[ℝ] Model 4) := by
              have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (e t) Sol4.vec = id := rfl
              refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hvd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
            rw [mfderivWithin_univ, ContinuousLinearMap.comp_apply, hvid]; rfl
          have hge := sol4_norm_ge (e t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) e (Icc 0 1) t 1)
          rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
            ← ENNReal.ofReal_mul c0Sol_spec.1.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnt : ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) (Sol4.vec ∘ e) (Icc 0 1) t 1‖ =
              ‖(letI vm : Model 4 := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) e (Icc 0 1) t 1; vm)‖ :=
            norm_tangentSpace_vectorSpace.trans (congr_arg (fun u : Model 4 => ‖u‖) hveq)
          exact hnt.symm ▸ hge

/-- Exact Riemannian `MetricSpace` on `Sol4` with the same underlying topology `instTopSol4`. -/
instance instMetricSol4 : MetricSpace Sol4 :=
  (EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Model 4) Sol4).toMetricSpace
    fun x y => (sol4_edist_bounds x y).1

instance instRiemManifoldSol4 : IsRiemannianManifold 𝓘(ℝ, Model 4) Sol4 :=
  ⟨fun _ _ => rfl⟩

instance instCompleteSol4 : CompleteSpace Sol4 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hdist : ∀ x y : Sol4, c0Sol * dist x.vec y.vec ≤ dist x y := fun x y => by
    have h := (sol4_edist_bounds x y).2
    have hed : edist x y = ENNReal.ofReal (dist x y) := edist_dist x y
    change _ ≤ edist x y at h
    rw [hed] at h
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h
  have hu_vec : CauchySeq (fun n => (u n).vec) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (c0Sol * ε) (mul_pos c0Sol_spec.1 hε)
    exact ⟨N, fun m hm n hn => lt_of_mul_lt_mul_left
      ((hdist (u m) (u n)).trans_lt (hN m hm n hn)) c0Sol_spec.1.le⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu_vec
  refine ⟨⟨z⟩, ?_⟩
  exact sol4Homeo.symm.continuous.continuousAt.tendsto.comp hz

/-! ### Explicit Levi-Civita connection, Koszul formula, polar soliton identity, and non-rigidity -/

/-- Smooth potential function `solF(x) = phiFn(x_0^2 + x_1^2)` on `Sol4`. -/
def solF (x : Sol4) : ℝ := phiFn (radU x.vec)

theorem sol4_vec_smooth : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ Sol4.vec := fun _ =>
  contMDiffAt_iff.mpr ⟨sol4Homeo.continuous.continuousAt,
    contDiffWithinAt_id.congr (fun _ _ => rfl) rfl⟩

theorem sol4_mk_smooth : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ Sol4.mk := fun _ =>
  contMDiffAt_iff.mpr ⟨sol4Homeo.symm.continuous.continuousAt,
    contDiffWithinAt_id.congr (fun _ _ => rfl) rfl⟩

theorem sol4_smooth_iff {f : Sol4 → ℝ} :
    ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) ∞ f ↔ ContDiff ℝ ∞ (fun z : Model 4 => f ⟨z⟩) :=
  ⟨fun hf => (hf.comp sol4_mk_smooth).contDiff,
   fun hf => hf.contMDiff.comp sol4_vec_smooth⟩

theorem sol4_field_smooth_iff {X : VField 4 Sol4} :
    IsSmoothField X ↔ ContDiff ℝ ∞ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) := by
  constructor
  · intro hX
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    have h := (contMDiffAt_section (⟨z⟩ : Sol4)).mp (hX ⟨z⟩)
    have htriv : ∀ y : Model 4,
        (trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) (⟨z⟩ : Sol4) ⟨⟨y⟩, X ⟨y⟩⟩).2 =
          (X ⟨y⟩ : Model 4) := fun y => by
      have hsc : Sol4.vec ∘ Sol4.mk = (id : Model 4 → Model 4) := rfl; simp [TangentBundle.trivializationAt_apply, sol4Chart, sol4Homeo, sol4Equiv, hsc]; rfl
    exact ((h.comp z (sol4_mk_smooth z)).contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (htriv y).symm)
  · intro hX x
    rw [contMDiffAt_section x]
    have htriv : ∀ y : Sol4,
        (trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x ⟨y, X y⟩).2 =
          (X y : Model 4) := fun y => by
      have hsc : Sol4.vec ∘ Sol4.mk = (id : Model 4 → Model 4) := rfl; simp [TangentBundle.trivializationAt_apply, sol4Chart, sol4Homeo, sol4Equiv, hsc]; rfl
    exact (hX.contMDiff.comp sol4_vec_smooth x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => htriv y)

theorem sol4_mdiff_fun_iff {f : Sol4 → ℝ} {x : Sol4} :
    MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) f x ↔
      DifferentiableAt ℝ (fun z : Model 4 => f ⟨z⟩) x.vec :=
  ⟨fun hf => (hf.comp x.vec ((sol4_mk_smooth x.vec).mdifferentiableAt infty_ne_zero)).differentiableAt,
   fun hf => hf.mdifferentiableAt.comp x ((sol4_vec_smooth x).mdifferentiableAt infty_ne_zero)⟩

theorem sol4_mdiff_field_imp {Y : VField 4 Sol4} {x : Sol4}
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓘(ℝ, Model 4)).tangent
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, Model 4) Sol4)) x) :
    DifferentiableAt ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec := by
  have h := (mdifferentiableAt_section (IB := 𝓘(ℝ, Model 4)) (s := Y) (b₀ := x)).mp hY
  have htriv : ∀ y : Model 4,
      (trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x ⟨⟨y⟩, Y ⟨y⟩⟩).2 =
        (Y ⟨y⟩ : Model 4) := fun y => by
    have hsc : Sol4.vec ∘ Sol4.mk = (id : Model 4 → Model 4) := rfl; simp [TangentBundle.trivializationAt_apply, sol4Chart, sol4Homeo, sol4Equiv, hsc]; rfl
  have hmc : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
      ((fun p : Sol4 => (trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x ⟨p, Y p⟩).2) ∘
        Sol4.mk) x.vec :=
    h.comp x.vec ((sol4_mk_smooth x.vec).mdifferentiableAt infty_ne_zero)
  have hd : DifferentiableAt ℝ
      (fun y : Model 4 => (trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x
        ⟨⟨y⟩, Y ⟨y⟩⟩).2) x.vec := hmc.differentiableAt
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (htriv y).symm)

theorem sol4_dirDeriv_eq {f : Sol4 → ℝ} {x : Sol4}
    (hf : DifferentiableAt ℝ (fun z : Model 4 => f ⟨z⟩) x.vec) (X : VField 4 Sol4) :
    dirDeriv f X x = fderiv ℝ (fun z : Model 4 => f ⟨z⟩) x.vec (X x : Model 4) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) f x := sol4_mdiff_fun_iff.mpr hf
  have hc := mfderiv_comp x.vec hmd ((sol4_mk_smooth x.vec).mdifferentiableAt infty_ne_zero)
  rw [mfderiv_eq_fderiv] at hc
  have hid : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.mk x.vec (X x : Model 4) = X x := by
    have hmkd := (sol4_mk_smooth x.vec).mdifferentiableAt infty_ne_zero
    have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) x.vec Sol4.mk = id := rfl
    have hm : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.mk x.vec =
        (ContinuousLinearMap.id ℝ (Model 4) : Model 4 →L[ℝ] TangentSpace 𝓘(ℝ, Model 4) x) := by
      refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hmkd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
    rw [hm]; rfl
  have h1 : (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) f x)
      (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.mk x.vec (X x : Model 4)) =
      fderiv ℝ (fun z : Model 4 => f ⟨z⟩) x.vec (X x : Model 4) :=
    (congr_arg (fun L : Model 4 →L[ℝ] ℝ => L (X x : Model 4)) hc).symm
  rwa [hid] at h1

theorem sol4_mlieBracket_eq {X Y : VField 4 Sol4} {x : Sol4}
    (_hX : DifferentiableAt ℝ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) x.vec)
    (_hY : DifferentiableAt ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec) :
    (mlieBracket 𝓘(ℝ, Model 4) X Y x : Model 4) =
      fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (X x : Model 4) -
      fderiv ℝ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) x.vec (Y x : Model 4) := by
  have hinv_id : ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ (Model 4)) =
      ContinuousLinearMap.id ℝ (Model 4) :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ (Model 4))
  have hmf_vec : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (extChartAt 𝓘(ℝ, Model 4) x) x =
      (ContinuousLinearMap.id ℝ (Model 4) : TangentSpace 𝓘(ℝ, Model 4) x →L[ℝ] Model 4) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (extChartAt 𝓘(ℝ, Model 4) x) x :=
      (sol4_vec_smooth x).mdifferentiableAt infty_ne_zero
    have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) x (extChartAt 𝓘(ℝ, Model 4) x) =
        id := rfl
    refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
  have hmp : ∀ Z : VField 4 Sol4,
      mpullbackWithin 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (extChartAt 𝓘(ℝ, Model 4) x).symm Z
        (range 𝓘(ℝ, Model 4)) = fun z : Model 4 => (Z ⟨z⟩ : Model 4) := fun Z => by
    funext z
    have hsym : (extChartAt 𝓘(ℝ, Model 4) x).symm = Sol4.mk := rfl
    have hmd : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.mk z :=
      (sol4_mk_smooth z).mdifferentiableAt infty_ne_zero
    have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) z Sol4.mk = id := rfl
    have hmk : mfderivWithin 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.mk (range 𝓘(ℝ, Model 4)) z =
        (ContinuousLinearMap.id ℝ (Model 4) :
          Model 4 →L[ℝ] TangentSpace 𝓘(ℝ, Model 4) (⟨z⟩ : Sol4)) := by
      have hr : range 𝓘(ℝ, Model 4) = univ := range_id; rw [hr, mfderivWithin_univ]; refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
    simp only [mpullbackWithin_apply, hsym, hmk]
    exact congr_arg (fun L : Model 4 →L[ℝ] Model 4 => L (Z ⟨z⟩)) hinv_id
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, hmp X, hmp Y]
  have hset : (extChartAt 𝓘(ℝ, Model 4) x).symm ⁻¹' (univ : Set Sol4) ∩ range 𝓘(ℝ, Model 4) =
      univ := by simp
  rw [hset]; simp only [VectorField.lieBracketWithin, fderivWithin_univ]
  have hinv_v : ContinuousLinearMap.inverse
      (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (extChartAt 𝓘(ℝ, Model 4) x) x) =
      (ContinuousLinearMap.id ℝ (Model 4) : Model 4 →L[ℝ] TangentSpace 𝓘(ℝ, Model 4) x) := by
    rw [hmf_vec]; exact hinv_id
  have hY' : fderivWithin ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) univ x.vec =
      fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec := congr_fun fderivWithin_univ x.vec
  have hX' : fderivWithin ℝ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) univ x.vec =
      fderiv ℝ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) x.vec := congr_fun fderivWithin_univ x.vec
  rw [hinv_v]
  change fderivWithin ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) univ x.vec (X x) -
      fderivWithin ℝ (fun z : Model 4 => (X ⟨z⟩ : Model 4)) univ x.vec (Y x) = _
  rw [hY', hX']

theorem solF_smooth : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) ∞ solF :=
  sol4_smooth_iff.mpr phi_comp_smooth

/-- Partial derivative `∂_k g_{ij}(z)` and Christoffel symbols `Γ^l_{ij}(z)` on `Model 4`. -/
def dgMat (z : Model 4) (k i j : Fin 4) : ℝ :=
  fderiv ℝ (fun y => gMat y i j) z (stdE k)

def gammaSol (z : Model 4) (l i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ m : Fin 4, gInv z l m * (dgMat z i j m + dgMat z j i m - dgMat z m i j)

theorem dgMat_smooth (k i j : Fin 4) : ContDiff ℝ ∞ (fun z => dgMat z k i j) :=
  ((gMat_smooth i j).fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).clm_apply contDiff_const

theorem gammaSol_smooth (l i j : Fin 4) : ContDiff ℝ ∞ (fun z => gammaSol z l i j) :=
  contDiff_const.mul <| ContDiff.sum fun m _ =>
    (gInv_smooth l m).mul (((dgMat_smooth i j m).add (dgMat_smooth j i m)).sub (dgMat_smooth m i j))

theorem gammaSol_symm (z : Model 4) (l i j : Fin 4) : gammaSol z l i j = gammaSol z l j i := by
  unfold gammaSol; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  have hsym : dgMat z m i j = dgMat z m j i := by
    simp only [dgMat, show (fun y => gMat y i j) = fun y => gMat y j i from
      funext fun y => gMat_symm y i j]
  rw [hsym]; ring

theorem gMat_mul_gammaSol (z : Model 4) (k i j : Fin 4) :
    (∑ l : Fin 4, gMat z k l * gammaSol z l i j) =
      (1 / 2) * (dgMat z i j k + dgMat z j i k - dgMat z k i j) := by
  simp only [gammaSol, Finset.mul_sum, ← mul_assoc]
  have h1 : (∑ l : Fin 4, ∑ m : Fin 4, gMat z k l * (1 / 2) * gInv z l m *
        (dgMat z i j m + dgMat z j i m - dgMat z m i j)) =
      (1 / 2) * ∑ m : Fin 4, (∑ l : Fin 4, gInv z m l * gMat z l k) *
        (dgMat z i j m + dgMat z j i m - dgMat z m i j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gInv_symm z m l, gMat_symm z l k]; ring
  rw [h1]; simp [gInv_mul_gMat]

/-- Raw Christoffel covariant derivative operator on `Sol4`. -/
def solCovFun (Y : VField 4 Sol4) (x : Sol4) :
    TangentSpace 𝓘(ℝ, Model 4) x →L[ℝ] TangentSpace 𝓘(ℝ, Model 4) x :=
  fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec +
    ∑ l : Fin 4, ∑ i : Fin 4,
      ((∑ j : Fin 4, (Y x : Model 4).ofLp j * gammaSol x.vec l i j) •
        (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)).smulRight (stdE l)

theorem solCovFun_apply (Y : VField 4 Sol4) (x : Sol4) (v : TangentSpace 𝓘(ℝ, Model 4) x) :
    (solCovFun Y x v : Model 4) =
      fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (v : Model 4) +
      ∑ l : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4,
        (v : Model 4).ofLp i * (Y x : Model 4).ofLp j * gammaSol x.vec l i j) • stdE l := by
  refine PiLp.ext fun k => ?_
  have hL : (solCovFun Y x v : Model 4).ofLp k =
      (fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (v : Model 4)).ofLp k +
      ∑ i : Fin 4, (∑ j : Fin 4, (Y x : Model 4).ofLp j * gammaSol x.vec k i j) *
        (v : Model 4).ofLp i := by
    change (fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (v : Model 4) +
      ∑ l : Fin 4, ∑ i : Fin 4,
        ((∑ j : Fin 4, (Y x : Model 4).ofLp j * gammaSol x.vec l i j) *
          (v : Model 4).ofLp i) • stdE l).ofLp k = _
    simp only [ofLp_add4, ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero]
    congr 1; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hR : (fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (v : Model 4) +
      ∑ l : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4,
        (v : Model 4).ofLp i * (Y x : Model 4).ofLp j * gammaSol x.vec l i j) • stdE l).ofLp k =
      (fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) x.vec (v : Model 4)).ofLp k +
      ∑ i : Fin 4, ∑ j : Fin 4,
        (v : Model 4).ofLp i * (Y x : Model 4).ofLp j * gammaSol x.vec k i j := by
    simp only [ofLp_add4, ofLp_sum4, ofLp_smul4,
      stdE_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hL, hR]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

/-- The smooth Levi-Civita `Connection 4 Sol4` on `Sol4`. -/
def solCov : Connection 4 Sol4 where
  toFun := solCovFun
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z x} hY hZ _ => by
        have dY := sol4_mdiff_field_imp hY
        have dZ := sol4_mdiff_field_imp hZ
        let Ym : Model 4 → Model 4 := fun z => Y ⟨z⟩
        let Zm : Model 4 → Model 4 := fun z => Z ⟨z⟩
        have hf : fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4) + (Z ⟨z⟩ : Model 4)) x.vec =
            fderiv ℝ Ym x.vec + fderiv ℝ Zm x.vec :=
          (dY.hasFDerivAt.add dZ.hasFDerivAt).fderiv
        refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
        have hcoord : ∀ W : VField 4 Sol4, (solCovFun W x v : Model 4).ofLp k =
            (fderiv ℝ (fun z : Model 4 => (W ⟨z⟩ : Model 4)) x.vec (v : Model 4)).ofLp k +
              ∑ i : Fin 4, ∑ j : Fin 4,
                (v : Model 4).ofLp i * (W x : Model 4).ofLp j * gammaSol x.vec k i j := fun W => by
          rw [solCovFun_apply]; simp [WithLp.ofLp_sum, stdE_apply]
        change (solCovFun (Y + Z) x v : Model 4).ofLp k =
          (solCovFun Y x v : Model 4).ofLp k + (solCovFun Z x v : Model 4).ofLp k
        rw [hcoord (Y + Z), hcoord Y, hcoord Z]
        change (fderiv ℝ (fun z : Model 4 => (Y ⟨z⟩ : Model 4) + (Z ⟨z⟩ : Model 4)) x.vec
            (v : Model 4)).ofLp k +
          (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i *
            ((Y x : Model 4).ofLp j + (Z x : Model 4).ofLp j) * gammaSol x.vec k i j) = _
        rw [hf]
        have hsum : (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i *
              ((Y x : Model 4).ofLp j + (Z x : Model 4).ofLp j) * gammaSol x.vec k i j) =
            (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i * (Y x : Model 4).ofLp j *
              gammaSol x.vec k i j) +
            (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i * (Z x : Model 4).ofLp j *
              gammaSol x.vec k i j) := by
          simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        have hadd : ((fderiv ℝ Ym x.vec + fderiv ℝ Zm x.vec) (v : Model 4)).ofLp k = (fderiv ℝ Ym x.vec (v : Model 4)).ofLp k + (fderiv ℝ Zm x.vec (v : Model 4)).ofLp k := rfl
        rw [hadd]; dsimp only [Ym, Zm]
        ring
      leibniz := fun {Y g x} hY hg _ => by
        have dY := sol4_mdiff_field_imp hY
        have dg := sol4_mdiff_fun_iff.mp hg
        let Ym : Model 4 → Model 4 := fun z => Y ⟨z⟩
        have hf : fderiv ℝ (fun z : Model 4 => g ⟨z⟩ • Ym z) x.vec =
            g x • fderiv ℝ Ym x.vec +
            (fderiv ℝ (fun z : Model 4 => g ⟨z⟩) x.vec).smulRight (Ym x.vec) :=
          (dg.hasFDerivAt.smul dY.hasFDerivAt).fderiv
        refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
        have hcoord : ∀ W : VField 4 Sol4, (solCovFun W x v : Model 4).ofLp k =
            (fderiv ℝ (fun z : Model 4 => (W ⟨z⟩ : Model 4)) x.vec (v : Model 4)).ofLp k +
              ∑ i : Fin 4, ∑ j : Fin 4,
                (v : Model 4).ofLp i * (W x : Model 4).ofLp j * gammaSol x.vec k i j := fun W => by
          rw [solCovFun_apply]; simp [WithLp.ofLp_sum, stdE_apply]
        let sr : ℝ := mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) g x v
        have hsr : sr = fderiv ℝ (fun z : Model 4 => g ⟨z⟩) x.vec (v : Model 4) :=
          sol4_dirDeriv_eq dg (fun _ => v)
        change (solCovFun (g • Y) x v : Model 4).ofLp k =
          g x * (solCovFun Y x v : Model 4).ofLp k + sr * (Y x : Model 4).ofLp k
        rw [hcoord (g • Y), hcoord Y, hsr]
        change (fderiv ℝ (fun z : Model 4 => g ⟨z⟩ • Ym z) x.vec (v : Model 4)).ofLp k +
          (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i *
            (g x * (Y x : Model 4).ofLp j) * gammaSol x.vec k i j) = _
        rw [hf]
        have hsum : (∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i *
              (g x * (Y x : Model 4).ofLp j) * gammaSol x.vec k i j) =
            g x * ∑ i : Fin 4, ∑ j : Fin 4, (v : Model 4).ofLp i * (Y x : Model 4).ofLp j *
              gammaSol x.vec k i j := by
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        have hlin : ((g x • fderiv ℝ Ym x.vec +
            (fderiv ℝ (fun z : Model 4 => g ⟨z⟩) x.vec).smulRight (Ym x.vec)) (v : Model 4)).ofLp k =
            g x * (fderiv ℝ Ym x.vec (v : Model 4)).ofLp k +
            fderiv ℝ (fun z : Model 4 => g ⟨z⟩) x.vec (v : Model 4) * (Y x : Model 4).ofLp k := rfl
        rw [hlin]; dsimp only [Ym]
        ring }

theorem solCov_smooth : solCov.ContMDiffCovariantDerivative ∞ := by
  rw [CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.symm]
  refine ⟨fun {Y} hY => ?_⟩
  have hYsm : ContDiff ℝ ∞ (fun z : Model 4 => (Y ⟨z⟩ : Model 4)) :=
    sol4_field_smooth_iff.mp fun x => (hY x trivial).contMDiffAt Filter.univ_mem
  let clmFn : Model 4 → Model 4 →L[ℝ] Model 4 := fun z =>
    fderiv ℝ (fun y : Model 4 => (Y ⟨y⟩ : Model 4)) z +
      ∑ l : Fin 4, ∑ i : Fin 4,
        ((∑ j : Fin 4, (Y ⟨z⟩ : Model 4).ofLp j * gammaSol z l i j) •
          (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)).smulRight (stdE l)
  have hclm : ContDiff ℝ ∞ clmFn := by
    refine (hYsm.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).add ?_
    refine ContDiff.sum fun l _ => ContDiff.sum fun i _ => ?_
    have hcoef : ContDiff ℝ ∞ (fun z : Model 4 =>
        ∑ j : Fin 4, (Y ⟨z⟩ : Model 4).ofLp j * gammaSol z l i j) :=
      ContDiff.sum fun j _ =>
        (((EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).contDiff.comp hYsm).mul
          (gammaSol_smooth l i j))
    let L0 : Model 4 →L[ℝ] Model 4 :=
      (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).smulRight (stdE l)
    have h1 : ContDiff ℝ ∞ (fun z : Model 4 =>
        (∑ j : Fin 4, (Y ⟨z⟩ : Model 4).ofLp j * gammaSol z l i j) • L0) :=
      hcoef.smul contDiff_const
    have h2 : (fun z : Model 4 =>
        ((∑ j : Fin 4, (Y ⟨z⟩ : Model 4).ofLp j * gammaSol z l i j) •
          (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)).smulRight (stdE l)) =
        fun z => (∑ j : Fin 4, (Y ⟨z⟩ : Model 4).ofLp j * gammaSol z l i j) • L0 := by
      funext z; exact ContinuousLinearMap.ext fun v => by simp [L0, EuclideanSpace.proj, mul_smul]
    rwa [h2]
  intro x _
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_section x]
  refine (hclm.contMDiff.comp sol4_vec_smooth x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_)
  have hsc : Sol4.vec ∘ Sol4.mk = (id : Model 4 → Model 4) := rfl
  let tr := trivializationAt (Model 4) (TangentSpace 𝓘(ℝ, Model 4)) x
  have htr : ∀ u : TangentSpace 𝓘(ℝ, Model 4) y, (tr ⟨y, u⟩).2 = (u : Model 4) := fun u => by
    simp [tr, TangentBundle.trivializationAt_apply, sol4Chart, sol4Homeo, sol4Equiv, hsc]; rfl
  have hyb : y ∈ tr.baseSet := trivial
  have hsy : ∀ u : Model 4, (tr.symm y u : Model 4) = u := fun u =>
    (htr (tr.symm y u)).symm.trans (congr_arg Prod.snd (tr.apply_mk_symm hyb u))
  let trH := trivializationAt (Model 4 →L[ℝ] Model 4)
    (fun z : Sol4 => TangentSpace 𝓘(ℝ, Model 4) z →L[ℝ] TangentSpace 𝓘(ℝ, Model 4) z) x
  have h2 := congr_fun (tr.coe_linearMapAt_of_mem (R := ℝ) hyb)
    (solCov Y y (tr.symm y v))
  have hH : (trH ⟨y, solCov Y y⟩).2 v = tr.linearMapAt ℝ y (solCov Y y (tr.symm y v)) := by
    simp only [trH, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
    exact congr_arg (fun u => tr.linearMapAt ℝ y (solCov Y y u)) (tr.symmL_apply hyb v)
  exact (congr_arg (fun u : Model 4 => u.ofLp k) (hH.trans h2)).trans (by
    rw [htr]; have h1 : tr.symm y v = (v : TangentSpace 𝓘(ℝ, Model 4) y) := hsy v; rw [h1]; rfl)

theorem solCov_isLeviCivita : IsLeviCivita solCov := by
  refine ⟨?_, ?_⟩
  · intro x X Y Z _ hY hZ
    have hYs := sol4_field_smooth_iff.mp hY
    have hZs := sol4_field_smooth_iff.mp hZ
    let Yv : Model 4 → Model 4 := fun z => (Y ⟨z⟩ : Model 4)
    let Zv : Model 4 → Model 4 := fun z => (Z ⟨z⟩ : Model 4)
    let v : Model 4 := (X x : Model 4)
    have hd_term : ∀ i j : Fin 4, HasFDerivAt
        (fun z : Model 4 => gMat z i j * (Yv z i * Zv z j))
        ((Yv x.vec i * Zv x.vec j) • fderiv ℝ (fun z => gMat z i j) x.vec +
          gMat x.vec i j • (Zv x.vec j • ((EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).comp
              (fderiv ℝ Yv x.vec)) +
            Yv x.vec i • ((EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).comp
              (fderiv ℝ Zv x.vec)))) x.vec := fun i j => by
      have hg := ((gMat_smooth i j).differentiable infty_ne_zero x.vec).hasFDerivAt
      have hy := (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec
        ((hYs.differentiable infty_ne_zero x.vec).hasFDerivAt)
      have hz := (EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec
        ((hZs.differentiable infty_ne_zero x.vec).hasFDerivAt)
      refine (hg.mul (hy.mul hz)).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      change gMat x.vec i j * ((Yv x.vec).ofLp i * (fderiv ℝ Zv x.vec u).ofLp j +
          (Zv x.vec).ofLp j * (fderiv ℝ Yv x.vec u).ofLp i) +
          ((Yv x.vec).ofLp i * (Zv x.vec).ofLp j) * fderiv ℝ (fun z => gMat z i j) x.vec u =
        ((Yv x.vec).ofLp i * (Zv x.vec).ofLp j) * fderiv ℝ (fun z => gMat z i j) x.vec u +
          gMat x.vec i j * ((Zv x.vec).ofLp j * (fderiv ℝ Yv x.vec u).ofLp i +
            (Yv x.vec).ofLp i * (fderiv ℝ Zv x.vec u).ofLp j)
      ring
    have hd_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hd_term i j
    have hfn : (fun z : Model 4 => inner ℝ (Y ⟨z⟩) (Z ⟨z⟩)) =
        fun z => ∑ i : Fin 4, ∑ j : Fin 4, gMat z i j * (Yv z i * Zv z j) := by
      ext z; exact gBilin_apply z (Yv z) (Zv z)
    rw [sol4_dirDeriv_eq (hfn ▸ hd_sum.differentiableAt) X, hfn, hd_sum.fderiv]
    have hdg_v : ∀ i j : Fin 4,
        fderiv ℝ (fun z => gMat z i j) x.vec v = ∑ k : Fin 4, v k * dgMat x.vec k i j := fun i j => by
      have hv : v = ∑ k : Fin 4, v k • stdE k := by
        ext m; simp [stdE_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, dgMat]
    have hstd : ∀ (u : Model 4) (m : Fin 4),
        (∑ l : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, v i * u j * gammaSol x.vec l i j) • stdE l) m =
          ∑ i : Fin 4, ∑ j : Fin 4, v i * u j * gammaSol x.vec m i j := fun u m => by
      simp [stdE_apply]
    simp only [sol4_inner_eq, gBilin_apply]
    change _ = (∑ a : Fin 4, ∑ b : Fin 4, gMat x.vec a b *
        ((solCovFun Y x (X x) : Model 4).ofLp a * (Zv x.vec).ofLp b)) +
      ∑ a : Fin 4, ∑ b : Fin 4, gMat x.vec a b *
        ((Yv x.vec).ofLp a * (solCovFun Z x (X x) : Model 4).ofLp b)
    change (∑ i : Fin 4, ∑ j : Fin 4,
        ((Yv x.vec).ofLp i * (Zv x.vec).ofLp j * fderiv ℝ (fun z => gMat z i j) x.vec v +
          gMat x.vec i j * ((Zv x.vec).ofLp j * (fderiv ℝ Yv x.vec v).ofLp i +
            (Yv x.vec).ofLp i * (fderiv ℝ Zv x.vec v).ofLp j))) = _
    have hcY : ∀ a, (solCovFun Y x (X x) : Model 4).ofLp a =
        (fderiv ℝ Yv x.vec v).ofLp a +
          ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * (Yv x.vec).ofLp j * gammaSol x.vec a i j :=
      fun a => by rw [solCovFun_apply]; simp [WithLp.ofLp_sum, stdE_apply, Yv, v]
    have hcZ : ∀ b, (solCovFun Z x (X x) : Model 4).ofLp b =
        (fderiv ℝ Zv x.vec v).ofLp b +
          ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec b i j :=
      fun b => by rw [solCovFun_apply]; simp [WithLp.ofLp_sum, stdE_apply, Zv, v]
    simp only [hcY, hcZ, hdg_v]
    -- Cancel the `fderiv Yv` and `fderiv Zv` parts and reduce the `gammaSol` part to `gMat_mul_gammaSol`!
    have hgam1 : (∑ a : Fin 4, ∑ b : Fin 4, gMat x.vec a b *
        ((∑ k : Fin 4, ∑ i : Fin 4, v k * Yv x.vec i * gammaSol x.vec a k i) * Zv x.vec b)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          Yv x.vec i * Zv x.vec j * v k *
            ((1 / 2) * (dgMat x.vec k i j + dgMat x.vec i k j - dgMat x.vec j k i)) := by
      -- Direct swap via uniform 4-fold sum
      symm
      simp_rw [← gMat_mul_gammaSol x.vec _ _ _, Finset.mul_sum, Finset.sum_mul]
      simp only [Fin.sum_univ_four,
        gMat_symm x.vec 1 0, gMat_symm x.vec 2 0, gMat_symm x.vec 3 0,
        gMat_symm x.vec 2 1, gMat_symm x.vec 3 1, gMat_symm x.vec 3 2]; ring
    have hgam2 : (∑ a : Fin 4, ∑ b : Fin 4, gMat x.vec a b *
        (Yv x.vec a * ∑ k : Fin 4, ∑ j : Fin 4, v k * Zv x.vec j * gammaSol x.vec b k j)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          Yv x.vec i * Zv x.vec j * v k *
            ((1 / 2) * (dgMat x.vec k j i + dgMat x.vec j k i - dgMat x.vec i k j)) := by
      symm
      simp only [← gMat_mul_gammaSol, Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_four]; ring
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    rw [hgam1, hgam2]
    have hdg_sym : ∀ k i j : Fin 4, dgMat x.vec k j i = dgMat x.vec k i j := fun k i j => by
      simp only [dgMat, show (fun y => gMat y j i) = fun y => gMat y i j from
        funext fun y => gMat_symm y j i]
    have hgam_sum : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, Yv x.vec i * Zv x.vec j * v k *
          ((1 / 2) * (dgMat x.vec k i j + dgMat x.vec i k j - dgMat x.vec j k i))) +
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, Yv x.vec i * Zv x.vec j * v k *
          ((1 / 2) * (dgMat x.vec k j i + dgMat x.vec j k i - dgMat x.vec i k j))) =
        ∑ i : Fin 4, ∑ j : Fin 4, Yv x.vec i * Zv x.vec j * ∑ k : Fin 4, v k * dgMat x.vec k i j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdg_sym k j i]; ring
    have hlin1 : (∑ a : Fin 4, ∑ b : Fin 4, gMat x.vec a b * ((fderiv ℝ Yv x.vec v).ofLp a * (Zv x.vec).ofLp b)) =
        ∑ i : Fin 4, ∑ j : Fin 4, gMat x.vec i j * ((Zv x.vec).ofLp j * (fderiv ℝ Yv x.vec v).ofLp i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  · intro x X Y hX hY
    have dX := ((sol4_field_smooth_iff.mp hX).differentiable infty_ne_zero x.vec)
    have dY := ((sol4_field_smooth_iff.mp hY).differentiable infty_ne_zero x.vec)
    refine PiLp.ext fun k => ?_
    change ((solCovFun Y x (X x) : Model 4) - (solCovFun X x (Y x) : Model 4)).ofLp k =
      (mlieBracket 𝓘(ℝ, Model 4) X Y x : Model 4).ofLp k
    rw [sol4_mlieBracket_eq dX dY]
    have hcancel : (∑ i : Fin 4, ∑ j : Fin 4,
          (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * gammaSol x.vec k i j) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (Y x : Model 4).ofLp i * (X x : Model 4).ofLp j * gammaSol x.vec k i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [gammaSol_symm x.vec k i j]; ring
    have hsub : ∀ (a b : Model 4), (a - b).ofLp k = a.ofLp k - b.ofLp k := fun a b => rfl
    rw [ofLp_sub4t, solCovFun_apply, solCovFun_apply, ofLp_add4, ofLp_add4, hsub]
    simp only [ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hcancel]
    ring

/-- Universal Koszul formula on any smooth Riemannian `m`-manifold with Levi-Civita connection. -/
theorem koszul_formula {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model m) M]
    [IsManifold 𝓘(ℝ, Model m) ∞ M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model m) x)]
    {cov : Connection m M} (hLC : IsLeviCivita cov)
    (x : M) {X Y Z : VField m M}
    (hX : IsSmoothField X) (hY : IsSmoothField Y) (hZ : IsSmoothField Z) :
    2 * inner ℝ (cov Y x (X x)) (Z x) =
      dirDeriv (fun y => inner ℝ (Y y) (Z y)) X x +
      dirDeriv (fun y => inner ℝ (Z y) (X y)) Y x -
      dirDeriv (fun y => inner ℝ (X y) (Y y)) Z x +
      inner ℝ (mlieBracket 𝓘(ℝ, Model m) X Y x) (Z x) -
      inner ℝ (mlieBracket 𝓘(ℝ, Model m) Y Z x) (X x) +
      inner ℝ (mlieBracket 𝓘(ℝ, Model m) Z X x) (Y x) := by
  have m1 := hLC.1 x X Y Z hX hY hZ
  have m2 := hLC.1 x Y Z X hY hZ hX
  have m3 := hLC.1 x Z X Y hZ hX hY
  have t1 : inner ℝ (mlieBracket 𝓘(ℝ, Model m) X Y x) (Z x) =
      inner ℝ (cov Y x (X x)) (Z x) - inner ℝ (cov X x (Y x)) (Z x) := by
    rw [← hLC.2 x X Y hX hY, inner_sub_left]
  have t2 : inner ℝ (mlieBracket 𝓘(ℝ, Model m) Y Z x) (X x) =
      inner ℝ (cov Z x (Y x)) (X x) - inner ℝ (cov Y x (Z x)) (X x) := by
    rw [← hLC.2 x Y Z hY hZ, inner_sub_left]
  have t3 : inner ℝ (mlieBracket 𝓘(ℝ, Model m) Z X x) (Y x) =
      inner ℝ (cov X x (Z x)) (Y x) - inner ℝ (cov Z x (X x)) (Y x) := by
    rw [← hLC.2 x Z X hZ hX, inner_sub_left]
  have s1 : inner ℝ (Y x) (cov Z x (X x)) = inner ℝ (cov Z x (X x)) (Y x) := real_inner_comm _ _
  have s2 : inner ℝ (Z x) (cov X x (Y x)) = inner ℝ (cov X x (Y x)) (Z x) := real_inner_comm _ _
  have s3 : inner ℝ (X x) (cov Y x (Z x)) = inner ℝ (cov Y x (Z x)) (X x) := real_inner_comm _ _
  linarith

/-- Constant coordinate vector field `∂_i` on `Sol4`. -/
def coordF (i : Fin 4) : VField 4 Sol4 := fun _ => stdE i

theorem coordF_smooth (i : Fin 4) : IsSmoothField (coordF i) :=
  sol4_field_smooth_iff.mpr contDiff_const

/-- Smooth bump extension on `Model 4`: given `F : Model 4 → Model 4` smooth on an open `V ∋ z₀`,
there exists a smooth `X : VField 4 Sol4` with `(X ⟨z⟩ : Model 4) = F z` eventually near `z₀`. -/
theorem exists_smooth_field_eq_near {z₀ : Model 4} {V : Set (Model 4)} (hV : V ∈ 𝓝 z₀)
    {F : Model 4 → Model 4} (hF : ContDiffOn ℝ ∞ F V) :
    ∃ X : VField 4 Sol4, IsSmoothField X ∧
      ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = F z := by
  obtain ⟨W, hWV, hWopen, hzW⟩ := mem_nhds_iff.mp hV
  obtain ⟨χ, _, hχ_tsupp, hχ_ev1, hχ_sm⟩ :
      ∃ χ : Model 4 → ℝ, HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
        χ =ᶠ[𝓝 z₀] 1 ∧ ContDiff ℝ ∞ χ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen z₀ hzW
    let b : ContDiffBump z₀ := ⟨r / 3, r / 2, by linarith, by linarith⟩
    refine ⟨b, b.hasCompactSupport, ?_, ?_, b.contDiff⟩
    · rw [b.tsupport_eq]; exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hball
    · filter_upwards [Metric.closedBall_mem_nhds z₀ (by linarith : 0 < r / 3)] with z hz
      exact b.one_of_mem_closedBall hz
  let G : Model 4 → Model 4 := fun z => if z ∈ W then χ z • F z else 0
  have hG_sm : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ W
    · exact ((hχ_sm.contDiffOn.mono Subset.rfl).smul (hF.mono hWV) z hz).contDiffAt
        (hWopen.mem_nhds hz) |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWopen.mem_nhds hz) fun y hy => if_pos hy)
    · have hnot : z ∉ tsupport χ := fun hm => hz (hχ_tsupp hm)
      have hzero : G =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hnot] with y hy
        simp only [G, Pi.zero_apply]
        split_ifs with hyW
        · have : χ y = 0 := Function.notMem_support.mp fun hs => hy (subset_tsupport χ hs)
          simp [this]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨fun x => G x.vec, sol4_field_smooth_iff.mpr hG_sm, ?_⟩
  filter_upwards [hWopen.mem_nhds hzW, hχ_ev1] with z hz h1
  have h1z : χ z = 1 := h1; dsimp only [G]; rw [if_pos hz, h1z, one_smul]

/-- Local agreement of `solCov`, `curvature`, and `hessianAt` when vector fields agree near `x`. -/
theorem solCov_congr_near {X₁ X₂ Y₁ Y₂ : VField 4 Sol4} {x : Sol4}
    (hX : (X₁ x : Model 4) = (X₂ x : Model 4))
    (hY : ∀ᶠ z in 𝓝 x.vec, (Y₁ ⟨z⟩ : Model 4) = (Y₂ ⟨z⟩ : Model 4)) :
    solCov Y₁ x (X₁ x) = solCov Y₂ x (X₂ x) := by
  change solCovFun Y₁ x (X₁ x) = solCovFun Y₂ x (X₂ x)
  change (solCovFun Y₁ x (X₁ x) : Model 4) = (solCovFun Y₂ x (X₂ x) : Model 4)
  rw [solCovFun_apply, solCovFun_apply, hX, hY.self_of_nhds, Filter.EventuallyEq.fderiv_eq hY]

/-- Explicit coordinate Riemann/Ricci/Scalar/Hessian tensors on `Model 4`. -/
def dgammaSol (z : Model 4) (k l i j : Fin 4) : ℝ :=
  fderiv ℝ (fun y => gammaSol y l i j) z (stdE k)

def curvCoeff (z : Model 4) (m k i j : Fin 4) : ℝ :=
  dgammaSol z k m i j - dgammaSol z i m k j +
    ∑ r : Fin 4, (gammaSol z r i j * gammaSol z m k r - gammaSol z r k j * gammaSol z m i r)

def ricCoord (z : Model 4) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, curvCoeff z k k i j

def scalCoord (z : Model 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, gInv z i j * ricCoord z i j

def hessCoord (z : Model 4) (i j : Fin 4) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (fun w => solF ⟨w⟩) y (stdE j)) z (stdE i) -
    ∑ l : Fin 4, gammaSol z l i j * fderiv ℝ (fun w => solF ⟨w⟩) z (stdE l)

theorem tensors_continuous :
    (∀ i j, Continuous (fun z => ricCoord z i j)) ∧
    Continuous scalCoord ∧
    (∀ i j, Continuous (fun z => hessCoord z i j)) := by
  have hdg : ∀ k l i j, Continuous (fun z => dgammaSol z k l i j) := fun k l i j =>
    (((gammaSol_smooth l i j).fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).clm_apply contDiff_const).continuous
  have hcc : ∀ m k i j, Continuous (fun z => curvCoeff z m k i j) := fun m k i j =>
    ((hdg k m i j).sub (hdg i m k j)).add <| continuous_finset_sum _ fun r _ =>
      ((gammaSol_smooth r i j).continuous.mul (gammaSol_smooth m k r).continuous).sub
        ((gammaSol_smooth r k j).continuous.mul (gammaSol_smooth m i r).continuous)
  have hric : ∀ i j, Continuous (fun z => ricCoord z i j) := fun i j =>
    continuous_finset_sum _ fun k _ => hcc k k i j
  have hsc : Continuous scalCoord :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (gInv_smooth i j).continuous.mul (hric i j)
  have hdf : ∀ j, ContDiff ℝ ∞ (fun y => fderiv ℝ (fun w => solF ⟨w⟩) y (stdE j)) := fun j =>
    (phi_comp_smooth.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).clm_apply contDiff_const
  have hhess : ∀ i j, Continuous (fun z => hessCoord z i j) := fun i j =>
    (((hdf j).fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).clm_apply contDiff_const).continuous.sub <|
      continuous_finset_sum _ fun l _ =>
        (gammaSol_smooth l i j).continuous.mul (hdf l).continuous
  exact ⟨hric, hsc, hhess⟩

/-- Pointwise tensoriality on `Sol4`: for ANY smooth `X, Y, Z` and ANY smooth `e` orthonormal at
`x`, `curvature`, `ricciAt`, `scalarCurvatureAt`, and `hessianAt` are given by `curvCoeff`,
`ricCoord`, `scalCoord`, and `hessCoord`! -/
theorem sol4_curvature_eq (x : Sol4) {X Y Z : VField 4 Sol4}
    (hX : IsSmoothField X) (hY : IsSmoothField Y) (hZ : IsSmoothField Z) :
    (curvature solCov X Y Z x : Model 4) =
      ∑ m : Fin 4, (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Z x : Model 4).ofLp j *
          curvCoeff x.vec m k i j) • stdE m := by
  let Xv : Model 4 → Model 4 := fun z => (X ⟨z⟩ : Model 4)
  let Yv : Model 4 → Model 4 := fun z => (Y ⟨z⟩ : Model 4)
  let Zv : Model 4 → Model 4 := fun z => (Z ⟨z⟩ : Model 4)
  have sX := sol4_field_smooth_iff.mp hX
  have sY := sol4_field_smooth_iff.mp hY
  have sZ := sol4_field_smooth_iff.mp hZ
  have dX : ∀ z, DifferentiableAt ℝ Xv z := fun z => sX.differentiable infty_ne_zero z
  have dY : ∀ z, DifferentiableAt ℝ Yv z := fun z => sY.differentiable infty_ne_zero z
  have dZ : ∀ z, DifferentiableAt ℝ Zv z := fun z => sZ.differentiable infty_ne_zero z
  have hcov_coord : ∀ (A B : Model 4 → Model 4) (z : Model 4) (m : Fin 4),
      ((fderiv ℝ B z (A z) + ∑ l : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4,
        A z i * B z j * gammaSol z l i j) • stdE l) : Model 4) m =
        fderiv ℝ B z (A z) m + ∑ i : Fin 4, ∑ j : Fin 4, A z i * B z j * gammaSol z m i j := by
    intro A B z m; simp [stdE_apply]
  have hsec_diff : ∀ (A : Model 4 → Model 4), ContDiff ℝ ∞ A → ∀ m : Fin 4,
      HasFDerivAt (fun z => fderiv ℝ Zv z (A z) m +
          ∑ i : Fin 4, ∑ j : Fin 4, A z i * Zv z j * gammaSol z m i j)
        ((EuclideanSpace.proj m : Model 4 →L[ℝ] ℝ).comp
          (((fderiv ℝ (fderiv ℝ Zv) x.vec).flip (A x.vec)) +
            (fderiv ℝ Zv x.vec).comp (fderiv ℝ A x.vec)) +
          ∑ i : Fin 4, ∑ j : Fin 4,
            ((A x.vec i * Zv x.vec j) • fderiv ℝ (fun z => gammaSol z m i j) x.vec +
              gammaSol x.vec m i j •
                (Zv x.vec j • (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).comp (fderiv ℝ A x.vec) +
                  A x.vec i • (EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).comp (fderiv ℝ Zv x.vec))))
        x.vec := fun A sA m => by
    have h1 : HasFDerivAt (fun z => fderiv ℝ Zv z (A z))
        (((fderiv ℝ (fderiv ℝ Zv) x.vec).flip (A x.vec)) +
          (fderiv ℝ Zv x.vec).comp (fderiv ℝ A x.vec)) x.vec := by
      have hdfZ := ((sZ.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).differentiable infty_ne_zero x.vec).hasFDerivAt
      have hdA := (sA.differentiable infty_ne_zero x.vec).hasFDerivAt
      exact (hdfZ.clm_apply hdA).congr_fderiv (add_comm _ _)
    refine ((EuclideanSpace.proj m : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec h1).add
      (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_)
    have hg := ((gammaSol_smooth m i j).differentiable infty_ne_zero x.vec).hasFDerivAt
    have ha := (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec
      (sA.differentiable infty_ne_zero x.vec).hasFDerivAt
    have hz := (EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec (dZ x.vec).hasFDerivAt
    exact ((ha.mul hz).mul hg).congr_fderiv
      (ContinuousLinearMap.ext fun u => by simp [EuclideanSpace.proj]; ring)
  have hsym2 : fderiv ℝ (fderiv ℝ Zv) x.vec (Xv x.vec) (Yv x.vec) =
      fderiv ℝ (fderiv ℝ Zv) x.vec (Yv x.vec) (Xv x.vec) :=
    sZ.contDiffAt.isSymmSndFDerivAt minSmooth2_le_infty (Xv x.vec) (Yv x.vec)
  have hdgam : ∀ (v : Model 4) (m i j : Fin 4),
      fderiv ℝ (fun z => gammaSol z m i j) x.vec v =
        ∑ k : Fin 4, v k * dgammaSol x.vec k m i j := fun v m i j => by
    conv_lhs => rw [show v = ∑ k : Fin 4, v k • stdE k by
      refine PiLp.ext fun r => ?_; simp [stdE_apply]]
    simp [map_sum, map_smul, dgammaSol]
  refine PiLp.ext fun m => ?_
  change ((solCovFun (fun y => solCovFun Z y (Y y)) x (X x) : Model 4) -
      (solCovFun (fun y => solCovFun Z y (X y)) x (Y x) : Model 4) -
      (solCovFun Z x (mlieBracket 𝓘(ℝ, Model 4) X Y x) : Model 4)).ofLp m = _
  rw [ofLp_sub4t, ofLp_sub4t,
    solCovFun_apply, solCovFun_apply, solCovFun_apply,
    sol4_mlieBracket_eq (dX x.vec) (dY x.vec)]
  have hf1 : fderiv ℝ (fun z => (solCovFun Z ⟨z⟩ (Y ⟨z⟩) : Model 4)) x.vec (Xv x.vec) m =
      ((EuclideanSpace.proj m : Model 4 →L[ℝ] ℝ).comp
        (fderiv ℝ (fun z => (solCovFun Z ⟨z⟩ (Y ⟨z⟩) : Model 4)) x.vec)) (Xv x.vec) := rfl
  have hdY1 := (hsec_diff Yv sY m).fderiv
  have hdX1 := (hsec_diff Xv sX m).fderiv
  have hproj1' : ∀ (A : VField 4 Sol4) (r : Fin 4),
      (fun z : Model 4 => (solCovFun Z ⟨z⟩ (A ⟨z⟩) : Model 4).ofLp r) =
        fun z => (fderiv ℝ Zv z (A ⟨z⟩ : Model 4)).ofLp r +
          ∑ i : Fin 4, ∑ j : Fin 4, (A ⟨z⟩ : Model 4).ofLp i * (Zv z).ofLp j * gammaSol z r i j := by
    intro A r; ext z; simp [solCovFun_apply, WithLp.ofLp_sum, stdE_apply, Zv]
  have hpA : ∀ (A : VField 4 Sol4) (sA : ContDiff ℝ ∞ (fun z => (A ⟨z⟩ : Model 4))) (u : Model 4),
      (fderiv ℝ (fun z : Model 4 => (solCovFun Z ⟨z⟩ (A ⟨z⟩) : Model 4)) x.vec u).ofLp m =
        fderiv ℝ (fun z : Model 4 => (solCovFun Z ⟨z⟩ (A ⟨z⟩) : Model 4).ofLp m) x.vec u := by
    intro A sA u
    let F : Model 4 → Model 4 := fun z => solCovFun Z ⟨z⟩ (A ⟨z⟩)
    have hd : DifferentiableAt ℝ F x.vec :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x.vec
        (differentiableAt_pi.mpr fun r => by
        change DifferentiableAt ℝ (fun z => (solCovFun Z ⟨z⟩ (A ⟨z⟩) : Model 4).ofLp r) x.vec
        rw [hproj1' A r]; exact (hsec_diff _ sA r).differentiableAt)
    have hc := ((EuclideanSpace.proj m : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp x.vec hd.hasFDerivAt).fderiv
    exact (congr_arg (fun L : Model 4 →L[ℝ] ℝ => L u) hc).symm
  simp only [ofLp_add4, ofLp_sub4, ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hpA Y sY (X x), hpA X sX (Y x), hproj1' Y m, hproj1' X m, hdY1, hdX1]
  have hdZ_sub : (fderiv ℝ Zv x.vec (fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x))).ofLp m =
      (fderiv ℝ Zv x.vec (fderiv ℝ Yv x.vec (X x))).ofLp m -
      (fderiv ℝ Zv x.vec (fderiv ℝ Xv x.vec (Y x))).ofLp m := by
    rw [map_sub, ofLp_sub4]
  have hred_d : ∀ (A : Model 4 → Model 4) (B : Model 4),
      ((EuclideanSpace.proj m : Model 4 →L[ℝ] ℝ).comp
        ((fderiv ℝ (fderiv ℝ Zv) x.vec).flip (A x.vec) +
          (fderiv ℝ Zv x.vec).comp (fderiv ℝ A x.vec)) +
        ∑ i : Fin 4, ∑ j : Fin 4,
          (((A x.vec).ofLp i * (Zv x.vec).ofLp j) • fderiv ℝ (fun z => gammaSol z m i j) x.vec +
            gammaSol x.vec m i j •
              ((Zv x.vec).ofLp j • ((EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).comp (fderiv ℝ A x.vec)) +
                (A x.vec).ofLp i • ((EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).comp (fderiv ℝ Zv x.vec))))) B =
      (fderiv ℝ (fderiv ℝ Zv) x.vec B (A x.vec)).ofLp m +
        (fderiv ℝ Zv x.vec (fderiv ℝ A x.vec B)).ofLp m +
        ∑ i : Fin 4, ∑ j : Fin 4,
          ((A x.vec).ofLp i * (Zv x.vec).ofLp j * ∑ k : Fin 4, B.ofLp k * dgammaSol x.vec k m i j +
            ((A x.vec).ofLp i * (fderiv ℝ Zv x.vec B).ofLp j +
              (Zv x.vec).ofLp j * (fderiv ℝ A x.vec B).ofLp i) * gammaSol x.vec m i j) := by
    intro A B
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
      ofLp_add4, hdgam]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrY := hred_d Yv (X x : Model 4)
  have hrX := hred_d Xv (Y x : Model 4)
  have h3rd : (solCovFun Z x (fderiv ℝ (fun z => Y { vec := z }) x.vec (X x) -
        fderiv ℝ (fun z => X { vec := z }) x.vec (Y x)) : Model 4).ofLp m =
      ((fderiv ℝ Zv x.vec (fderiv ℝ Yv x.vec (X x))).ofLp m -
        (fderiv ℝ Zv x.vec (fderiv ℝ Xv x.vec (Y x))).ofLp m) +
      ∑ i : Fin 4, ∑ j : Fin 4,
        (fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x)).ofLp i *
          (Z x : Model 4).ofLp j * gammaSol x.vec m i j := by
    let s0 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
      (fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x)).ofLp i *
        (Z x : Model 4).ofLp j * gammaSol x.vec m i j
    have hlhs : (solCovFun Z x (fderiv ℝ (fun z => Y { vec := z }) x.vec (X x) -
        fderiv ℝ (fun z => X { vec := z }) x.vec (Y x)) : Model 4).ofLp m =
        (fderiv ℝ Zv x.vec (fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x))).ofLp m + s0 := by
      exact (congrArg (fun v : Model 4 => v.ofLp m) (solCovFun_apply Z x _)).trans
        (hcov_coord (fun _ => fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x)) Zv x.vec m)
    exact hlhs.trans (congrArg (· + s0) hdZ_sub)
  have h2nd : ∀ x_2 : Fin 4, (solCovFun Z x (X x) : Model 4).ofLp x_2 =
      (fderiv ℝ Zv x.vec (X x)).ofLp x_2 +
        ∑ p : Fin 4, ∑ q : Fin 4, (X x : Model 4).ofLp p * (Zv x.vec).ofLp q * gammaSol x.vec x_2 p q := fun x_2 => by
    simp only [solCovFun_apply, ofLp_add4, ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  simp only [h2nd]
  rw [hrY, hrX, h3rd, hsym2]
  -- Cancel all first-derivative terms (`fderiv Yv`, `fderiv Xv`, `fderiv Zv`) symbolically!
  have hsplit_sum : ∀ (A B dAB : Model 4),
      (∑ i : Fin 4, ∑ j : Fin 4,
        (A.ofLp i * (Zv x.vec).ofLp j * ∑ k : Fin 4, B.ofLp k * dgammaSol x.vec k m i j +
          (A.ofLp i * (fderiv ℝ Zv x.vec B).ofLp j + (Zv x.vec).ofLp j * dAB.ofLp i) *
            gammaSol x.vec m i j)) =
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        B.ofLp k * A.ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec k m i j) +
      (∑ i : Fin 4, ∑ j : Fin 4, A.ofLp i * (fderiv ℝ Zv x.vec B).ofLp j * gammaSol x.vec m i j) +
      (∑ i : Fin 4, ∑ j : Fin 4, dAB.ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec m i j) := by
    intro A B dAB
    simp only [add_mul, Finset.sum_add_distrib, ← add_assoc]
    congr 2
    · simp only [Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · ext i; exact Finset.sum_congr rfl fun j _ => by ring
  have hprod_sum : ∀ (A B : Model 4),
      (∑ i : Fin 4, ∑ j : Fin 4, B.ofLp i *
        ((fderiv ℝ Zv x.vec A).ofLp j +
          ∑ p : Fin 4, ∑ q : Fin 4, A.ofLp p * (Zv x.vec).ofLp q * gammaSol x.vec j p q) *
        gammaSol x.vec m i j) =
      (∑ i : Fin 4, ∑ j : Fin 4, B.ofLp i * (fderiv ℝ Zv x.vec A).ofLp j * gammaSol x.vec m i j) +
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, B.ofLp k * A.ofLp i * (Zv x.vec).ofLp j *
        ∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) := fun A B => by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hbr_sum : (∑ i : Fin 4, ∑ j : Fin 4,
      ((fderiv ℝ Yv x.vec (X x)).ofLp i - (fderiv ℝ Xv x.vec (Y x)).ofLp i) *
        (Zv x.vec).ofLp j * gammaSol x.vec m i j) =
      (∑ i : Fin 4, ∑ j : Fin 4, (fderiv ℝ Yv x.vec (X x)).ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec m i j) -
      (∑ i : Fin 4, ∑ j : Fin 4, (fderiv ℝ Xv x.vec (Y x)).ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec m i j) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  dsimp only [Xv, Yv] at hsplit_sum hprod_sum hbr_sum ⊢
  rw [hsplit_sum (Y x) (X x) (fderiv ℝ Yv x.vec (X x)),
      hsplit_sum (X x) (Y x) (fderiv ℝ Xv x.vec (Y x)),
      hprod_sum (Y x) (X x), hprod_sum (X x) (Y x)]
  have hbr_sum' : (∑ i : Fin 4, ∑ j : Fin 4,
        (fderiv ℝ Yv x.vec (X x) - fderiv ℝ Xv x.vec (Y x)).ofLp i *
          (Z x : Model 4).ofLp j * gammaSol x.vec m i j) =
      (∑ i : Fin 4, ∑ j : Fin 4, (fderiv ℝ Yv x.vec (X x)).ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec m i j) -
      (∑ i : Fin 4, ∑ j : Fin 4, (fderiv ℝ Xv x.vec (Y x)).ofLp i * (Zv x.vec).ofLp j * gammaSol x.vec m i j) := by
    simp only [ofLp_sub4]; exact hbr_sum
  rw [hbr_sum']
  have hswap1 : (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      (Y x : Model 4).ofLp k * (X x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec k m i j) =
      ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec i m k j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hswap2 : (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      (Y x : Model 4).ofLp k * (X x : Model 4).ofLp i * (Zv x.vec).ofLp j *
        ∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) =
      ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j *
          ∑ l : Fin 4, gammaSol x.vec m i l * gammaSol x.vec l k j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcurv_sum : (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Z x : Model 4).ofLp j * curvCoeff x.vec m k i j) =
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec k m i j) -
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec i m k j) +
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * ∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) -
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * ∑ l : Fin 4, gammaSol x.vec m i l * gammaSol x.vec l k j) := by
    calc (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Z x : Model 4).ofLp j * curvCoeff x.vec m k i j)
        = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            (((X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec k m i j -
              (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j * dgammaSol x.vec i m k j) +
             ((X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j *
                (∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) -
              (X x : Model 4).ofLp k * (Y x : Model 4).ofLp i * (Zv x.vec).ofLp j *
                (∑ l : Fin 4, gammaSol x.vec m i l * gammaSol x.vec l k j))) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by
              have hz_eq : (Z x : Model 4).ofLp j = (Zv x.vec).ofLp j := rfl
              have hc_eq : curvCoeff x.vec m k i j =
                  dgammaSol x.vec k m i j - dgammaSol x.vec i m k j +
                  (∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) -
                  (∑ l : Fin 4, gammaSol x.vec m i l * gammaSol x.vec l k j) := by
                unfold curvCoeff
                have hs : (∑ r : Fin 4, (gammaSol x.vec r i j * gammaSol x.vec m k r -
                    gammaSol x.vec r k j * gammaSol x.vec m i r)) =
                    (∑ l : Fin 4, gammaSol x.vec m k l * gammaSol x.vec l i j) -
                    (∑ l : Fin 4, gammaSol x.vec m i l * gammaSol x.vec l k j) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun r _ => by ring
                rw [hs]; ring
              rw [hz_eq, hc_eq]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hswap1, hswap2, hcurv_sum]; ring

/-- Dual-trace lemma: for ANY basis `e : Fin 4 → TangentSpace 𝓘(ℝ, Model 4) x` orthonormal w.r.t.
`gBilin x.vec`, we have `∑ a : Fin 4, (e a : Model 4).ofLp k * (e a : Model 4).ofLp r = gInv x.vec k r`. -/
theorem onb_outer_eq_gInv (x : Sol4) {e : Fin 4 → TangentSpace 𝓘(ℝ, Model 4) x}
    (he : Orthonormal ℝ e) (k r : Fin 4) :
    (∑ a : Fin 4, (e a : Model 4).ofLp k * (e a : Model 4).ofLp r) = gInv x.vec k r := by
  have hb : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model 4) x) = 4 := by
    change Module.finrank ℝ (Model 4) = 4; simp
  let B : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Model 4) x) :=
    OrthonormalBasis.mk he (by
      rw [he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hb])])
  -- Expand `v_k := ∑ j, gInv x.vec k j • stdE j` (which satisfies `⟪v_k, w⟫ = w k`) in `B`!
  let vk : TangentSpace 𝓘(ℝ, Model 4) x := ∑ j : Fin 4, gInv x.vec k j • stdE j
  have hvk : ∀ w : TangentSpace 𝓘(ℝ, Model 4) x, inner ℝ vk w = (w : Model 4).ofLp k := fun w => by
    refine (gBilin_apply x.vec vk w).trans ?_
    have hcoord : ∀ i : Fin 4, (vk : Model 4).ofLp i = gInv x.vec k i := fun i => by
      change (∑ j : Fin 4, gInv x.vec k j • stdE j).ofLp i = _; simp [WithLp.ofLp_sum, stdE_apply]
    simp_rw [hcoord]
    calc (∑ i : Fin 4, ∑ j : Fin 4, gMat x.vec i j * (gInv x.vec k i * (w : Model 4).ofLp j))
        = ∑ j : Fin 4, (∑ i : Fin 4, gInv x.vec k i * gMat x.vec i j) * (w : Model 4).ofLp j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (w : Model 4).ofLp k := by simp [gInv_mul_gMat]
  have hrep := B.sum_repr' vk
  have hB : ∀ a, B a = e a := fun a => by simp [B]
  have hvk' : ∀ a, inner ℝ (e a) vk = (e a : Model 4).ofLp k := fun a => by
    rw [real_inner_comm]; exact hvk (e a)
  have hr_eq : (∑ a : Fin 4, (e a : Model 4).ofLp k * (e a : Model 4).ofLp r) =
      (vk : Model 4).ofLp r := by
    have h1 : (∑ a : Fin 4, (e a : Model 4).ofLp k • (e a : Model 4)).ofLp r =
        (vk : Model 4).ofLp r := by
      simpa only [hB, hvk'] using congr_arg (fun u : Model 4 => u.ofLp r) hrep
    have h2 : (∑ a : Fin 4, (e a : Model 4).ofLp k • (e a : Model 4)).ofLp r =
        ∑ a : Fin 4, (e a : Model 4).ofLp k * (e a : Model 4).ofLp r := by
      exact (ofLp_sum4t Finset.univ (fun a => (e a : Model 4).ofLp k • e a) r).trans
        (Finset.sum_congr rfl fun a _ => ofLp_smul4t _ _ _)
    exact h2.symm.trans h1
  exact hr_eq.trans (by change (∑ j : Fin 4, gInv x.vec k j • stdE j).ofLp r = _; simp [WithLp.ofLp_sum, stdE_apply])

theorem sol4_ricci_scal_hess_eq (x : Sol4) {e : Fin 4 → VField 4 Sol4}
    (he_sm : ∀ a, IsSmoothField (e a)) (he_on : Orthonormal ℝ (fun a => e a x))
    {X Y : VField 4 Sol4} (hX : IsSmoothField X) (hY : IsSmoothField Y) :
    ricciAt solCov e X Y x =
      (∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * ricCoord x.vec i j) ∧
    scalarCurvatureAt solCov e x = scalCoord x.vec ∧
    hessianAt solCov solF X Y x =
      (∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * hessCoord x.vec i j) := by
  have hric_any : ∀ (U V : VField 4 Sol4), IsSmoothField U → IsSmoothField V →
      ricciAt solCov e U V x =
        ∑ i : Fin 4, ∑ j : Fin 4, (U x : Model 4).ofLp i * (V x : Model 4).ofLp j * ricCoord x.vec i j := by
    intro U V hU hV
    have hcurv_p : ∀ (a p : Fin 4),
        (curvature solCov (e a) U V x : Model 4).ofLp p =
          ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            (e a x : Model 4).ofLp k * (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
              curvCoeff x.vec p k i j := fun a p => by
      rw [sol4_curvature_eq x (he_sm a) hU hV]
      simp [WithLp.ofLp_sum, stdE_apply]
    have honb := onb_outer_eq_gInv x he_on
    have hinner_a : ∀ a : Fin 4,
        inner ℝ (curvature solCov (e a) U V x) (e a x) =
          ∑ r : Fin 4, ∑ p : Fin 4, gMat x.vec r p *
            ((∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
              (e a x : Model 4).ofLp k * (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
                curvCoeff x.vec p k i j) * (e a x : Model 4).ofLp r) := fun a => by
      rw [sol4_inner_eq]
      refine (gBilin_apply x.vec (curvature solCov (e a) U V x) (e a x)).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
        rw [hcurv_p a p, gMat_symm x.vec p r]
    unfold ricciAt; simp_rw [hinner_a]
    calc _ = ∑ i : Fin 4, ∑ j : Fin 4, (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
            ∑ k : Fin 4, ∑ p : Fin 4, curvCoeff x.vec p k i j *
              (∑ r : Fin 4, (∑ a : Fin 4, (e a x : Model 4).ofLp k * (e a x : Model 4).ofLp r) *
                gMat x.vec r p) := by
          have hpull : ∀ (a r p : Fin 4),
              gMat x.vec r p * ((∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
                (e a x : Model 4).ofLp k * (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
                  curvCoeff x.vec p k i j) * (e a x : Model 4).ofLp r) =
              ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
                (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
                  (curvCoeff x.vec p k i j *
                    (((e a x : Model 4).ofLp k * (e a x : Model 4).ofLp r) * gMat x.vec r p)) := by
            intro a r p
            rw [Finset.sum_comm]; conv_lhs => arg 2; arg 1; arg 2; ext i; rw [Finset.sum_comm]
            simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by ring
          simp only [hpull]
          trans (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ p : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4,
            (U x : Model 4).ofLp i * (V x : Model 4).ofLp j *
              (curvCoeff x.vec p k i j *
                (((e a x : Model 4).ofLp k * (e a x : Model 4).ofLp r) * gMat x.vec r p)))
          · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; arg 2; ext r; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs => arg 2; ext p; arg 2; ext r; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            conv_lhs => arg 2; ext p; arg 2; ext r; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hstep : ∀ k p : Fin 4,
              (∑ r : Fin 4, (∑ a : Fin 4, (e a x : Model 4).ofLp k * (e a x : Model 4).ofLp r) *
                gMat x.vec r p) = if k = p then 1 else 0 := fun k p => by
            simp_rw [honb]; exact gInv_mul_gMat x.vec k p
          calc (∑ k : Fin 4, ∑ p : Fin 4, curvCoeff x.vec p k i j *
                (∑ r : Fin 4, (∑ a : Fin 4, (e a x : Model 4).ofLp k * (e a x : Model 4).ofLp r) *
                  gMat x.vec r p))
              = ∑ k : Fin 4, ∑ p : Fin 4, curvCoeff x.vec p k i j * (if k = p then 1 else 0) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by rw [hstep k p]
            _ = ricCoord x.vec i j := by simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ricCoord]
  have hscal : scalarCurvatureAt solCov e x = scalCoord x.vec := by
    simp only [scalarCurvatureAt, hric_any _ _ (he_sm _) (he_sm _), scalCoord]
    calc (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          (e a x : Model 4).ofLp i * (e a x : Model 4).ofLp j * ricCoord x.vec i j)
        = ∑ i : Fin 4, ∑ j : Fin 4,
          (∑ a : Fin 4, (e a x : Model 4).ofLp i * (e a x : Model 4).ofLp j) * ricCoord x.vec i j := by
          simp only [Fin.sum_univ_four]; ring
      _ = _ := by simp_rw [onb_outer_eq_gInv x he_on]
  have hhess : hessianAt solCov solF X Y x =
      ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * hessCoord x.vec i j := by
    let fv : Model 4 → ℝ := fun z => solF ⟨z⟩
    let Yv : Model 4 → Model 4 := fun z => (Y ⟨z⟩ : Model 4)
    have sY := sol4_field_smooth_iff.mp hY
    have hdir : dirDeriv solF Y = fun y => fderiv ℝ fv y.vec (Yv y.vec) := by
      ext y; exact sol4_dirDeriv_eq (phi_comp_smooth.differentiable infty_ne_zero y.vec) Y
    have hdfY : HasFDerivAt (fun z => fderiv ℝ fv z (Yv z))
        (((fderiv ℝ (fderiv ℝ fv) x.vec).flip (Yv x.vec)) +
          (fderiv ℝ fv x.vec).comp (fderiv ℝ Yv x.vec)) x.vec :=
      (((phi_comp_smooth.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).differentiable infty_ne_zero
        x.vec).hasFDerivAt.clm_apply
        (sY.differentiable infty_ne_zero x.vec).hasFDerivAt).congr_fderiv (add_comm _ _)
    have hdfj : ∀ i j : Fin 4,
        fderiv ℝ (fun y => fderiv ℝ fv y (stdE j)) x.vec (stdE i) =
          fderiv ℝ (fderiv ℝ fv) x.vec (stdE i) (stdE j) := fun i j => by
      have h := (((phi_comp_smooth.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).differentiable infty_ne_zero
        x.vec).hasFDerivAt.clm_apply (hasFDerivAt_const (stdE j) x.vec)).fderiv
      exact (congr_arg (fun L : Model 4 →L[ℝ] ℝ => L (stdE i)) h).trans (by simp [ContinuousLinearMap.flip_apply]; rfl)
    unfold hessianAt
    rw [hdir, sol4_dirDeriv_eq hdfY.differentiableAt X,
      sol4_dirDeriv_eq (phi_comp_smooth.differentiable infty_ne_zero x.vec) _, hdfY.fderiv]
    change ((fderiv ℝ (fderiv ℝ fv) x.vec) (X x : Model 4) (Yv x.vec) +
        fderiv ℝ fv x.vec (fderiv ℝ Yv x.vec (X x : Model 4))) -
      fderiv ℝ fv x.vec (solCovFun Y x (X x) : Model 4) = _
    rw [solCovFun_apply, map_add, map_sum]
    have hbilin : fderiv ℝ (fderiv ℝ fv) x.vec (X x : Model 4) (Yv x.vec) =
        ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j *
          fderiv ℝ (fderiv ℝ fv) x.vec (stdE i) (stdE j) := by
      have hXe : (X x : Model 4) = ∑ i : Fin 4, (X x : Model 4).ofLp i • stdE i :=
        PiLp.ext fun r => by simp [WithLp.ofLp_sum, stdE_apply]
      have hYe : Yv x.vec = ∑ j : Fin 4, (Y x : Model 4).ofLp j • stdE j :=
        PiLp.ext fun r => by simp [WithLp.ofLp_sum, stdE_apply, Yv]
      have hrew : (fderiv ℝ (fderiv ℝ fv) x.vec) (X x : Model 4) (Yv x.vec) =
          (fderiv ℝ (fderiv ℝ fv) x.vec) (∑ i : Fin 4, (X x : Model 4).ofLp i • stdE i)
            (∑ j : Fin 4, (Y x : Model 4).ofLp j • stdE j) := by
        rw [← hYe]; exact congr_arg (fun u => fderiv ℝ (fderiv ℝ fv) x.vec u (Yv x.vec)) hXe
      rw [hrew]
      simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hbilin]
    simp only [hessCoord, hdfj, map_smul, smul_eq_mul, Fin.sum_univ_four, fv]; ring
  exact ⟨hric_any X Y hX hY, hscal, hhess⟩

/-! ### Polar-frame soliton verification on `Sol4` and non-constancy of scalar curvature -/

/-- Universal smooth local right-inverse on `Model 4` from injective `fderiv` on an open set. -/
theorem exists_smooth_local_right_inv {Φ : Model 4 → Model 4} {W : Set (Model 4)}
    {w₀ z₀ : Model 4} (hW_open : IsOpen W) (hw₀ : w₀ ∈ W) (hΦ0 : Φ w₀ = z₀)
    (hΦ_sm : ContDiffOn ℝ ∞ Φ W)
    (hdΦ_inj : ∀ w ∈ W, Function.Injective (fderiv ℝ Φ w)) :
    ∃ (Ψ : Model 4 → Model 4) (V : Set (Model 4)),
      Ψ z₀ = w₀ ∧ IsOpen V ∧ z₀ ∈ V ∧ ContDiffOn ℝ ∞ Ψ V ∧
      (∀ z ∈ V, Ψ z ∈ W) ∧ (∀ z ∈ V, Φ (Ψ z) = z) := by
  have hpt : ∀ w ∈ W, ∃ Ψw : Model 4 → Model 4,
      ContDiffAt ℝ ∞ Ψw (Φ w) ∧ Ψw (Φ w) = w ∧
      (∀ᶠ u in 𝓝 w, Ψw (Φ u) = u) ∧ (∀ᶠ y in 𝓝 (Φ w), Φ (Ψw y) = y) := fun w hw => by
    have hca : ContDiffAt ℝ ∞ Φ w := (hΦ_sm w hw).contDiffAt (hW_open.mem_nhds hw)
    let eL : Model 4 ≃L[ℝ] Model 4 :=
      (LinearEquiv.ofBijective (fderiv ℝ Φ w).toLinearMap
        ⟨hdΦ_inj w hw, LinearMap.injective_iff_surjective.mp (hdΦ_inj w hw)⟩).toContinuousLinearEquiv
    have hfd : HasFDerivAt Φ (eL : Model 4 →L[ℝ] Model 4) w :=
      (hca.differentiableAt infty_ne_zero).hasFDerivAt
    exact ⟨hca.localInverse (f' := eL) hfd infty_ne_zero,
      hca.to_localInverse (f' := eL) hfd infty_ne_zero,
      hca.localInverse_apply_image (f' := eL) hfd infty_ne_zero,
      (hca.hasStrictFDerivAt' hfd infty_ne_zero).eventually_left_inverse,
      (hca.hasStrictFDerivAt' hfd infty_ne_zero).eventually_right_inverse⟩
  obtain ⟨Ψ, hΨ_ca0, hΨ0', hleft, hright0⟩ := hpt w₀ hw₀
  have hΨ_ca : ContDiffAt ℝ ∞ Ψ z₀ := hΦ0 ▸ hΨ_ca0
  have hΨ0 : Ψ z₀ = w₀ := hΦ0 ▸ hΨ0'
  have hright : ∀ᶠ y in 𝓝 z₀, Φ (Ψ y) = y := hΦ0 ▸ hright0
  obtain ⟨U, hUsub, hUopen, hwU⟩ := mem_nhds_iff.mp (Filter.inter_mem (hW_open.mem_nhds hw₀) hleft)
  have hΨU : ∀ᶠ y in 𝓝 z₀, Ψ y ∈ U := hΨ_ca.continuousAt.eventually (hUopen.mem_nhds (hΨ0 ▸ hwU))
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp (Filter.inter_mem hright hΨU)
  refine ⟨Ψ, V, hΨ0, hVopen, hzV, fun z hz => ?_,
    fun z hz => (hUsub (hVsub hz).2).1, fun z hz => (hVsub hz).1⟩
  rcases hVsub hz with ⟨hΦz, hzU⟩
  obtain ⟨Ψz, hca_z, hΨz0, _, hrz⟩ := hpt (Ψ z) (hUsub hzU).1
  rw [hΦz] at hca_z hΨz0 hrz
  have hzU_ev : ∀ᶠ y in 𝓝 z, Ψz y ∈ U :=
    hca_z.continuousAt.eventually (hUopen.mem_nhds (hΨz0 ▸ hzU))
  have heq : Ψz =ᶠ[𝓝 z] Ψ := by
    filter_upwards [hrz, hzU_ev] with y hy1 hy2
    have hl : Ψ (Φ (Ψz y)) = Ψz y := (hUsub hy2).2
    rw [hy1] at hl; exact hl.symm
  exact (hca_z.congr_of_eventuallyEq heq.symm).contDiffWithinAt

theorem polar_frame_cov_off_axis {z₀ : Model 4} (hs : 0 < radU z₀) :
    ∃ (Ψ : Model 4 → Model 4) (E : Fin 4 → VField 4 Sol4),
      DifferentiableAt ℝ Ψ z₀ ∧ (Ψ z₀).ofLp 0 = √(radU z₀) ∧
      (∀ i, IsSmoothField (E i)) ∧
      (∀ i j, inner ℝ (E i ⟨z₀⟩) (E j ⟨z₀⟩) =
        if i = j then (![1, aFn (√(radU z₀)) ^ 2, bFn (√(radU z₀)) ^ 2,
          bFn (√(radU z₀)) ^ 2] : Fin 4 → ℝ) i else 0) ∧
      (∀ (φ : ℝ → ℝ) (i : Fin 4), DifferentiableAt ℝ φ (√(radU z₀)) →
        dirDeriv (fun x : Sol4 => φ ((Ψ x.vec).ofLp 0)) (E i) ⟨z₀⟩ =
          if i = 0 then deriv φ (√(radU z₀)) else 0) ∧
      (∀ i j, ∀ᶠ z in 𝓝 z₀, mlieBracket 𝓘(ℝ, Model 4) (E i) (E j) ⟨z⟩ = 0) ∧
      (∀ i j, ∀ᶠ z in 𝓝 z₀,
        (solCov (E j) ⟨z⟩ (E i ⟨z⟩) : Model 4) =
          let r := (Ψ z).ofLp 0
          let gD : Fin 4 → ℝ := ![1, aFn r ^ 2, bFn r ^ 2, bFn r ^ 2]
          let hL : Fin 4 → ℝ := ![0, Ag r, Bg r, Bg r]
          if i = 0 then hL j • (E j ⟨z⟩ : Model 4)
          else if j = 0 then hL i • (E i ⟨z⟩ : Model 4)
          else if i = j then (-(hL i * gD i)) • (E 0 ⟨z⟩ : Model 4)
          else 0) ∧
      (∀ᶠ x in 𝓝 (⟨z₀⟩ : Sol4), solF x = fFn ((Ψ x.vec).ofLp 0)) ∧
      (∀ j : Fin 4, (fun y : Sol4 => dirDeriv solF (E j) y) =ᶠ[𝓝 ⟨z₀⟩]
        fun y : Sol4 => if j = 0 then wg ((Ψ y.vec).ofLp 0) else 0) := by
  set s₀ : ℝ := √(radU z₀)
  have hs0 : 0 < s₀ := Real.sqrt_pos.mpr hs
  have hs02 : s₀ ^ 2 = radU z₀ := Real.sq_sqrt hs.le
  set cθ : ℝ := z₀ 0 / s₀
  set sθ : ℝ := z₀ 1 / s₀
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
    simp only [cθ, sθ, div_pow, ← add_div, hs02]; exact div_self (ne_of_gt hs)
  -- Smooth polar diffeomorphism `Φ w = ![w 0 * (cθ cos(w 1) - sθ sin(w 1)), w 0 * (sθ cos(w 1) + cθ sin(w 1)), w 2, w 3]`
  let ca : ℝ → ℝ := fun θ => cθ * Real.cos θ - sθ * Real.sin θ
  let sa : ℝ → ℝ := fun θ => sθ * Real.cos θ + cθ * Real.sin θ
  have hcsa : ∀ θ, ca θ ^ 2 + sa θ ^ 2 = 1 := fun θ => by
    have h1 := Real.cos_sq_add_sin_sq θ
    calc ca θ ^ 2 + sa θ ^ 2 = (cθ ^ 2 + sθ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          simp only [ca, sa]; ring
      _ = 1 := by rw [hcs, h1, mul_one]
  let Φ : Model 4 → Model 4 := fun w =>
    (w 0 * ca (w 1)) • stdE 0 + (w 0 * sa (w 1)) • stdE 1 + w 2 • stdE 2 + w 3 • stdE 3
  let w₀ : Model 4 := s₀ • stdE 0 + z₀ 2 • stdE 2 + z₀ 3 • stdE 3
  have hΦ0 : Φ w₀ = z₀ := by
    ext k; fin_cases k <;>
      simp [Φ, w₀, ca, sa, stdE_apply, cθ, sθ,
        mul_div_cancel₀ _ (ne_of_gt hs0)]
  have hΦ_sm : ContDiff ℝ ∞ Φ := by
    have hca : ContDiff ℝ ∞ (fun w : Model 4 => ca (w 1)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp (coord_smooth 1))).sub
        (contDiff_const.mul (Real.contDiff_sin.comp (coord_smooth 1)))
    have hsa : ContDiff ℝ ∞ (fun w : Model 4 => sa (w 1)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp (coord_smooth 1))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (coord_smooth 1)))
    exact (((((coord_smooth 0).mul hca).smul contDiff_const).add
      (((coord_smooth 0).mul hsa).smul contDiff_const)).add
      ((coord_smooth 2).smul contDiff_const)).add ((coord_smooth 3).smul contDiff_const)
  let dΦ : Model 4 → Model 4 →L[ℝ] Model 4 := fderiv ℝ Φ
  have hdΦ_basis : ∀ w : Model 4,
      dΦ w (stdE 0) = ca (w 1) • stdE 0 + sa (w 1) • stdE 1 ∧
      dΦ w (stdE 1) = (-(w 0 * sa (w 1))) • stdE 0 + (w 0 * ca (w 1)) • stdE 1 ∧
      dΦ w (stdE 2) = stdE 2 ∧
      dΦ w (stdE 3) = stdE 3 := fun w => by
    have hca_d : HasFDerivAt (fun v : Model 4 => ca (v.ofLp 1))
        ((-sa (w.ofLp 1)) • (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ)) w := by
      have hc := (Real.hasDerivAt_cos (w.ofLp 1)).comp_hasFDerivAt w
        (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ).hasFDerivAt
      have hs' := (Real.hasDerivAt_sin (w.ofLp 1)).comp_hasFDerivAt w
        (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ).hasFDerivAt
      exact ((hc.const_mul cθ).sub (hs'.const_mul sθ)).congr_fderiv
        (ContinuousLinearMap.ext fun u => by simp [ca, sa, EuclideanSpace.proj]; ring)
    have hsa_d : HasFDerivAt (fun v : Model 4 => sa (v.ofLp 1))
        (ca (w.ofLp 1) • (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ)) w := by
      have hc := (Real.hasDerivAt_cos (w.ofLp 1)).comp_hasFDerivAt w
        (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ).hasFDerivAt
      have hs' := (Real.hasDerivAt_sin (w.ofLp 1)).comp_hasFDerivAt w
        (EuclideanSpace.proj 1 : Model 4 →L[ℝ] ℝ).hasFDerivAt
      exact ((hc.const_mul sθ).add (hs'.const_mul cθ)).congr_fderiv
        (ContinuousLinearMap.ext fun u => by simp [ca, sa, EuclideanSpace.proj]; ring)
    have h0 := (EuclideanSpace.proj 0 : Model 4 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have h2 := (EuclideanSpace.proj 2 : Model 4 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have h3 := (EuclideanSpace.proj 3 : Model 4 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have htot := ((((h0.mul hca_d).smul_const (stdE (0 : Fin 4))).add
      ((h0.mul hsa_d).smul_const (stdE (1 : Fin 4)))).add
      (h2.smul_const (stdE (2 : Fin 4)))).add (h3.smul_const (stdE (3 : Fin 4)))
    have hf : dΦ w = _ := htot.fderiv
    have happ : ∀ u : Model 4, dΦ w u =
        (u.ofLp 0 * ca (w.ofLp 1) + w.ofLp 0 * (-sa (w.ofLp 1) * u.ofLp 1)) • stdE 0 +
        (u.ofLp 0 * sa (w.ofLp 1) + w.ofLp 0 * (ca (w.ofLp 1) * u.ofLp 1)) • stdE 1 +
        u.ofLp 2 • stdE 2 + u.ofLp 3 • stdE 3 := fun u => by
      rw [hf]; refine PiLp.ext fun r => ?_
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
        ofLp_add4, ofLp_smul4, stdE_apply]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [happ]; refine PiLp.ext fun k => ?_; fin_cases k <;>
      simp [stdE_apply] <;> try ring)
  -- Pullback metric on `{w | 0 < w 0}` is `diag(1, aFn(w 0)^2, bFn(w 0)^2, bFn(w 0)^2)`!
  let gDiag : ℝ → Fin 4 → ℝ := fun s i => ![1, aFn s ^ 2, bFn s ^ 2, bFn s ^ 2] i
  let hLog : ℝ → Fin 4 → ℝ := fun s i => ![0, Ag s, Bg s, Bg s] i
  have hrad_Φ : ∀ w : Model 4, 0 < w 0 → radU (Φ w) = w 0 ^ 2 ∧ √(radU (Φ w)) = w 0 := fun w hw => by
    have hr : radU (Φ w) = w 0 ^ 2 := by
      have h0c : (Φ w).ofLp 0 = w.ofLp 0 * ca (w.ofLp 1) := by simp [Φ, stdE]
      have h1c : (Φ w).ofLp 1 = w.ofLp 0 * sa (w.ofLp 1) := by simp [Φ, stdE]
      unfold radU; rw [h0c, h1c]; linear_combination w.ofLp 0 ^ 2 * hcsa (w.ofLp 1)
    exact ⟨hr, hr ▸ Real.sqrt_sq hw.le⟩
  have hpull_g : ∀ w : Model 4, 0 < w 0 → ∀ i j : Fin 4,
      gBilin (Φ w) (dΦ w (stdE i)) (dΦ w (stdE j)) = if i = j then gDiag (w 0) i else 0 := by
    intro w hw i j
    rcases hdΦ_basis w with ⟨e0, e1, e2, e3⟩
    rcases hrad_Φ w hw with ⟨hr, hsr⟩
    have hw2 : 0 < w 0 ^ 2 := sq_pos_of_pos hw
    have hhF : hFn (w 0 ^ 2) = (aFn (w 0) ^ 2 / w 0 ^ 2 - 1) / w 0 ^ 2 := by
      simp [hFn, hw2, Real.sqrt_sq hw.le]
    have hbF : b2Fn (w 0 ^ 2) = bFn (w 0) ^ 2 := by simp [b2Fn, hw2, Real.sqrt_sq hw.le]
    have hΦc : (Φ w).ofLp 0 = w 0 * ca (w 1) ∧ (Φ w).ofLp 1 = w 0 * sa (w 1) := by
      simp [Φ, stdE_apply]
    have hcs1 := hcsa (w 1)
    have hne : w.ofLp 0 ≠ 0 := ne_of_gt hw
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, e0, e1, e2, e3,
        gBilin_formula, hr, hhF, hbF, hΦc.1, hΦc.2, gDiag, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, stdE_apply,
        mul_one, mul_zero, add_zero, zero_add, neg_zero]
    all_goals try ring
    · linear_combination hcs1
    · set r0 : ℝ := w.ofLp 0
      set cv : ℝ := ca (w.ofLp 1)
      set sv : ℝ := sa (w.ofLp 1)
      set av : ℝ := aFn r0
      have hr2 : -(r0 * sv) * -(r0 * sv) + r0 * cv * (r0 * cv) = r0 ^ 2 := by
        linear_combination r0 ^ 2 * hcs1
      have hr2' : -(r0 * sv * -(r0 * sv)) + r0 * cv * (r0 * cv) = r0 ^ 2 := by
        linear_combination r0 ^ 2 * hcs1
      have hdiv : (av ^ 2 / r0 ^ 2 - 1) / r0 ^ 2 * r0 ^ 2 * r0 ^ 2 = av ^ 2 - r0 ^ 2 := by
        field_simp [hne]
      have hgoal : (-(r0 * sv) * -(r0 * sv) + r0 * cv * (r0 * cv)) +
            (av ^ 2 / r0 ^ 2 - 1) / r0 ^ 2 *
              (-(r0 * sv * -(r0 * sv)) + r0 * cv * (r0 * cv)) *
              (-(r0 * sv * -(r0 * sv)) + r0 * cv * (r0 * cv)) = av ^ 2 := by
        rw [hr2, hr2', hdiv]; ring
      linear_combination hgoal
  have hdΦ_inj_at : ∀ w : Model 4, 0 < w.ofLp 0 → ∀ x : Model 4,
      gBilin (Φ w) (dΦ w x) (dΦ w x) = 0 → x = 0 := fun w hw x hg0 => by
    have hdx : dΦ w x = ∑ i : Fin 4, x.ofLp i • dΦ w (stdE i) := by
      have hx : x = ∑ i : Fin 4, x.ofLp i • stdE i :=
        PiLp.ext fun r => by simp [WithLp.ofLp_sum, stdE_apply]
      conv_lhs => rw [hx]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul (dΦ w) _ _
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 * aFn (w.ofLp 0) ^ 2 +
        x.ofLp 2 ^ 2 * bFn (w.ofLp 0) ^ 2 + x.ofLp 3 ^ 2 * bFn (w.ofLp 0) ^ 2 = 0 := by
      have hstep : gBilin (Φ w) (dΦ w x) (dΦ w x) =
          x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 * aFn (w.ofLp 0) ^ 2 +
          x.ofLp 2 ^ 2 * bFn (w.ofLp 0) ^ 2 + x.ofLp 3 ^ 2 * bFn (w.ofLp 0) ^ 2 := by
        rw [hdx]
        simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, hpull_g w hw, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, gDiag,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      exact hstep.symm.trans hg0
    have ha2 : 0 < aFn (w.ofLp 0) ^ 2 := sq_pos_of_pos (aFn_pos _)
    have hb2 : 0 < bFn (w.ofLp 0) ^ 2 := sq_pos_of_pos (bFn_pos _)
    have p0 := sq_nonneg (x.ofLp 0)
    have p1 := mul_nonneg (sq_nonneg (x.ofLp 1)) ha2.le
    have p2 := mul_nonneg (sq_nonneg (x.ofLp 2)) hb2.le
    have p3 := mul_nonneg (sq_nonneg (x.ofLp 3)) hb2.le
    have z0 : x.ofLp 0 = 0 := sq_eq_zero_iff.mp (by linarith : x.ofLp 0 ^ 2 = 0)
    have z1 : x.ofLp 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : x.ofLp 1 ^ 2 * aFn (w.ofLp 0) ^ 2 = 0)).resolve_right (ne_of_gt ha2))
    have z2 : x.ofLp 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : x.ofLp 2 ^ 2 * bFn (w.ofLp 0) ^ 2 = 0)).resolve_right (ne_of_gt hb2))
    have z3 : x.ofLp 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : x.ofLp 3 ^ 2 * bFn (w.ofLp 0) ^ 2 = 0)).resolve_right (ne_of_gt hb2))
    refine PiLp.ext fun r => ?_
    fin_cases r
    exacts [z0, z1, z2, z3]
  -- Build smooth local inverse of `Φ` around `w₀` via inverse function theorem!
  have hw00 : w₀.ofLp 0 = s₀ := by simp [w₀, stdE_apply]
  have hdΦ_inj : Function.Injective (dΦ w₀) := fun u v huv => sub_eq_zero.mp
    (hdΦ_inj_at w₀ (hw00.symm ▸ hs0) (u - v) (by rw [map_sub, huv, sub_self, map_zero]))
  obtain ⟨Ψ, V, hΨ0, hVopen, hzV, hV_sm, hV_pos, hV_inv⟩ :=
    exists_smooth_local_right_inv (W := {w : Model 4 | 0 < w.ofLp 0})
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
      (show 0 < w₀.ofLp 0 from hw00.symm ▸ hs0) hΦ0 hΦ_sm.contDiffOn
      (fun w hw a b hab => sub_eq_zero.mp
        (hdΦ_inj_at w hw (a - b) (by rw [map_sub, hab, sub_self, map_zero])))
  -- Push forward the 4 polar coordinate vector fields `E i` via `exists_smooth_field_eq_near`!
  have hE_ex : ∀ i : Fin 4, ∃ X : VField 4 Sol4, IsSmoothField X ∧
      ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = dΦ (Ψ z) (stdE i) := fun i =>
    exists_smooth_field_eq_near (hVopen.mem_nhds hzV)
      (((hΦ_sm.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).clm_apply contDiff_const).comp_contDiffOn hV_sm)
  choose E hE_sm hE_ev using hE_ex
  -- Pullback directional derivative & zero Lie bracket `[E i, E j] = 0` near `z₀`!
  have hdir_E : ∀ (φ : ℝ → ℝ) (i : Fin 4) {z : Model 4},
      (∀ᶠ y in 𝓝 z, (E i ⟨y⟩ : Model 4) = dΦ (Ψ y) (stdE i) ∧ y ∈ V) →
      DifferentiableAt ℝ φ ((Ψ z).ofLp 0) →
      dirDeriv (fun x : Sol4 => φ ((Ψ x.vec).ofLp 0)) (E i) ⟨z⟩ =
        if i = 0 then deriv φ ((Ψ z).ofLp 0) else 0 := by
    intro φ i z hev hdφ
    rcases hev.self_of_nhds with ⟨hEz, hzVm⟩
    have hΨd : DifferentiableAt ℝ Ψ z := ((hV_sm z hzVm).contDiffAt (hVopen.mem_nhds hzVm)).differentiableAt infty_ne_zero
    have hΦΨ : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ (Model 4)) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVopen.mem_nhds hzVm) fun y hy => hV_inv y hy)
    have hdΨ_dΦ : fderiv ℝ Ψ z (dΦ (Ψ z) (stdE i)) = stdE i := by
      -- `dΦ(Ψ z) ∘ dΨ(z) = id` and `dΦ(Ψ z)` is injective (same positive-definiteness)!
      have hcomp : dΦ (Ψ z) (fderiv ℝ Ψ z (dΦ (Ψ z) (stdE i))) = dΦ (Ψ z) (stdE i) := by
        have hc := ((hΦ_sm.differentiable infty_ne_zero (Ψ z)).hasFDerivAt.comp z hΨd.hasFDerivAt).fderiv
        have hid : fderiv ℝ (Φ ∘ Ψ) z = ContinuousLinearMap.id ℝ (Model 4) := hΦΨ.fderiv
        simpa [dΦ, hid] using congr_arg (fun L : Model 4 →L[ℝ] Model 4 => L (dΦ (Ψ z) (stdE i))) hc.symm
      have hwpos := hV_pos z hzVm
      have hu0 : fderiv ℝ Ψ z (dΦ (Ψ z) (stdE i)) - stdE i = 0 := by
        exact hdΦ_inj_at (Ψ z) hwpos _ (by simp [map_sub, hcomp])
      exact sub_eq_zero.mp hu0
    have hcomp_d : HasFDerivAt (fun y : Model 4 => φ ((Ψ y).ofLp 0))
        ((deriv φ ((Ψ z).ofLp 0)) • ((EuclideanSpace.proj 0 : Model 4 →L[ℝ] ℝ).comp (fderiv ℝ Ψ z))) z := by
      have h0d := (EuclideanSpace.proj 0 : Model 4 →L[ℝ] ℝ).hasFDerivAt.comp z hΨd.hasFDerivAt
      exact (hdφ.hasDerivAt.comp_hasFDerivAt z h0d).congr_fderiv
        (ContinuousLinearMap.ext fun u => by
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm])
    rw [sol4_dirDeriv_eq hcomp_d.differentiableAt (E i), hcomp_d.fderiv, hEz]
    simp [hdΨ_dΦ, stdE_apply, eq_comm]
  have hlie_E : ∀ i j : Fin 4, ∀ᶠ z in 𝓝 z₀,
      mlieBracket 𝓘(ℝ, Model 4) (E i) (E j) ⟨z⟩ = 0 := fun i j => by
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hVopen.mem_nhds hzV) (Filter.inter_mem (hE_ev i) (hE_ev j)))
    filter_upwards [hUopen.mem_nhds hzU] with z hz
    rcases hUsub hz with ⟨hzVm, hEiz, hEjz⟩
    have hEi_nhd : ∀ᶠ y in 𝓝 z, (E i ⟨y⟩ : Model 4) = dΦ (Ψ y) (stdE i) :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun y hy => (hUsub hy).2.1
    have hEj_nhd : ∀ᶠ y in 𝓝 z, (E j ⟨y⟩ : Model 4) = dΦ (Ψ y) (stdE j) :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun y hy => (hUsub hy).2.2
    -- Differentiate `y ↦ dΦ (Ψ y) (stdE j)` at `y = Φ (Ψ z)` along `dΦ (Ψ z) (stdE i)` = `d²Φ (Ψ z) (stdE i) (stdE j)`!
    have hdir : ∀ a b : Fin 4,
        (fderiv ℝ (fun y : Model 4 => dΦ (Ψ y) (stdE b)) z) (dΦ (Ψ z) (stdE a)) =
          fderiv ℝ (fderiv ℝ Φ) (Ψ z) (stdE a) (stdE b) := fun a b => by
      have hΨd : DifferentiableAt ℝ Ψ z := ((hV_sm z hzVm).contDiffAt (hVopen.mem_nhds hzVm)).differentiableAt infty_ne_zero
      have hd1 : HasFDerivAt (fun w : Model 4 => dΦ w (stdE b))
          ((fderiv ℝ (fderiv ℝ Φ) (Ψ z)).flip (stdE b)) (Ψ z) := by
        simpa using (((hΦ_sm.fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).differentiable
          infty_ne_zero (Ψ z)).hasFDerivAt.clm_apply (hasFDerivAt_const (stdE b) (Ψ z)))
      have hcomp := (hd1.comp z hΨd.hasFDerivAt).fderiv
      -- Same `fderiv ℝ Ψ z (dΦ (Ψ z) (stdE a)) = stdE a`!
      have hΦΨ : fderiv ℝ (Φ ∘ Ψ) z = ContinuousLinearMap.id ℝ (Model 4) :=
        ((hasFDerivAt_id z).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hVopen.mem_nhds hzVm) fun y hy => hV_inv y hy)).fderiv
      have hc := ((hΦ_sm.differentiable infty_ne_zero (Ψ z)).hasFDerivAt.comp z hΨd.hasFDerivAt).fderiv
      have hca : dΦ (Ψ z) (fderiv ℝ Ψ z (dΦ (Ψ z) (stdE a))) = dΦ (Ψ z) (stdE a) := by
        simpa [dΦ, hΦΨ] using congr_arg (fun L : Model 4 →L[ℝ] Model 4 => L (dΦ (Ψ z) (stdE a))) hc.symm
      have hlin : fderiv ℝ Ψ z (dΦ (Ψ z) (stdE a)) = stdE a := by
        exact sub_eq_zero.mp (hdΦ_inj_at (Ψ z) (hV_pos z hzVm) _ (by simp [map_sub, hca]))
      change (fderiv ℝ ((fun w => dΦ w (stdE b)) ∘ Ψ) z) (dΦ (Ψ z) (stdE a)) = _
      rw [hcomp]; simp [hlin]
    change (mlieBracket 𝓘(ℝ, Model 4) (E i) (E j) ⟨z⟩ : Model 4) = 0
    rw [sol4_mlieBracket_eq ((sol4_field_smooth_iff.mp (hE_sm i)).differentiable infty_ne_zero z)
        ((sol4_field_smooth_iff.mp (hE_sm j)).differentiable infty_ne_zero z),
      Filter.EventuallyEq.fderiv_eq hEj_nhd, Filter.EventuallyEq.fderiv_eq hEi_nhd,
      hEiz, hEjz, hdir i j, hdir j i,
      hΦ_sm.contDiffAt.isSymmSndFDerivAt minSmooth2_le_infty (stdE i) (stdE j), sub_self]; rfl
  -- Exact Levi-Civita covariant derivatives `solCov (E j) ⟨z⟩ (E i ⟨z⟩)` near `z₀` by Koszul!
  have hgDiag_deriv : ∀ (s : ℝ), 0 < s → ∀ i : Fin 4,
      HasDerivAt (fun r => gDiag r i) (2 * hLog s i * gDiag s i) s := fun s hsp i => by
    rcases abf_hasDerivAt hsp with ⟨ha, hb, _⟩
    fin_cases i
    · simpa [gDiag, hLog] using hasDerivAt_const s (1 : ℝ)
    · exact (ha.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
    · exact (hb.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
    · exact (hb.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
  have hcov_E : ∀ i j : Fin 4, ∀ᶠ z in 𝓝 z₀,
      (solCov (E j) ⟨z⟩ (E i ⟨z⟩) : Model 4) =
        if i = 0 then hLog ((Ψ z).ofLp 0) j • (E j ⟨z⟩ : Model 4)
        else if j = 0 then hLog ((Ψ z).ofLp 0) i • (E i ⟨z⟩ : Model 4)
        else if i = j then (-(hLog ((Ψ z).ofLp 0) i * gDiag ((Ψ z).ofLp 0) i)) • (E 0 ⟨z⟩ : Model 4)
        else 0 := fun i j => by
    have hall : ∀ᶠ z in 𝓝 z₀, z ∈ V ∧
        (∀ a : Fin 4, (E a ⟨z⟩ : Model 4) = dΦ (Ψ z) (stdE a)) ∧
        (∀ a b : Fin 4, mlieBracket 𝓘(ℝ, Model 4) (E a) (E b) ⟨z⟩ = 0) := by
      refine Filter.inter_mem (hVopen.mem_nhds hzV)
        (Filter.inter_mem (Filter.eventually_all.mpr hE_ev)
          (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => hlie_E a b))
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hall
    filter_upwards [hUopen.mem_nhds hzU] with z hz
    rcases hUsub hz with ⟨hzVm, hEz, hLz⟩
    have hs_pos : 0 < (Ψ z).ofLp 0 := hV_pos z hzVm
    -- Show equality by taking `inner ℝ · (E k ⟨z⟩)` for all `k : Fin 4` (orthogonal spanning basis)!
    have hinn_E : ∀ a b : Fin 4,
        inner ℝ (E a ⟨z⟩) (E b ⟨z⟩) = if a = b then gDiag ((Ψ z).ofLp 0) a else 0 := fun a b => by
      rw [sol4_inner_eq, hEz a, hEz b]; change gBilin z _ _ = _; conv_lhs => arg 1; arg 1; rw [← hV_inv z hzVm]
      exact hpull_g (Ψ z) hs_pos a b
    have hdir_inn : ∀ a b c : Fin 4,
        dirDeriv (fun x : Sol4 => inner ℝ (E b x) (E c x)) (E a) ⟨z⟩ =
          if a = 0 ∧ b = c then 2 * hLog ((Ψ z).ofLp 0) b * gDiag ((Ψ z).ofLp 0) b else 0 := fun a b c => by
      have hev_eq : (fun x : Sol4 => inner ℝ (E b x) (E c x)) =ᶠ[𝓝 ⟨z⟩]
          fun x : Sol4 => (if b = c then gDiag ((Ψ x.vec).ofLp 0) b else 0) := by
        have h1 : {x : Sol4 | x.vec ∈ U} ∈ 𝓝 (⟨z⟩ : Sol4) :=
          sol4Homeo.continuous.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hz)
        filter_upwards [h1] with x hx
        rcases hUsub hx with ⟨hxV, hEx, _⟩
        rw [sol4_inner_eq, hEx b, hEx c]; conv_lhs => arg 1; arg 1; rw [← hV_inv x.vec hxV]
        exact hpull_g (Ψ x.vec) (hV_pos x.vec hxV) b c
      have hdeq : dirDeriv (fun x : Sol4 => inner ℝ (E b x) (E c x)) (E a) ⟨z⟩ =
          dirDeriv (fun x : Sol4 => if b = c then gDiag ((Ψ x.vec).ofLp 0) b else 0) (E a) ⟨z⟩ := by
        let zpt : Sol4 := ⟨z⟩
        exact congr_arg (fun L : TangentSpace 𝓘(ℝ, Model 4) zpt →L[ℝ] ℝ => L (E a zpt))
          (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓘(ℝ, ℝ)) hev_eq)
      rw [hdeq]
      by_cases hbc : b = c
      · subst hbc; simp only [↓reduceIte, and_true]
        have hd := hgDiag_deriv ((Ψ z).ofLp 0) hs_pos b
        rw [hdir_E (fun r => gDiag r b) a
          (Filter.eventually_of_mem (hUopen.mem_nhds hz) fun y hy =>
            ⟨(hUsub hy).2.1 a, (hUsub hy).1⟩) hd.differentiableAt, hd.deriv]
      · simp only [hbc, ↓reduceIte, and_false]
        exact (sol4_dirDeriv_eq (differentiableAt_const (0 : ℝ)) (E a)).trans (by simp; rfl)
    have htest : ∀ k : Fin 4,
        gBilin z (solCov (E j) ⟨z⟩ (E i ⟨z⟩) : Model 4) (E k ⟨z⟩ : Model 4) =
          gBilin z (if i = 0 then hLog ((Ψ z).ofLp 0) j • (E j ⟨z⟩ : Model 4)
            else if j = 0 then hLog ((Ψ z).ofLp 0) i • (E i ⟨z⟩ : Model 4)
            else if i = j then (-(hLog ((Ψ z).ofLp 0) i * gDiag ((Ψ z).ofLp 0) i)) • (E 0 ⟨z⟩ : Model 4)
            else 0) (E k ⟨z⟩ : Model 4) := fun k => by
      have hk := koszul_formula solCov_isLeviCivita ⟨z⟩ (hE_sm i) (hE_sm j) (hE_sm k)
      rw [hdir_inn i j k, hdir_inn j k i, hdir_inn k i j, hLz i j, hLz j k, hLz k i,
        inner_zero_left, inner_zero_left, inner_zero_left] at hk
      change 2 * gBilin z (solCov (E j) ⟨z⟩ (E i ⟨z⟩) : Model 4) (E k ⟨z⟩ : Model 4) = _ at hk
      have hgk : ∀ a : Fin 4, gBilin z (E a ⟨z⟩ : Model 4) (E k ⟨z⟩ : Model 4) =
          if a = k then gDiag ((Ψ z).ofLp 0) a else 0 := fun a => hinn_E a k
      have hg0 : gDiag ((Ψ z).ofLp 0) 0 = 1 := rfl
      have hh0 : hLog ((Ψ z).ofLp 0) 0 = 0 := rfl
      have hgz : gBilin z 0 (E k ⟨z⟩ : Model 4) = 0 := by rw [map_zero]; rfl
      have hgs : ∀ (c : ℝ) (a : Fin 4),
          gBilin z (c • (E a ⟨z⟩ : Model 4)) (E k ⟨z⟩ : Model 4) =
            c * (if a = k then gDiag ((Ψ z).ofLp 0) a else 0) := fun c a => by
        have h1 : gBilin z (c • (E a ⟨z⟩ : Model 4)) (E k ⟨z⟩ : Model 4) =
            c * gBilin z (E a ⟨z⟩ : Model 4) (E k ⟨z⟩ : Model 4) := by
          exact gBilin_smul_left z c (E a ⟨z⟩) (E k ⟨z⟩)
        rw [h1, hgk]
      have h2eq : 2 * gBilin z (if i = 0 then hLog ((Ψ z).ofLp 0) j • (E j ⟨z⟩ : Model 4)
            else if j = 0 then hLog ((Ψ z).ofLp 0) i • (E i ⟨z⟩ : Model 4)
            else if i = j then (-(hLog ((Ψ z).ofLp 0) i * gDiag ((Ψ z).ofLp 0) i)) • (E 0 ⟨z⟩ : Model 4)
            else 0) (E k ⟨z⟩ : Model 4) =
          (if i = 0 ∧ j = k then 2 * hLog ((Ψ z).ofLp 0) j * gDiag ((Ψ z).ofLp 0) j else 0) +
          (if j = 0 ∧ k = i then 2 * hLog ((Ψ z).ofLp 0) k * gDiag ((Ψ z).ofLp 0) k else 0) -
          (if k = 0 ∧ i = j then 2 * hLog ((Ψ z).ofLp 0) i * gDiag ((Ψ z).ofLp 0) i else 0) := by
        by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte, true_and, hgs]
          by_cases hj : j = 0
          · subst hj; simp only [↓reduceIte, true_and, hh0, zero_mul, add_zero]
            by_cases hk0 : k = 0
            · subst hk0; simp [hh0]
            · simp [hk0]
          · simp only [hj, false_and, ↓reduceIte, add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hj, mul_assoc]
            · simp [hjk, show ¬(k = 0 ∧ 0 = j) by rintro ⟨_, h0⟩; exact hj h0.symm]
        · simp only [hi, false_and, ↓reduceIte, zero_add]
          by_cases hj : j = 0
          · subst hj; simp only [↓reduceIte, true_and, hgs, show i ≠ (0 : Fin 4) from hi, and_false, sub_zero]
            by_cases hik : i = k
            · subst hik; simp [mul_assoc]
            · simp [hik, Ne.symm hik]
          · simp only [hj, false_and, ↓reduceIte, zero_sub]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte, and_true, hgs, hg0]
              by_cases hk0 : k = 0
              · subst hk0; simp [mul_assoc]
              · simp [hk0, Ne.symm hk0]
            · simp only [hij, and_false, ↓reduceIte]
              let zp : Sol4 := ⟨z⟩
              have hz0 : gBilin z (0 : TangentSpace 𝓘(ℝ, Model 4) zp) (E k zp) = 0 :=
                gBilin_zero_left z (E k zp)
              exact (mul_eq_zero_of_right (2 : ℝ) hz0).trans neg_zero.symm
      linarith
    let cur : Model 4 := solCov (E j) ⟨z⟩ (E i ⟨z⟩)
    let target : Model 4 :=
      if i = 0 then hLog ((Ψ z).ofLp 0) j • (E j ⟨z⟩ : Model 4)
      else if j = 0 then hLog ((Ψ z).ofLp 0) i • (E i ⟨z⟩ : Model 4)
      else if i = j then (-(hLog ((Ψ z).ofLp 0) i * gDiag ((Ψ z).ofLp 0) i)) • (E 0 ⟨z⟩ : Model 4)
      else 0
    let diff : Model 4 := cur - target
    let Ea : Fin 4 → Model 4 := fun k => E k ⟨z⟩
    have hd_orth : ∀ k : Fin 4, gBilin z diff (Ea k) = 0 := fun k => by
      have h1 : gBilin z (cur - target) (Ea k) = gBilin z cur (Ea k) - gBilin z target (Ea k) := by
        rw [(gBilin z).map_sub]; rfl
      exact h1.trans (sub_eq_zero.mpr (htest k))
    have hli : LinearIndependent ℝ Ea := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h0 : gBilin z (∑ a : Fin 4, c a • Ea a) (Ea k) = 0 := by rw [hc, map_zero]; rfl
      have hexp : gBilin z (∑ a : Fin 4, c a • Ea a) (Ea k) = c k * gDiag ((Ψ z).ofLp 0) k := by
        rw [map_sum]
        simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul,
          show ∀ a, gBilin z (Ea a) (Ea k) =
            if a = k then gDiag ((Ψ z).ofLp 0) a else 0 from fun a => hinn_E a k,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hgk : gDiag ((Ψ z).ofLp 0) k ≠ 0 := by
        fin_cases k <;> simp [gDiag, ne_of_gt (aFn_pos _), ne_of_gt (bFn_pos _)]
      exact (mul_eq_zero.mp (hexp.symm.trans h0)).resolve_right hgk
    have hmem : diff ∈ Submodule.span ℝ (Set.range Ea) := by
      rw [hli.span_eq_top_of_card_eq_finrank (by simp)]; trivial
    obtain ⟨cd, hcd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have hself : gBilin z diff diff = 0 := by
      have hr : gBilin z diff (∑ k : Fin 4, cd k • Ea k) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero fun k _ => by
          rw [map_smul, smul_eq_mul, hd_orth k, mul_zero]
      rwa [hcd] at hr
    have hle : c0Sol ^ 2 * ‖diff‖ ^ 2 ≤ 0 := hself ▸ gBilin_lower z diff
    have hn0 : ‖diff‖ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle (sq_pos_of_pos c0Sol_spec.1)) (sq_nonneg _))
    have hd0 : diff = 0 := norm_eq_zero.mp hn0
    exact sub_eq_zero.mp hd0
  have hΨz0_0 : (Ψ z₀).ofLp 0 = s₀ := by rw [hΨ0, hw00]
  refine ⟨Ψ, E, ((hV_sm z₀ hzV).contDiffAt (hVopen.mem_nhds hzV)).differentiableAt infty_ne_zero,
    hΨz0_0, hE_sm, fun i j => ?_, fun φ i hdφ => ?_, hlie_E, hcov_E, ?_, fun j => ?_⟩
  · rw [sol4_inner_eq, (hE_ev i).self_of_nhds, (hE_ev j).self_of_nhds, hΨ0]
    change gBilin z₀ _ _ = _; rw [← hΦ0, hpull_g w₀ (hw00 ▸ hs0), hw00]
  · have hd := hdir_E φ i (Filter.inter_mem (hE_ev i) (hVopen.mem_nhds hzV)) (hΨz0_0 ▸ hdφ)
    rwa [hΨz0_0] at hd
  · filter_upwards [sol4Homeo.continuous.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hzV)]
      with x hx
    change phiFn (radU x.vec) = fFn ((Ψ x.vec).ofLp 0)
    have hpos := hV_pos x.vec hx
    conv_lhs => rw [← hV_inv x.vec hx]
    rw [(hrad_Φ (Ψ x.vec) hpos).1, phiFn, if_pos (sq_pos_of_pos hpos), Real.sqrt_sq hpos.le]
  · obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hVopen.mem_nhds hzV) (hE_ev j))
    filter_upwards [sol4Homeo.continuous.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hzU)]
      with y hy
    rcases hUsub hy with ⟨hyV, _⟩
    have hfeq : (solF : Sol4 → ℝ) =ᶠ[𝓝 y] fun x => fFn ((Ψ x.vec).ofLp 0) := by
      filter_upwards [sol4Homeo.continuous.continuousAt.preimage_mem_nhds
        (hVopen.mem_nhds hyV)] with x hx
      change phiFn (radU x.vec) = fFn ((Ψ x.vec).ofLp 0)
      have hp := hV_pos x.vec hx
      conv_lhs => rw [← hV_inv x.vec hx]
      rw [(hrad_Φ (Ψ x.vec) hp).1, phiFn, if_pos (sq_pos_of_pos hp), Real.sqrt_sq hp.le]
    have hd1 : dirDeriv solF (E j) y = dirDeriv (fun x => fFn ((Ψ x.vec).ofLp 0)) (E j) y := by
      exact congr_arg (fun L : TangentSpace 𝓘(ℝ, Model 4) y →L[ℝ] ℝ => L (E j y))
        (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓘(ℝ, ℝ)) hfeq)
    have hdf := (abf_hasDerivAt (hV_pos y.vec hyV)).2.2
    rw [hd1]
    exact (hdir_E fFn j (z := y.vec) (Filter.eventually_of_mem (hUopen.mem_nhds hy) fun u hu =>
      ⟨(hUsub hu).2, (hUsub hu).1⟩) hdf.differentiableAt).trans (by rw [hdf.deriv])

theorem soliton_and_scal_off_axis {z₀ : Model 4} (hs : 0 < radU z₀) :
    scalCoord z₀ = -4 * Ag (√(radU z₀)) * Bg (√(radU z₀)) - 2 * Bg (√(radU z₀)) ^ 2 ∧
    ∀ i j : Fin 4,
      ricCoord z₀ i j + hessCoord z₀ i j = (scalCoord z₀ / 6 - 1) * gMat z₀ i j := by
  set s₀ : ℝ := √(radU z₀)
  have hs0 : 0 < s₀ := Real.sqrt_pos.mpr hs
  let gDiag : ℝ → Fin 4 → ℝ := fun s => ![1, aFn s ^ 2, bFn s ^ 2, bFn s ^ 2]
  let hLog : ℝ → Fin 4 → ℝ := fun s => ![0, Ag s, Bg s, Bg s]
  have hgDiag_pos : ∀ s, ∀ i : Fin 4, 0 < gDiag s i := fun s i => by
    fin_cases i
    · simp [gDiag]
    · exact sq_pos_of_pos (aFn_pos s)
    · exact sq_pos_of_pos (bFn_pos s)
    · exact sq_pos_of_pos (bFn_pos s)
  have hgDiag_deriv : ∀ s > 0, ∀ i : Fin 4,
      HasDerivAt (fun r => gDiag r i) (2 * hLog s i * gDiag s i) s := fun s hs' i => by
    rcases abf_hasDerivAt hs' with ⟨ha, hb, _⟩
    fin_cases i
    · simpa [gDiag, hLog] using hasDerivAt_const s (1 : ℝ)
    · exact (ha.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
    · exact (hb.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
    · exact (hb.pow 2).congr_deriv (by simp [gDiag, hLog]; ring)
  obtain ⟨Ψ, E, hΨd0, hΨz0_0, hE_sm, hE_inn0, hdir_E0, hlie_E, hcov_E, hf_ev, hdf_ev⟩ :=
    polar_frame_cov_off_axis hs
  -- Compute `curvature`, `ricciAt`, `scalarCurvatureAt`, and `hessianAt` at `⟨z₀⟩`!
  have hdLog : ∀ i : Fin 4, HasDerivAt (fun r => hLog r i)
      (![0, -(Ag s₀) ^ 2 - 2 * qVal (Ag s₀) (Bg s₀) (wg s₀),
         -(Bg s₀) ^ 2 + qVal (Ag s₀) (Bg s₀) (wg s₀),
         -(Bg s₀) ^ 2 + qVal (Ag s₀) (Bg s₀) (wg s₀)] i) s₀ := fun i => by
    rcases solG_comp_hasDerivAt hs0 with ⟨hA, hB, _⟩
    fin_cases i
    · simpa [hLog] using hasDerivAt_const s₀ (0 : ℝ)
    · simpa [hLog] using hA
    · simpa [hLog] using hB
    · simpa [hLog] using hB
  let dh0 : Fin 4 → ℝ := ![0, -(Ag s₀) ^ 2 - 2 * qVal (Ag s₀) (Bg s₀) (wg s₀),
    -(Bg s₀) ^ 2 + qVal (Ag s₀) (Bg s₀) (wg s₀),
    -(Bg s₀) ^ 2 + qVal (Ag s₀) (Bg s₀) (wg s₀)]
  -- Covariant derivative of `φ((Ψ x) 0) • E m` along `E k` at `⟨z₀⟩`:
  have hcov_smul : ∀ (φ : ℝ → ℝ) (dφ : ℝ) (k m : Fin 4),
      HasDerivAt φ dφ s₀ →
      (solCov (fun x : Sol4 => φ ((Ψ x.vec).ofLp 0) • E m x) ⟨z₀⟩ (E k ⟨z₀⟩) : Model 4) =
        φ s₀ • (solCov (E m) ⟨z₀⟩ (E k ⟨z₀⟩) : Model 4) +
          (if k = 0 then dφ else 0) • (E m ⟨z₀⟩ : Model 4) := by
    intro φ dφ k m hdφ
    -- `g x = φ ((Ψ x.vec).ofLp 0)` is differentiable at `⟨z₀⟩`
    have hΨd : DifferentiableAt ℝ Ψ z₀ := hΨd0
    have hgd : DifferentiableAt ℝ (fun z : Model 4 => φ ((Ψ z).ofLp 0)) z₀ :=
      (show DifferentiableAt ℝ φ ((Ψ z₀).ofLp 0) by rw [hΨz0_0]; exact hdφ.differentiableAt).comp z₀
        ((EuclideanSpace.proj 0 : Model 4 →L[ℝ] ℝ).differentiableAt.comp z₀ hΨd)
    have hg_md : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ)
        (fun x : Sol4 => φ ((Ψ x.vec).ofLp 0)) ⟨z₀⟩ :=
      sol4_mdiff_fun_iff.mpr hgd
    have hEm_md : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓘(ℝ, Model 4)).tangent
        (fun x : Sol4 => (⟨x, E m x⟩ : TangentBundle 𝓘(ℝ, Model 4) Sol4)) ⟨z₀⟩ :=
      (hE_sm m ⟨z₀⟩).mdifferentiableAt infty_ne_zero
    have hleib := congr_arg (fun L => (L (E k ⟨z₀⟩) : Model 4))
      (solCov.isCovariantDerivativeOnUniv.leibniz (g := fun x : Sol4 => φ ((Ψ x.vec).ofLp 0)) hEm_md hg_md trivial)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply] at hleib
    have hdir := hdir_E0 φ k hdφ.differentiableAt
    rw [hdφ.deriv] at hdir
    change _ = _ at hleib
    have hrhs : φ ((Ψ z₀).ofLp 0) • (solCov (E m) ⟨z₀⟩ (E k ⟨z₀⟩) : Model 4) +
        dirDeriv (fun x : Sol4 => φ ((Ψ x.vec).ofLp 0)) (E k) ⟨z₀⟩ • (E m ⟨z₀⟩ : Model 4) =
        φ s₀ • (solCov (E m) ⟨z₀⟩ (E k ⟨z₀⟩) : Model 4) +
          (if k = 0 then dφ else 0) • (E m ⟨z₀⟩ : Model 4) := by
      rw [hΨz0_0, hdir]
    exact hleib.trans hrhs
  -- Inner product `⟪curvature solCov (E k) (E i) (E j) ⟨z₀⟩, E k ⟨z₀⟩⟫ / gDiag s₀ k`!
  have hcurv_diag : ∀ k i j : Fin 4,
      inner ℝ (curvature solCov (E k) (E i) (E j) ⟨z₀⟩) (E k ⟨z₀⟩) / gDiag s₀ k =
        if i ≠ j then 0
        else if k = i then 0
        else if i = 0 then -(dh0 k + hLog s₀ k ^ 2)
        else if k = 0 then -(dh0 i + hLog s₀ i ^ 2) * gDiag s₀ i
        else -(hLog s₀ i * hLog s₀ k) * gDiag s₀ i := by
    intro k i j
    have hterm : ∀ a b : Fin 4,
        (solCov (fun y => solCov (E j) y (E b y)) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) =
          if b = 0 then
            hLog s₀ j • (solCov (E j) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) +
              (if a = 0 then dh0 j else 0) • (E j ⟨z₀⟩ : Model 4)
          else if j = 0 then
            hLog s₀ b • (solCov (E b) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) +
              (if a = 0 then dh0 b else 0) • (E b ⟨z₀⟩ : Model 4)
          else if b = j then
            (-(hLog s₀ b * gDiag s₀ b)) • (solCov (E 0) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) +
              (if a = 0 then -(dh0 b * gDiag s₀ b +
                hLog s₀ b * (2 * hLog s₀ b * gDiag s₀ b)) else 0) • (E 0 ⟨z₀⟩ : Model 4)
          else 0 := fun a b => by
      by_cases hb0 : b = 0
      · simp only [hb0, ↓reduceIte]
        have hev : ∀ᶠ z in 𝓝 z₀, (solCov (E j) ⟨z⟩ (E 0 ⟨z⟩) : Model 4) =
            hLog ((Ψ z).ofLp 0) j • (E j ⟨z⟩ : Model 4) :=
          (hcov_E 0 j).mono fun z hz => by simpa [hLog] using hz
        exact (congr_arg (fun v : TangentSpace 𝓘(ℝ, Model 4) (⟨z₀⟩ : Sol4) => (v : Model 4))
          (solCov_congr_near (x := (⟨z₀⟩ : Sol4)) (X₁ := E a) (X₂ := E a)
            (Y₁ := fun y => solCov (E j) y (E 0 y))
            (Y₂ := fun x => hLog ((Ψ x.vec).ofLp 0) j • E j x) rfl hev)).trans
          (hcov_smul (fun r => hLog r j) (dh0 j) a j (hdLog j))
      · simp only [hb0, ↓reduceIte]
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]
          have hev : ∀ᶠ z in 𝓝 z₀, (solCov (E 0) ⟨z⟩ (E b ⟨z⟩) : Model 4) =
              hLog ((Ψ z).ofLp 0) b • (E b ⟨z⟩ : Model 4) :=
            (hcov_E b 0).mono fun z hz => by simpa [hb0, hLog] using hz
          exact (congr_arg (fun v : TangentSpace 𝓘(ℝ, Model 4) (⟨z₀⟩ : Sol4) => (v : Model 4))
            (solCov_congr_near (x := (⟨z₀⟩ : Sol4)) (X₁ := E a) (X₂ := E a)
              (Y₁ := fun y => solCov (E 0) y (E b y))
              (Y₂ := fun x => hLog ((Ψ x.vec).ofLp 0) b • E b x) rfl hev)).trans
            (hcov_smul (fun r => hLog r b) (dh0 b) a b (hdLog b))
        · simp only [hj0, ↓reduceIte]
          by_cases hbj : b = j
          · simp only [hbj, ↓reduceIte]
            have hev : ∀ᶠ z in 𝓝 z₀, (solCov (E j) ⟨z⟩ (E j ⟨z⟩) : Model 4) =
                (-(hLog ((Ψ z).ofLp 0) j * gDiag ((Ψ z).ofLp 0) j)) • (E 0 ⟨z⟩ : Model 4) :=
              (hcov_E j j).mono fun z hz => by simpa [hj0, hLog, gDiag] using hz
            have hres := (congr_arg (fun v : TangentSpace 𝓘(ℝ, Model 4) (⟨z₀⟩ : Sol4) => (v : Model 4))
              (solCov_congr_near (x := (⟨z₀⟩ : Sol4)) (X₁ := E a) (X₂ := E a)
                (Y₁ := fun y => solCov (E j) y (E j y))
                (Y₂ := fun x => (-(hLog ((Ψ x.vec).ofLp 0) j * gDiag ((Ψ x.vec).ofLp 0) j)) • E 0 x)
                rfl hev)).trans
              (hcov_smul (fun r => -(hLog r j * gDiag r j))
                (-(dh0 j * gDiag s₀ j + hLog s₀ j * (2 * hLog s₀ j * gDiag s₀ j))) a 0
                (((hdLog j).mul (hgDiag_deriv s₀ hs0 j)).neg))
            simpa only [hbj] using hres
          · simp only [hbj, ↓reduceIte]
            have hev : ∀ᶠ z in 𝓝 z₀, (solCov (E j) ⟨z⟩ (E b ⟨z⟩) : Model 4) =
                ((0 : VField 4 Sol4) ⟨z⟩ : Model 4) :=
              (hcov_E b j).mono fun z hz => by simpa [hb0, hj0, hbj] using hz
            exact (congr_arg (fun v : TangentSpace 𝓘(ℝ, Model 4) (⟨z₀⟩ : Sol4) => (v : Model 4))
              (solCov_congr_near (x := (⟨z₀⟩ : Sol4)) (X₁ := E a) (X₂ := E a)
                (Y₁ := fun y => solCov (E j) y (E b y)) (Y₂ := (0 : VField 4 Sol4)) rfl hev)).trans
              (by change (solCov (0 : VField 4 Sol4) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) = 0
                  simp [solCov, solCovFun])
    have hinn0 : ∀ a b : Fin 4,
        gBilin z₀ (E a ⟨z₀⟩ : Model 4) (E b ⟨z₀⟩ : Model 4) =
          if a = b then gDiag s₀ a else 0 := fun a b => by
      rw [← sol4_inner_eq]; exact hE_inn0 a b
    have hgk_ne : gDiag s₀ k ≠ 0 := by
      fin_cases k <;> simp [gDiag, ne_of_gt (aFn_pos s₀), ne_of_gt (bFn_pos s₀)]
    have hL0 : mlieBracket 𝓘(ℝ, Model 4) (E k) (E i) ⟨z₀⟩ = 0 := (hlie_E k i).self_of_nhds
    rw [sol4_inner_eq]
    change gBilin z₀ ((solCov (fun y => solCov (E j) y (E i y)) ⟨z₀⟩ (E k ⟨z₀⟩) : Model 4) -
        (solCov (fun y => solCov (E j) y (E k y)) ⟨z₀⟩ (E i ⟨z₀⟩) : Model 4) -
        (solCov (E j) ⟨z₀⟩ (mlieBracket 𝓘(ℝ, Model 4) (E k) (E i) ⟨z₀⟩) : Model 4))
      (E k ⟨z₀⟩ : Model 4) / gDiag s₀ k = _
    rw [hL0, map_zero, sub_zero, hterm k i, hterm i k]
    have hc_at : ∀ a b : Fin 4, (solCov (E b) ⟨z₀⟩ (E a ⟨z₀⟩) : Model 4) =
        if a = 0 then hLog s₀ b • (E b ⟨z₀⟩ : Model 4)
        else if b = 0 then hLog s₀ a • (E a ⟨z₀⟩ : Model 4)
        else if a = b then (-(hLog s₀ a * gDiag s₀ a)) • (E 0 ⟨z₀⟩ : Model 4)
        else 0 := fun a b => by simpa only [hΨz0_0] using (hcov_E a b).self_of_nhds
    have hl0 : hLog s₀ 0 = 0 := rfl
    have hd0 : dh0 0 = 0 := rfl
    have hg0_1 : gDiag s₀ 0 = 1 := rfl
    let zpt0 : Sol4 := ⟨z₀⟩
    have hgz0 : ∀ v : TangentSpace 𝓘(ℝ, Model 4) zpt0, gBilin z₀ (0 : TangentSpace 𝓘(ℝ, Model 4) zpt0) v = 0 :=
      fun v => gBilin_zero_left z₀ v
    have hgb_add : ∀ u₁ u₂ v : TangentSpace 𝓘(ℝ, Model 4) zpt0,
        gBilin z₀ (u₁ + u₂) v = gBilin z₀ u₁ v + gBilin z₀ u₂ v :=
      fun u₁ u₂ v => gBilin_add_left z₀ u₁ u₂ v
    have hgb_neg : ∀ u v : TangentSpace 𝓘(ℝ, Model 4) zpt0,
        gBilin z₀ (-u) v = -gBilin z₀ u v :=
      fun u v => gBilin_neg_left z₀ u v
    have hgb_sm : ∀ (c : ℝ) (u v : TangentSpace 𝓘(ℝ, Model 4) zpt0),
        gBilin z₀ (c • u) v = c * gBilin z₀ u v :=
      fun c u v => gBilin_smul_left z₀ c u v
    by_cases hki : k = i
    · subst hki; simp [hgz0, hinn0, hgk_ne]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0
        have hk0 : k ≠ 0 := hki
        simp [hk0, hc_at, hl0, hd0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0, hgk_ne]
        field_simp [hgk_ne]; ring
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [hi0, Ne.symm hi0, ne_self_iff_false, not_true_eq_false, not_false_eq_true,
            ↓reduceIte, hc_at, hl0, hd0, hg0_1, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0, zero_smul,
            smul_zero, neg_zero, add_zero, zero_add, sub_eq_add_neg, mul_one, mul_zero, inv_one,
            smul_smul]; ring
        · simp only [hi0, hk0, hki, Ne.symm hki, Ne.symm hi0, Ne.symm hk0, ne_self_iff_false,
            not_true_eq_false, not_false_eq_true, ↓reduceIte, hc_at, hl0, hgz0, hgb_add, hgb_neg,
            hgb_sm, hinn0, zero_smul, smul_zero, neg_zero, add_zero, zero_add, sub_eq_add_neg,
            mul_zero, smul_smul]
          field_simp [hgk_ne]
    · by_cases hi0 : i = 0
      · subst hi0
        have hk0 : k ≠ 0 := hki
        have hj0 : j ≠ 0 := Ne.symm hij
        by_cases hkj : k = j
        · subst hkj
          simp only [hk0, Ne.symm hk0, ne_self_iff_false, not_true_eq_false, not_false_eq_true,
            ↓reduceIte, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0, zero_smul, smul_zero,
            neg_zero, add_zero, zero_add, sub_eq_add_neg, mul_zero, smul_smul]
          rw [zero_div, if_pos (Ne.symm hk0)]
        · simp [hk0, hj0, hkj, Ne.symm hkj, Ne.symm hk0, Ne.symm hj0, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
      · by_cases hk0 : k = 0
        · subst hk0
          by_cases hj0 : j = 0
          · subst hj0; simp [hi0, Ne.symm hi0, hc_at, hl0, hg0_1, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
          · simp [hi0, hj0, hij, Ne.symm hij, Ne.symm hi0, Ne.symm hj0, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
        · by_cases hj0 : j = 0
          · subst hj0; simp [hi0, hk0, hki, Ne.symm hki, Ne.symm hi0, Ne.symm hk0, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
          · by_cases hkj : k = j
            · subst hkj
              simp [hi0, hk0, hki, Ne.symm hki, Ne.symm hi0, Ne.symm hk0, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
            · simp [hi0, hk0, hj0, hij, Ne.symm hij, hki, Ne.symm hki, hkj, Ne.symm hkj, Ne.symm hi0, Ne.symm hk0, Ne.symm hj0, hc_at, hl0, hgz0, hgb_add, hgb_neg, hgb_sm, hinn0]
  -- Define orthonormal frame `e k := (√(gDiag s₀ k))⁻¹ • E k` (smooth, orthonormal at `⟨z₀⟩`)!
  let e : Fin 4 → VField 4 Sol4 := fun k x => (√(gDiag s₀ k))⁻¹ • E k x
  have he_sm : ∀ k, IsSmoothField (e k) := fun k =>
    sol4_field_smooth_iff.mpr ((sol4_field_smooth_iff.mp (hE_sm k)).const_smul _)
  have hg_pos : ∀ k : Fin 4, 0 < gDiag s₀ k := fun k => by
    fin_cases k <;> simp [gDiag, sq_pos_of_pos (aFn_pos s₀), sq_pos_of_pos (bFn_pos s₀)]
  have he_on : Orthonormal ℝ (fun k => e k ⟨z₀⟩) := by
    rw [orthonormal_iff_ite]; intro a b
    simp only [e, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hE_inn0 a b]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < gDiag s₀ a := hg_pos a
      simp only [↓reduceIte]
      change (√(gDiag s₀ a))⁻¹ * ((√(gDiag s₀ a))⁻¹ * gDiag s₀ a) = 1
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ (ne_of_gt hpos)]
    · simp [hab]
  have hric_E : ∀ i j : Fin 4,
      ricciAt solCov e (E i) (E j) ⟨z₀⟩ =
        if i = j then
          (![0, 2 * qVal (Ag s₀) (Bg s₀) (wg s₀) - 2 * Ag s₀ * Bg s₀,
             -qVal (Ag s₀) (Bg s₀) (wg s₀) - Bg s₀ ^ 2 - Ag s₀ * Bg s₀,
             -qVal (Ag s₀) (Bg s₀) (wg s₀) - Bg s₀ ^ 2 - Ag s₀ * Bg s₀] i) * gDiag s₀ i
        else 0 := fun i j => by
    have hcurv_sc : ∀ k : Fin 4,
        inner ℝ (curvature solCov (e k) (E i) (E j) ⟨z₀⟩) (e k ⟨z₀⟩) =
          inner ℝ (curvature solCov (E k) (E i) (E j) ⟨z₀⟩) (E k ⟨z₀⟩) / gDiag s₀ k := fun k => by
      have hc : (curvature solCov (e k) (E i) (E j) ⟨z₀⟩ : Model 4) =
          (√(gDiag s₀ k))⁻¹ • (curvature solCov (E k) (E i) (E j) ⟨z₀⟩ : Model 4) := by
        rw [sol4_curvature_eq ⟨z₀⟩ (he_sm k) (hE_sm i) (hE_sm j),
          sol4_curvature_eq ⟨z₀⟩ (hE_sm k) (hE_sm i) (hE_sm j)]
        have hek : ∀ p : Fin 4, (e k ⟨z₀⟩ : Model 4).ofLp p =
            (√(gDiag s₀ k))⁻¹ * (E k ⟨z₀⟩ : Model 4).ofLp p := fun _ => rfl
        have hrs : ∀ f : Fin 4 → Model 4,
            (√(gDiag s₀ k))⁻¹ • (∑ m : Fin 4, f m) = ∑ m : Fin 4, (√(gDiag s₀ k))⁻¹ • f m :=
          fun _ => Finset.smul_sum
        refine (Finset.sum_congr rfl fun m _ => ?_).trans (hrs _).symm
        have hss : ∀ (a b : ℝ), a • (b • stdE m) = (a * b) • stdE m := fun a b => smul_smul a b _
        rw [hss]; simp only [hek]; refine congr_arg (· • stdE m) ?_
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring

      rw [sol4_inner_eq, sol4_inner_eq, hc, show (e k ⟨z₀⟩ : Model 4) =
        (√(gDiag s₀ k))⁻¹ • (E k ⟨z₀⟩ : Model 4) from rfl]
      have hs1 : gBilin z₀ ((√(gDiag s₀ k))⁻¹ • (curvature solCov (E k) (E i) (E j) ⟨z₀⟩ : Model 4))
          ((√(gDiag s₀ k))⁻¹ • (E k ⟨z₀⟩ : Model 4)) =
          (√(gDiag s₀ k))⁻¹ * ((√(gDiag s₀ k))⁻¹ *
            gBilin z₀ (curvature solCov (E k) (E i) (E j) ⟨z₀⟩ : Model 4) (E k ⟨z₀⟩ : Model 4)) := by
        exact (gBilin_smul_left z₀ _ _ _).trans (congrArg (_ * ·)
          ((gBilin_symm z₀ _ _).trans ((gBilin_smul_left z₀ _ _ _).trans
            (congrArg (_ * ·) (gBilin_symm z₀ _ _)))))
      rw [hs1, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hg_pos k).le, div_eq_inv_mul]
    simp only [ricciAt, hcurv_sc, hcurv_diag, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [dh0, hLog, gDiag] <;> ring
  have hscal_z0 : scalCoord z₀ = -4 * Ag s₀ * Bg s₀ - 2 * Bg s₀ ^ 2 := by
    rw [← (sol4_ricci_scal_hess_eq ⟨z₀⟩ he_sm he_on (hE_sm 0) (hE_sm 0)).2.1]
    have hsc_e : ∀ k : Fin 4, ricciAt solCov e (e k) (e k) ⟨z₀⟩ =
        ricciAt solCov e (E k) (E k) ⟨z₀⟩ / gDiag s₀ k := fun k => by
      rw [(sol4_ricci_scal_hess_eq ⟨z₀⟩ he_sm he_on (he_sm k) (he_sm k)).1,
        (sol4_ricci_scal_hess_eq ⟨z₀⟩ he_sm he_on (hE_sm k) (hE_sm k)).1]
      calc _ = ((√(gDiag s₀ k))⁻¹ * (√(gDiag s₀ k))⁻¹) *
              ∑ i : Fin 4, ∑ j : Fin 4, (E k ⟨z₀⟩ : Model 4).ofLp i * (E k ⟨z₀⟩ : Model 4).ofLp j *
                ricCoord z₀ i j := by
            simp only [e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1 with i
            congr 1 with j; rw [ofLp_smul4t, ofLp_smul4t]; ring
        _ = _ := by rw [← mul_inv, Real.mul_self_sqrt (hg_pos k).le, div_eq_inv_mul]
    simp only [scalarCurvatureAt, hsc_e, hric_E, ↓reduceIte,
      mul_div_cancel_right₀ _ (ne_of_gt (hg_pos _)), Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hhess_E : ∀ i j : Fin 4,
      hessianAt solCov solF (E i) (E j) ⟨z₀⟩ =
        if i = j then
          (![-(2 / 3) * Ag s₀ * Bg s₀ - (1 / 3) * Bg s₀ ^ 2 - 1,
             Ag s₀ * wg s₀, Bg s₀ * wg s₀, Bg s₀ * wg s₀] i) * gDiag s₀ i
        else 0 := fun i j => by
    have hdir1 := hdf_ev j
    have ht1 : dirDeriv (dirDeriv solF (E j)) (E i) ⟨z₀⟩ =
        if i = 0 ∧ j = 0 then -(2 / 3) * Ag s₀ * Bg s₀ - (1 / 3) * Bg s₀ ^ 2 - 1 else 0 := by
      have h1 : dirDeriv (dirDeriv solF (E j)) (E i) ⟨z₀⟩ =
          dirDeriv (fun x : Sol4 => if j = 0 then wg ((Ψ x.vec).ofLp 0) else 0) (E i) ⟨z₀⟩ := by
        let zpt : Sol4 := ⟨z₀⟩
        exact congr_arg (fun L : TangentSpace 𝓘(ℝ, Model 4) zpt →L[ℝ] ℝ => L (E i zpt))
          (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓘(ℝ, ℝ)) hdir1)
      rw [h1]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, and_true]
        have hdw := (solG_comp_hasDerivAt hs0).2.2
        rw [hdir_E0 wg i hdw.differentiableAt, hdw.deriv]
      · simp only [hj, ↓reduceIte, and_false]; exact (sol4_dirDeriv_eq (differentiableAt_const (0 : ℝ)) (E i)).trans (by simp; rfl)
    have ht2 : dirDeriv solF (fun y => solCov (E j) y (E i y)) ⟨z₀⟩ =
        if i = 0 then 0
        else if j = 0 then 0
        else if i = j then -(hLog s₀ i * gDiag s₀ i) * wg s₀
        else 0 := by
      have h1 : dirDeriv solF (fun y => solCov (E j) y (E i y)) ⟨z₀⟩ =
          dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) (fun y => solCov (E j) y (E i y)) ⟨z₀⟩ := by
        let zpt : Sol4 := ⟨z₀⟩
        exact congr_arg (fun L : TangentSpace 𝓘(ℝ, Model 4) zpt →L[ℝ] ℝ => L (solCov (E j) zpt (E i zpt)))
          (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓘(ℝ, ℝ)) hf_ev)
      have hc := (hcov_E i j).self_of_nhds; rw [hΨz0_0] at hc
      have hlin : ∀ (a : ℝ) (k : Fin 4),
          dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) (fun _ => a • E k ⟨z₀⟩) ⟨z₀⟩ =
            a * (if k = 0 then wg s₀ else 0) := fun a k => by
        have h2 : dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) (fun _ => a • E k ⟨z₀⟩) ⟨z₀⟩ =
            a * dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) (E k) ⟨z₀⟩ := by
          unfold dirDeriv; exact (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) ⟨z₀⟩).map_smul a (E k ⟨z₀⟩)
        have hdf := (abf_hasDerivAt hs0).2.2
        rw [h2, hdir_E0 fFn k hdf.differentiableAt, hdf.deriv]
      rw [h1]
      have hval : dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0))
          (fun y => solCov (E j) y (E i y)) ⟨z₀⟩ =
          dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0))
            (fun _ => solCov (E j) ⟨z₀⟩ (E i ⟨z₀⟩)) ⟨z₀⟩ := rfl
      rw [hval]
      let zpt0 : Sol4 := ⟨z₀⟩
      have hzero : dirDeriv (fun y : Sol4 => fFn ((Ψ y.vec).ofLp 0)) (fun _ => (0 : TangentSpace 𝓘(ℝ, Model 4) zpt0)) zpt0 = 0 := by
        unfold dirDeriv; exact map_zero _
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte] at hc ⊢
        by_cases hj0 : j = 0
        · subst hj0; simpa [hLog, hc] using hzero
        · rw [hc]; simpa [hj0] using hlin (hLog s₀ j) j
      · simp only [hi0, ↓reduceIte] at hc ⊢
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte] at hc ⊢
          rw [hc]; simpa [hi0] using hlin (hLog s₀ i) i
        · simp only [hj0, ↓reduceIte] at hc ⊢
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte] at hc ⊢
            rw [hc]; simpa using hlin (-(hLog s₀ i * gDiag s₀ i)) 0
          · simp only [hij, ↓reduceIte] at hc ⊢; rw [hc]; exact hzero
    unfold hessianAt; rw [ht1, ht2]
    fin_cases i <;> fin_cases j <;> simp [gDiag, hLog] <;> ring
  -- Soliton equation holds on the basis `{E i ⟨z₀⟩}` using `defect_eq_zero hs0`!
  have hdef := defect_eq_zero hs0
  have hsol_E : ∀ i j : Fin 4,
      ricciAt solCov e (E i) (E j) ⟨z₀⟩ + hessianAt solCov solF (E i) (E j) ⟨z₀⟩ =
        (scalCoord z₀ / 6 - 1) * inner ℝ (E i ⟨z₀⟩) (E j ⟨z₀⟩) := fun i j => by
    rw [hric_E, hhess_E, hscal_z0, hE_inn0 i j]
    unfold defectVal qVal at hdef
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, gDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, qVal] <;>
      try (dsimp only [s₀]; ring)
    · dsimp only [s₀] at hdef ⊢; linear_combination aFn (√(radU z₀)) ^ 2 * hdef
    · dsimp only [s₀] at hdef ⊢; linear_combination bFn (√(radU z₀)) ^ 2 * hdef
    · dsimp only [s₀] at hdef ⊢; linear_combination bFn (√(radU z₀)) ^ 2 * hdef
  -- Deduce `ricCoord z₀ a b + hessCoord z₀ a b = (scalCoord z₀ / 6 - 1) * gMat z₀ a b` for all `a, b`!
  refine ⟨hscal_z0, fun a b => ?_⟩
  let S : Fin 4 → Fin 4 → ℝ := fun p q =>
    ricCoord z₀ p q + hessCoord z₀ p q - (scalCoord z₀ / 6 - 1) * gMat z₀ p q
  have hS_bilin : ∀ u v : Model 4, (∑ p : Fin 4, ∑ q : Fin 4, u p * v q * S p q) = 0 := by
    have hE_zero : ∀ i j : Fin 4,
        (∑ p : Fin 4, ∑ q : Fin 4, (E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q) = 0 :=
      fun i j => by
        rcases sol4_ricci_scal_hess_eq ⟨z₀⟩ he_sm he_on (hE_sm i) (hE_sm j) with ⟨hr, _, hh⟩
        have hs' := sub_eq_zero.mpr (hsol_E i j)
        rw [hr, hh, sol4_inner_eq] at hs'
        rw [gBilin_apply z₀ (E i ⟨z₀⟩ : Model 4) (E j ⟨z₀⟩ : Model 4)] at hs'
        rw [← hs']; simp only [S, Fin.sum_univ_four]; ring
    have hbasis : ∀ u : Model 4, ∃ c : Fin 4 → ℝ, u = ∑ i : Fin 4, c i • (E i ⟨z₀⟩ : Model 4) := by
      let zpt : Sol4 := ⟨z₀⟩
      have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model 4) zpt) = 4 := by
        change Module.finrank ℝ (Model 4) = 4; simp
      let B : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Model 4) zpt) :=
        OrthonormalBasis.mk he_on (by
          rw [he_on.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [hfr]; simp)])
      intro u
      let ut : TangentSpace 𝓘(ℝ, Model 4) zpt := u
      refine ⟨fun i => inner ℝ (e i zpt) ut * (√(gDiag s₀ i))⁻¹, ?_⟩
      have hrep : ∑ i : Fin 4, inner ℝ (B i) ut • B i = ut := B.sum_repr' ut
      conv_lhs => rw [show u = (∑ i : Fin 4, inner ℝ (B i) ut • B i : Model 4) from hrep.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBi : B i = e i zpt := by rw [OrthonormalBasis.coe_mk]
      rw [hBi]; change (inner ℝ (e i zpt) ut • ((√(gDiag s₀ i))⁻¹ • (E i zpt : Model 4))) =
        (inner ℝ (e i zpt) ut * (√(gDiag s₀ i))⁻¹) • (E i zpt : Model 4)
      exact smul_smul _ _ _
    intro u v
    rcases hbasis u with ⟨cu, rfl⟩; rcases hbasis v with ⟨cv, rfl⟩
    calc _ = ∑ i : Fin 4, ∑ j : Fin 4, cu i * cv j *
            (∑ p : Fin 4, ∑ q : Fin 4,
              (E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q) := by
          have h1 : ∀ p q : Fin 4,
              (∑ i : Fin 4, cu i • (E i ⟨z₀⟩ : Model 4)).ofLp p *
                (∑ j : Fin 4, cv j • (E j ⟨z₀⟩ : Model 4)).ofLp q * S p q =
              ∑ i : Fin 4, ∑ j : Fin 4,
                cu i * cv j * ((E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q) := by
            intro p q
            have hs1 : (∑ i : Fin 4, cu i • (E i ⟨z₀⟩ : Model 4)).ofLp p =
                ∑ i : Fin 4, cu i * (E i ⟨z₀⟩ : Model 4).ofLp p :=
              ofLp_sum4 Finset.univ (fun i => cu i • (E i ⟨z₀⟩ : Model 4)) p
            have hs2 : (∑ j : Fin 4, cv j • (E j ⟨z₀⟩ : Model 4)).ofLp q =
                ∑ j : Fin 4, cv j * (E j ⟨z₀⟩ : Model 4).ofLp q :=
              ofLp_sum4 Finset.univ (fun j => cv j • (E j ⟨z₀⟩ : Model 4)) q
            rw [hs1, hs2, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          simp only [h1]
          calc ∑ p : Fin 4, ∑ q : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
                  cu i * cv j * ((E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q)
              = ∑ p : Fin 4, ∑ i : Fin 4, ∑ q : Fin 4, ∑ j : Fin 4,
                  cu i * cv j * ((E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ i : Fin 4, ∑ p : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4,
                  cu i * cv j * ((E i ⟨z₀⟩ : Model 4).ofLp p * (E j ⟨z₀⟩ : Model 4).ofLp q * S p q) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                  simp only [Finset.mul_sum]
      _ = 0 := by simp [hE_zero]
  have hab := hS_bilin (stdE a) (stdE b)
  simp only [stdE_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S] at hab
  linarith

/-- `(Sol4, g, solF, -1)` is a smooth complete 4D gradient Schouten soliton! -/
theorem sol4_isGradientSchoutenSoliton : IsGradientSchoutenSoliton 4 Sol4 solF (-1) := by
  refine ⟨solF_smooth, solCov, solCov_smooth, solCov_isLeviCivita, ?_⟩
  have hcoord_all : ∀ (z : Model 4) (i j : Fin 4),
      ricCoord z i j + hessCoord z i j = (scalCoord z / 6 - 1) * gMat z i j := fun z i j => by
    rcases eq_or_lt_of_le (radU_nonneg z) with hu0 | hupos
    · -- Extend to `{z_0 = z_1 = 0}` by continuity along `z_n = z + (n + 1)⁻¹ • stdE 0`!
      have hz0 : z 0 = 0 := by unfold radU at hu0; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      let zn : ℕ → Model 4 := fun m => z + (((m : ℝ) + 1)⁻¹) • stdE 0
      have hlim : Tendsto zn atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add
            tendsto_const_nhds) |>.smul_const (stdE 0))
      have heq_n : ∀ m : ℕ,
          ricCoord (zn m) i j + hessCoord (zn m) i j =
            (scalCoord (zn m) / 6 - 1) * gMat (zn m) i j := fun m =>
        (soliton_and_scal_off_axis (by
          have hp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          have : (zn m).ofLp 0 = ((m : ℝ) + 1)⁻¹ := by
            simp [zn, hz0, stdE_apply]
          unfold radU; rw [this]; positivity)).2 i j
      rcases tensors_continuous with ⟨hrc, hsc, hhc⟩
      have hl : Tendsto (fun m => ricCoord (zn m) i j + hessCoord (zn m) i j) atTop
          (𝓝 (ricCoord z i j + hessCoord z i j)) :=
        ((hrc i j).add (hhc i j)).continuousAt.tendsto.comp hlim
      have hr : Tendsto (fun m => (scalCoord (zn m) / 6 - 1) * gMat (zn m) i j) atTop
          (𝓝 ((scalCoord z / 6 - 1) * gMat z i j)) :=
        (((hsc.div_const 6).sub continuous_const).mul
          (gMat_smooth i j).continuous).continuousAt.tendsto.comp hlim
      exact tendsto_nhds_unique hl (by simpa only [heq_n] using hr)
    · exact (soliton_and_scal_off_axis hupos).2 i j
  intro x e he_sm he_on X Y hX hY
  rcases sol4_ricci_scal_hess_eq x he_sm he_on hX hY with ⟨hric, hscal, hhess⟩
  have hin : inner ℝ (X x) (Y x) = ∑ i : Fin 4, ∑ j : Fin 4, gMat x.vec i j * ((X x : Model 4).ofLp i * (Y x : Model 4).ofLp j) := gBilin_apply x.vec (X x) (Y x)
  have h6 : (2 * ((4 : ℕ) - 1 : ℝ)) = 6 := by norm_num
  change ricciAt solCov e X Y x + hessianAt solCov solF X Y x =
    (scalarCurvatureAt solCov e x / (2 * ((4 : ℕ) - 1 : ℝ)) + -1) * inner ℝ (X x) (Y x)
  rw [hric, hscal, hhess, hin, h6]
  calc (∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * ricCoord x.vec i j) +
        (∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j * hessCoord x.vec i j)
      = ∑ i : Fin 4, ∑ j : Fin 4, (X x : Model 4).ofLp i * (Y x : Model 4).ofLp j *
          (ricCoord x.vec i j + hessCoord x.vec i j) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = (scalCoord x.vec / 6 + -1) *
          ∑ i : Fin 4, ∑ j : Fin 4, gMat x.vec i j * ((X x : Model 4).ofLp i * (Y x : Model 4).ofLp j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoord_all x.vec i j]; ring

/-- Non-constancy of scalar curvature on `Sol4`: `scalCoord 0 = -3`, while
`scalCoord (2 • stdE 0) > -3 / 2`. -/
theorem sol4_scalCoord_nonconst : scalCoord 0 ≠ scalCoord ((2 : ℝ) • stdE 0) := by
  have h0 : scalCoord 0 = -3 := by
    let zn : ℕ → Model 4 := fun m => ((1 / ((m : ℝ) + 3)) : ℝ) • stdE 0
    have hsn : ∀ m : ℕ, (1 / ((m : ℝ) + 3) : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := fun m =>
      ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [m.cast_nonneg (α := ℝ)]⟩
    have ht_lim : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 3) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (h1.comp (tendsto_add_atTop_nat 2)).congr fun m => by simp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    have hzn_lim : Tendsto zn atTop (𝓝 0) := by
      simpa only [zero_smul] using ht_lim.smul_const (stdE 0)
    have hsc_n : ∀ m : ℕ, scalCoord (zn m) =
        (fun t : ℝ => -4 * (1 + t ^ 2 * X0 (t ^ 2)) * Y0 (t ^ 2) -
          2 * t ^ 2 * Y0 (t ^ 2) ^ 2) (1 / ((m : ℝ) + 3)) := fun m => by
      have ht := hsn m
      have hru : radU (zn m) = (1 / ((m : ℝ) + 3)) ^ 2 := by simp [radU, zn, stdE_apply]
      rw [(soliton_and_scal_off_axis (z₀ := zn m) (hru ▸ sq_pos_of_pos ht.1)).1,
        hru, Real.sqrt_sq ht.1.le]
      simp only [Ag, Bg, solG_eq_sol0 ht, sol0, mk3, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize (1 / ((m : ℝ) + 3) : ℝ) = r at ht ⊢
      have hr0 : r ≠ 0 := ne_of_gt ht.1
      field_simp [hr0]
    have hcX : ContinuousAt X0 0 := (series_smooth_and_deriv xc (3 / 2) (by norm_num)
      fun k => (coeff_bound k).1).1.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hcY : ContinuousAt Y0 0 := (series_smooth_and_deriv yc (3 / 2) (by norm_num)
      fun k => (coeff_bound k).2.1).1.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hcf : ContinuousAt (fun t : ℝ =>
        -4 * (1 + t ^ 2 * X0 (t ^ 2)) * Y0 (t ^ 2) - 2 * t ^ 2 * Y0 (t ^ 2) ^ 2) 0 := by
      have ht2 : ContinuousAt (fun t : ℝ => t ^ 2) 0 := (continuous_pow 2).continuousAt
      have hX2 : ContinuousAt (fun t : ℝ => X0 (t ^ 2)) 0 :=
        ContinuousAt.comp (g := X0) (f := fun t : ℝ => t ^ 2) (by simpa using hcX) ht2
      have hY2 : ContinuousAt (fun t : ℝ => Y0 (t ^ 2)) 0 :=
        ContinuousAt.comp (g := Y0) (f := fun t : ℝ => t ^ 2) (by simpa using hcY) ht2
      fun_prop
    have hY0 : Y0 0 = 3 / 4 := by simp [Y0, coeff_zero.2.1, zero_pow_eq]
    have hval0 : (-4 * (1 + (0 : ℝ) ^ 2 * X0 0) * Y0 0 - 2 * (0 : ℝ) ^ 2 * Y0 0 ^ 2) = -3 := by
      rw [hY0]; norm_num
    have hr : Tendsto (fun m => scalCoord (zn m)) atTop (𝓝 (-3)) := by
      let gsc : ℝ → ℝ := fun t =>
        -4 * (1 + t ^ 2 * X0 (t ^ 2)) * Y0 (t ^ 2) - 2 * t ^ 2 * Y0 (t ^ 2) ^ 2
      have hfn : (fun m => scalCoord (zn m)) = gsc ∘ (fun m : ℕ => (1 / ((m : ℝ) + 3) : ℝ)) :=
        funext hsc_n
      rw [hfn]
      have hct : Tendsto gsc (𝓝 0) (𝓝 (-3)) := by
        have hg0 : gsc 0 = -3 := by simpa only [gsc, zero_pow two_ne_zero] using hval0
        rw [← hg0]; exact hcf.tendsto
      exact hct.comp ht_lim
    exact tendsto_nhds_unique (tensors_continuous.2.1.continuousAt.tendsto.comp hzn_lim) hr
  have h2 : -3 / 2 < scalCoord ((2 : ℝ) • stdE 0) := by
    have hru : radU ((2 : ℝ) • stdE 0) = 2 ^ 2 := by
      simp [radU, stdE_apply]
    rw [(soliton_and_scal_off_axis (hru ▸ by norm_num)).1, hru,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rcases solG_bounds (s := 2) (by norm_num) with ⟨hB, hBA, hA, _⟩
    nlinarith
  linarith

/-! ### Local-isometry invariance of scalar curvature and non-rigidity of `(Sol4, g, solF, -1)` -/

/-- Any covering map from a nonempty space to a connected space is surjective. -/
theorem isCoveringMap_surjective {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [Nonempty E] [ConnectedSpace B] {p : E → B} (hp : IsCoveringMap p) :
    Function.Surjective p := by
  have hne : (Set.range p).Nonempty := Set.range_nonempty p
  have hopen : IsOpen (Set.range p) := hp.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range p) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro b hb
    letI : TopologicalSpace (p ⁻¹' {b}) := ⊥
    obtain ⟨_, U, hbU, hUopen, _, H, _⟩ := hp b
    refine Filter.mem_of_superset (hUopen.mem_nhds hbU) fun _ hb' ⟨e, he⟩ => by
      subst he; exact hb ⟨(H ⟨e, hb'⟩).2.1, (H ⟨e, hb'⟩).2.2⟩
  have huniv : Set.range p = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  exact Set.range_eq_univ.mp huniv

/-- Under any smooth product Riemannian covering `p : Model (4 - k) × N → Sol4` with `(N^k, covN)`
Einstein of constant `alpha`, every point `p (x₀, q₀)` of `Sol4` has scalar curvature
`scalCoord (p (x₀, q₀)).vec = (k : ℝ) * alpha`. -/
theorem exists_chart_coord_field (k : ℕ) (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (Model k) N] [IsManifold 𝓘(ℝ, Model k) ∞ N] (q₀ : N)
    (hch_inj : ∀ y ∈ (chartAt (Model k) q₀).target,
      Function.Injective (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀).symm y))
    (hch_right : ∀ y ∈ (chartAt (Model k) q₀).target,
      ∀ v : TangentSpace 𝓘(ℝ, Model k) ((chartAt (Model k) q₀).symm y),
        mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀).symm y
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀)
            ((chartAt (Model k) q₀).symm y) v) = v)
    (b : Fin k) :
    let ch := chartAt (Model k) q₀
    ∃ Z : VField k N, IsSmoothField Z ∧
      ∀ᶠ y in 𝓝 (ch q₀),
        mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y) (Z (ch.symm y)) = stdE b := by
  let ch := chartAt (Model k) q₀
  let y₀ : Model k := ch q₀
  have hy0_tgt : y₀ ∈ ch.target := ch.map_source (mem_chart_source (Model k) q₀)
  let dch : (y : Model k) → TangentSpace 𝓘(ℝ, Model k) (ch.symm y) →L[ℝ] Model k :=
    fun y => mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ch.open_target y₀ hy0_tgt
  let bmp : ContDiffBump y₀ := ⟨r / 3, r / 2, by linarith, by linarith⟩
  let Z : VField k N := fun q =>
    if hq : q ∈ ch.source then
      bmp (ch q) • mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q) (stdE b)
    else 0
  have hZ_sm : IsSmoothField Z := fun q => by
    rw [contMDiffAt_section q]
    by_cases hq : q ∈ ch.source
    · have hch_q : ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞ ch q :=
        (contMDiffOn_chart (x := q₀) q hq).contMDiffAt (ch.open_source.mem_nhds hq)
      have hsec : ContMDiffOn 𝓘(ℝ, Model k) (𝓘(ℝ, Model k)).tangent ∞
          (fun q' => (⟨q', bmp (ch q') •
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q') (stdE b)⟩ :
            TangentBundle 𝓘(ℝ, Model k) N)) ch.source := fun q' hq' => by
        let tr0 := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q₀
        let sfn : VField k N := fun q'' =>
          if q'' ∈ ch.source then bmp (ch q'') • mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q'') (stdE b) else 0
        have heq_sfn : ∀ q'' ∈ ch.source, (tr0 ⟨q'', sfn q''⟩).2 = bmp (ch q'') • stdE b := fun q'' hq'' => by
          have hmb : q'' ∈ tr0.baseSet := hq''
          have hs : sfn q'' = bmp (ch q'') •
              mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q'') (stdE b) := if_pos hq''
          have hclm := TangentBundle.continuousLinearMapAt_trivializationAt
            (I := 𝓘(ℝ, Model k)) (x₀ := q₀) hq''
          have hlin : (tr0 ⟨q'', sfn q''⟩).2 = mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q'' (sfn q'') := by
            have h0 := congr_arg (fun L : TangentSpace 𝓘(ℝ, Model k) q'' →L[ℝ] Model k => L (sfn q'')) hclm
            have h2 : tr0.continuousLinearMapAt ℝ q'' (sfn q'') = (tr0 ⟨q'', sfn q''⟩).2 :=
              congr_fun (tr0.coe_linearMapAt_of_mem (R := ℝ) hmb) (sfn q'')
            have h3 : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (extChartAt 𝓘(ℝ, Model k) q₀) q'' =
                mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q'' := by
              simp only [ch, extChartAt_coe, modelWithCornersSelf_coe]; rfl
            exact h2.symm.trans (h0.trans (congr_arg (fun L => L (sfn q'')) h3))
          have hrc : dch (ch q'') (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm
              (ch q'') (stdE b)) = stdE b :=
            hch_inj (ch q'') (ch.map_source hq'') (hch_right (ch q'') (ch.map_source hq'') _)
          have hdq : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q''
              (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q'') (stdE b)) = stdE b := by
            have hl : ch.symm (ch q'') = q'' := ch.left_inv hq''
            revert hrc; dsimp only [dch]; rw [hl]; exact id
          have hms : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q''
              (bmp (ch q'') • mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q'') (stdE b)) =
              bmp (ch q'') • mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q''
                (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q'') (stdE b)) :=
            ContinuousLinearMap.map_smul _ _ _
          rw [hlin, hs, hms, hdq]; rfl
        have htr0_sm : ContMDiffWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞
            (fun q'' => (tr0 ⟨q'', sfn q''⟩).2) ch.source q' :=
          (((bmp.contDiff.contDiffAt.contMDiffAt.comp q'
            ((contMDiffOn_chart (x := q₀) q' hq').contMDiffAt
              (ch.open_source.mem_nhds hq'))).smul contMDiffAt_const).contMDiffWithinAt).congr
            heq_sfn (heq_sfn q' hq')
        have hfst0 : ContMDiffWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞
            (fun q'' => (tr0 ⟨q'', sfn q''⟩).1) ch.source q' :=
          (contMDiffWithinAt_id (I := 𝓘(ℝ, Model k)) (s := ch.source) (x := q')).congr
            (fun q'' hq'' => (tr0.coe_fst (x := ⟨q'', sfn q''⟩) (tr0.mem_source.mpr hq'')).symm)
            (tr0.coe_fst (x := ⟨q', sfn q'⟩) (tr0.mem_source.mpr hq')).symm
        have hsec0 : ContMDiffWithinAt 𝓘(ℝ, Model k) (𝓘(ℝ, Model k).prod 𝓘(ℝ, Model k)) ∞
            (fun q'' => tr0 ⟨q'', sfn q''⟩) ch.source q' :=
          hfst0.prodMk htr0_sm
        have hmem : (⟨q', sfn q'⟩ : TangentBundle 𝓘(ℝ, Model k) N) ∈ tr0.source :=
          tr0.mem_source.mpr hq'
        have htb : ContMDiffWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k).tangent ∞
            (fun q'' => (⟨q'', sfn q''⟩ : TangentBundle 𝓘(ℝ, Model k) N)) ch.source q' :=
          (((tr0.contMDiffOn_symm (IB := 𝓘(ℝ, Model k)) _ (tr0.map_source hmem)).contMDiffAt
            (tr0.open_target.mem_nhds (tr0.map_source hmem))).comp_contMDiffWithinAt q' hsec0).congr
            (fun q'' hq'' => (tr0.left_inv (x := ⟨q'', sfn q''⟩) (tr0.mem_source.mpr hq'')).symm)
            (tr0.left_inv hmem).symm
        exact htb.congr
          (fun q'' hq'' => congrArg (fun v => (⟨q'', v⟩ : TangentBundle 𝓘(ℝ, Model k) N)) (if_pos hq'').symm)
          (congrArg (fun v => (⟨q', v⟩ : TangentBundle 𝓘(ℝ, Model k) N)) (if_pos hq').symm)
      -- Note: `Z` agrees with the section above on `ch.source`!
      exact ((contMDiffWithinAt_section.mp (hsec q hq)).contMDiffAt
        (ch.open_source.mem_nhds hq)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ch.open_source.mem_nhds hq) fun q' hq' => by
          exact congr_arg (fun v => (trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q ⟨q', v⟩).2) (dif_pos hq'))
    · -- Outside `ch.preimage (tsupport bmp)` (closed in `N`!), `Z = 0`!
      have hK : IsCompact (ch.symm '' tsupport bmp) :=
        bmp.hasCompactSupport.isCompact.image_of_continuousOn
          (ch.symm.continuousOn.mono (by
            rw [bmp.tsupport_eq]
            exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hball))
      have hnotK : q ∉ ch.symm '' tsupport bmp := by
        rintro ⟨y, hy, rfl⟩
        refine hq (ch.map_target (hball ?_))
        rw [bmp.tsupport_eq] at hy
        exact Metric.closedBall_subset_ball (show r / 2 < r by linarith) hy
      refine (contMDiffAt_const (c := (0 : Model k))).congr_of_eventuallyEq ?_
      let trq := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnotK,
        trq.open_baseSet.mem_nhds (mem_baseSet_trivializationAt (Model k)
          (TangentSpace 𝓘(ℝ, Model k)) q)] with q' hq' hqb
      have hZq : Z q' = 0 := by
        by_cases hqs : q' ∈ ch.source
        · have hz1 : Z q' = bmp (ch q') •
              mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch q') (stdE b) := dif_pos hqs
          have hb0 : bmp (ch q') = 0 := Function.notMem_support.mp fun hs =>
            (show q' ∉ ch.symm '' tsupport bmp from hq')
              ⟨ch q', subset_tsupport bmp hs, ch.left_inv hqs⟩
          rw [hz1, hb0, zero_smul]; rfl
        · exact dif_neg hqs
      change (trq ⟨q', Z q'⟩).2 = 0
      rw [hZq]; exact (trq.linear ℝ hqb).map_zero
  refine ⟨Z, hZ_sm, ?_⟩
  filter_upwards [ch.open_target.mem_nhds hy0_tgt,
    Metric.closedBall_mem_nhds y₀ (by linarith : 0 < r / 3)] with y hy hcb
  have hqs : ch.symm y ∈ ch.source := ch.map_target hy
  have hz1 : dch y (Z (ch.symm y)) = bmp (ch (ch.symm y)) •
      dch y (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch (ch.symm y)) (stdE b)) := by
    rw [show Z (ch.symm y) = bmp (ch (ch.symm y)) •
      mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch (ch.symm y)) (stdE b) from dif_pos hqs]
    exact (dch y).map_smul _ _
  have h1 : bmp (ch (ch.symm y)) = 1 := by
    rw [ch.right_inv hy]; exact bmp.one_of_mem_closedBall hcb
  refine hz1.trans ?_
  rw [h1, one_smul]
  have hgen : ∀ (q : N) (yq : Model k), ch.symm yq = q →
      mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm yq)
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm yq (stdE b)) = stdE b →
      mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm yq (stdE b)) = stdE b := by
    rintro _ yq rfl h; exact h
  exact hgen (ch.symm y) (ch (ch.symm y)) (ch.left_inv hqs)
    (hch_inj (ch (ch.symm y)) (ch.map_source hqs) (hch_right (ch (ch.symm y)) (ch.map_source hqs) _))

theorem exists_product_push_raw (k : ℕ) (hk : k ≤ 4)
    (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (Model k) N] [IsManifold 𝓘(ℝ, Model k) ∞ N]
    [RiemannianBundle (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model k) ∞ (Model k) (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    (covN : Connection k N) (hcovN_sm : covN.ContMDiffCovariantDerivative ∞)
    (hLCN : IsLeviCivita covN) (alpha : ℝ)
    (hEin : IsEinstein k N covN alpha)
    (p : Model (4 - k) × N → Sol4)
    (hp_sm : ContMDiff (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model 4) ∞ p)
    (hp_iso : ∀ (x : Model (4 - k)) (q : N)
        (u₁ u₂ : Model (4 - k)) (w₁ w₂ : TangentSpace 𝓘(ℝ, Model k) q),
      inner ℝ
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₁ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₁)
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₂ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₂) =
        inner ℝ u₁ u₂ + inner ℝ w₁ w₂)
    (x₀ : Model (4 - k)) (q₀ : N) :
    let z₀ : Model 4 := (p (x₀, q₀)).vec
    let ch := chartAt (Model k) q₀
    ∃ (Φ Ψ : Model 4 → Model 4) (V : Set (Model 4))
      (splitCLM : Model (4 - k) × Model k →L[ℝ] Model 4)
      (unsplit : Model 4 →L[ℝ] Model (4 - k) × Model k),
      IsOpen V ∧ z₀ ∈ V ∧ ContinuousAt Ψ z₀ ∧ Ψ z₀ = splitCLM (x₀, ch q₀) ∧
      (∀ z ∈ V, (unsplit (Ψ z)).2 ∈ ch.target) ∧
      (∀ z ∈ V, Φ (Ψ z) = z) ∧
      (∀ r, unsplit (splitCLM r) = r) ∧
      (∀ a : Fin (4 - k), splitCLM (stdE a, 0) = stdE ⟨a.1, by omega⟩) ∧
      (∀ b : Fin k, splitCLM (0, stdE b) = stdE ⟨4 - k + b.1, by omega⟩) ∧
      (∀ z ∈ V, Function.Injective (fderiv ℝ Φ (Ψ z))) ∧
      (∀ G : Model 4 → Model 4, ContDiffOn ℝ ∞ G {w | (unsplit w).2 ∈ ch.target} →
        ∃ X : VField 4 Sol4, IsSmoothField X ∧
          ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G (Ψ z))) ∧
      (∀ {W : VField k N}, IsSmoothField W →
        ContDiffOn ℝ ∞ (fun w => splitCLM (0,
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2)
            (W (ch.symm (unsplit w).2)))) {w | (unsplit w).2 ∈ ch.target}) ∧
      (∀ (u₁ u₂ : Model (4 - k)) (W₁ W₂ : VField k N) {w : Model 4},
        (unsplit w).2 ∈ ch.target →
        gBilin (Φ w)
          (fderiv ℝ Φ w (splitCLM (u₁,
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2) (W₁ (ch.symm (unsplit w).2)))))
          (fderiv ℝ Φ w (splitCLM (u₂,
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2) (W₂ (ch.symm (unsplit w).2))))) =
        inner ℝ u₁ u₂ + inner ℝ (W₁ (ch.symm (unsplit w).2)) (W₂ (ch.symm (unsplit w).2))) ∧
      (∀ {G₁ G₂ : Model 4 → Model 4} {X₁ X₂ : VField 4 Sol4},
        ContDiffOn ℝ ∞ G₁ {w | (unsplit w).2 ∈ ch.target} →
        ContDiffOn ℝ ∞ G₂ {w | (unsplit w).2 ∈ ch.target} →
        IsSmoothField X₁ → IsSmoothField X₂ →
        (∀ᶠ z in 𝓝 z₀, (X₁ ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G₁ (Ψ z))) →
        (∀ᶠ z in 𝓝 z₀, (X₂ ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G₂ (Ψ z))) →
        ∀ᶠ z in 𝓝 z₀, (mlieBracket 𝓘(ℝ, Model 4) X₁ X₂ ⟨z⟩ : Model 4) =
          fderiv ℝ Φ (Ψ z) (fderiv ℝ G₂ (Ψ z) (G₁ (Ψ z)) - fderiv ℝ G₁ (Ψ z) (G₂ (Ψ z)))) ∧
      (∀ (ua ub : Model (4 - k)) (Wa Wb : VField k N),
        IsSmoothField Wa → IsSmoothField Wb → ∀ w, (unsplit w).2 ∈ ch.target →
        fderiv ℝ (fun v => splitCLM (ub,
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit v).2) (Wb (ch.symm (unsplit v).2)))) w
          (splitCLM (ua, mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2) (Wa (ch.symm (unsplit w).2)))) -
        fderiv ℝ (fun v => splitCLM (ua,
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit v).2) (Wa (ch.symm (unsplit v).2)))) w
          (splitCLM (ub, mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2) (Wb (ch.symm (unsplit w).2)))) =
        splitCLM (0, mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm (unsplit w).2)
          (mlieBracket 𝓘(ℝ, Model k) Wa Wb (ch.symm (unsplit w).2)))) ∧
      ContDiffOn ℝ ∞ Φ {w | (unsplit w).2 ∈ ch.target} ∧
      ContDiffOn ℝ ∞ Ψ V ∧
      (∀ z ∈ V, ∀ u : Model 4, fderiv ℝ Ψ z (fderiv ℝ Φ (Ψ z) u) = u) ∧
      (∀ y ∈ ch.target, Function.Injective (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y)) ∧
      (∀ y ∈ ch.target, ∀ v : TangentSpace 𝓘(ℝ, Model k) (ch.symm y),
        mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y) v) = v) := by
  set z₀ : Model 4 := (p (x₀, q₀)).vec
  -- Compose `p` with `(chartAt (Model k) q₀).symm` to form a local `C^∞` map
  -- `Φ : Model 4 → Model 4` via the isometric splitting `Model 4 ≃L[ℝ] Model (4 - k) × Model k`!
  let ch := chartAt (Model k) q₀
  set y₀ : Model k := ch q₀
  have hq0_src : q₀ ∈ ch.source := mem_chart_source (Model k) q₀
  have hy0_tgt : y₀ ∈ ch.target := ch.map_source hq0_src
  let splitL : Model (4 - k) × Model k → Model 4 := fun r =>
    ∑ i : Fin 4, (if h : i.1 < 4 - k then r.1 ⟨i.1, h⟩
      else r.2 ⟨i.1 - (4 - k), by omega⟩) • stdE i
  let unsplit1 : Model 4 →L[ℝ] Model (4 - k) :=
    ∑ a : Fin (4 - k), (EuclideanSpace.proj ⟨a.1, by omega⟩ : Model 4 →L[ℝ] ℝ).smulRight (stdE a)
  let unsplit2 : Model 4 →L[ℝ] Model k :=
    ∑ b : Fin k, (EuclideanSpace.proj ⟨4 - k + b.1, by omega⟩ : Model 4 →L[ℝ] ℝ).smulRight (stdE b)
  let unsplit : Model 4 →L[ℝ] Model (4 - k) × Model k := unsplit1.prod unsplit2
  let w₀ : Model 4 := splitL (x₀, y₀)
  have hsplit_apply : ∀ (r : Model (4 - k) × Model k) (i : Fin 4),
      (splitL r).ofLp i = if h : i.1 < 4 - k then r.1.ofLp ⟨i.1, h⟩
        else r.2.ofLp ⟨i.1 - (4 - k), by omega⟩ := fun r i => by
    simp only [splitL, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin 4,
        ((if h : j.1 < 4 - k then r.1.ofLp ⟨j.1, h⟩
          else r.2.ofLp ⟨j.1 - (4 - k), by omega⟩) • stdE j).ofLp i =
        if i = j then (if h : j.1 < 4 - k then r.1.ofLp ⟨j.1, h⟩
          else r.2.ofLp ⟨j.1 - (4 - k), by omega⟩) else 0 := fun j => by
      rw [ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  have hun1 : ∀ (w : Model 4) (a : Fin (4 - k)),
      (unsplit1 w).ofLp a = w.ofLp ⟨a.1, by omega⟩ := fun w a => by
    simp [unsplit1, WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.proj, stdE_apply]
  have hun2 : ∀ (w : Model 4) (b : Fin k),
      (unsplit2 w).ofLp b = w.ofLp ⟨4 - k + b.1, by omega⟩ := fun w b => by
    simp [unsplit2, WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.proj, stdE_apply]
  have hunsplit_split : ∀ r : Model (4 - k) × Model k, unsplit (splitL r) = r := fun r => by
    apply Prod.ext
    · ext a; simp [unsplit, hun1, hsplit_apply, a.2]
    · ext b
      have hnb : ¬ (4 - k + b.1 < 4 - k) := by omega
      have hsub : 4 - k + b.1 - (4 - k) = b.1 := by omega
      simp [unsplit, hun2, hsplit_apply, hnb, hsub]
  have hsplit_unsplit : ∀ w : Model 4, splitL (unsplit w) = w := fun w => by
    ext i; simp only [hsplit_apply, unsplit, ContinuousLinearMap.prod_apply]
    split_ifs with h
    · rw [hun1]
    · rw [hun2]; have he : (⟨4 - k + (i.1 - (4 - k)), by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega); rw [he]
  let Φ : Model 4 → Model 4 := fun w => (p ((unsplit w).1, ch.symm (unsplit w).2)).vec
  have hΦ0 : Φ w₀ = z₀ := by simp [Φ, w₀, hunsplit_split, y₀, ch.left_inv hq0_src, z₀]
  have hW_open : IsOpen {w : Model 4 | (unsplit w).2 ∈ ch.target} :=
    ch.open_target.preimage (continuous_snd.comp unsplit.continuous)
  have hw0_W : w₀ ∈ {w : Model 4 | (unsplit w).2 ∈ ch.target} := by
    simp [w₀, hunsplit_split, hy0_tgt]
  -- Smoothness of `Φ` on `{w | (unsplit w).2 ∈ ch.target}`
  have hvec_sm : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ Sol4.vec := sol4_vec_smooth
  have hΦ_sm : ContDiffOn ℝ ∞ Φ {w : Model 4 | (unsplit w).2 ∈ ch.target} := fun w hw => by
    have hch_sm : ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞ ch.symm (unsplit w).2 :=
      contMDiffOn_chart_symm (x := q₀) (unsplit w).2 hw |>.contMDiffAt (ch.open_target.mem_nhds hw)
    have hprod_sm : ContMDiffAt 𝓘(ℝ, Model 4) (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) ∞
        (fun v : Model 4 => ((unsplit v).1, ch.symm (unsplit v).2)) w :=
      (unsplit1.contDiff.contDiffAt.contMDiffAt).prodMk
        (hch_sm.comp w unsplit2.contDiff.contDiffAt.contMDiffAt)
    exact ((hvec_sm.contMDiffAt.comp w ((hp_sm.contMDiffAt).comp w hprod_sm)).contDiffAt).contDiffWithinAt
  -- Relate `fderiv ℝ Φ w` to `mfderiv` of `p` along the two factors!
  let dchSymm : Model k → Model k →L[ℝ] TangentSpace 𝓘(ℝ, Model k) (ch.symm y₀) := fun _ => 0
  have hdΦ_split : ∀ w ∈ {v : Model 4 | (unsplit v).2 ∈ ch.target}, ∀ u : Model 4,
      fderiv ℝ Φ w u =
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4)
          (fun x' => p (x', ch.symm (unsplit w).2)) (unsplit w).1 (unsplit1 u) : Model 4) +
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4)
          (fun q' => p ((unsplit w).1, q')) (ch.symm (unsplit w).2)
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 u)) : Model 4) := by
    intro w hw u
    set x := (unsplit w).1; set y := (unsplit w).2; set q := ch.symm y
    have hch_d : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y :=
      (contMDiffOn_chart_symm (x := q₀) y hw |>.contMDiffAt
        (ch.open_target.mem_nhds hw)).mdifferentiableAt infty_ne_zero
    have hp_d : MDifferentiableAt (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model 4)
        p (x, q) := hp_sm.contMDiffAt.mdifferentiableAt infty_ne_zero
    -- Express in the chart `ch` at `q`: `(x', y') ↦ (p (x', ch.symm y')).vec`!
    let P : Model (4 - k) × Model k → Model 4 := fun r => (p (r.1, ch.symm r.2)).vec
    have hP_d : DifferentiableAt ℝ P (x, y) := by
      have h1 : ContMDiffAt 𝓘(ℝ, Model (4 - k) × Model k)
          (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) ∞
          (fun r : Model (4 - k) × Model k => (r.1, ch.symm r.2)) (x, y) :=
        (contDiff_fst.contDiffAt.contMDiffAt).prodMk
          (contMDiffOn_chart_symm (x := q₀) y hw |>.contMDiffAt (ch.open_target.mem_nhds hw) |>.comp
            (x, y) contDiff_snd.contDiffAt.contMDiffAt)
      exact ((hvec_sm.contMDiffAt.comp (x, y) (hp_sm.contMDiffAt.comp (x, y) h1)).contDiffAt).differentiableAt infty_ne_zero
    have hΦ_P : Φ = P ∘ unsplit := rfl
    have htot : fderiv ℝ Φ w u =
        fderiv ℝ (fun x' => P (x', y)) x (unsplit1 u) +
        fderiv ℝ (fun y' => P (x, y')) y (unsplit2 u) := by
      rw [hΦ_P, (hP_d.hasFDerivAt.comp w unsplit.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
      have hsplit_u : unsplit u = (unsplit1 u, 0) + (0, unsplit2 u) := by
        apply Prod.ext <;> simp [unsplit]
      rw [hsplit_u, map_add]
      have hf1 : fderiv ℝ (fun x' => P (x', y)) x (unsplit1 u) = fderiv ℝ P (x, y) (unsplit1 u, 0) := by
        have h := (HasFDerivAt.comp (g := P) (f := fun x' => (x', y)) x hP_d.hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv
        exact (congr_arg (fun L : Model (4 - k) →L[ℝ] Model 4 => L (unsplit1 u)) h).trans (by simp)
      have hf2 : fderiv ℝ (fun y' => P (x, y')) y (unsplit2 u) = fderiv ℝ P (x, y) (0, unsplit2 u) := by
        have h := (HasFDerivAt.comp (g := P) (f := fun y' => (x, y')) y hP_d.hasFDerivAt
          ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv
        exact (congr_arg (fun L : Model k →L[ℝ] Model 4 => L (unsplit2 u)) h).trans (by simp)
      rw [hf1, hf2]
    rw [htot]; congr 1
    · have hm1 : MDifferentiableAt 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x :=
        hp_d.comp x (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := q)))
      have hv1 : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) :=
        hvec_sm.contMDiffAt.mdifferentiableAt infty_ne_zero
      have hc1 := mfderiv_comp x hv1 hm1
      have hvid : ∀ v, mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) v = (v : Model 4) :=
        fun v => by
          have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (p (x, q)) Sol4.vec = id := rfl
          have hm : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) =
              (ContinuousLinearMap.id ℝ (Model 4) :
                TangentSpace 𝓘(ℝ, Model 4) (p (x, q)) →L[ℝ] Model 4) := by
            refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hv1, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
          rw [hm]; rfl
      rw [mfderiv_eq_fderiv] at hc1
      exact (congr_arg (fun L => L (unsplit1 u)) hc1).trans (hvid _)
    · have hm2 : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q :=
        hp_d.comp q ((mdifferentiableAt_const (c := x)).prodMk mdifferentiableAt_id)
      have hv1 : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) :=
        hvec_sm.contMDiffAt.mdifferentiableAt infty_ne_zero
      have hc2 := mfderiv_comp y hv1 (hm2.comp y hch_d)
      rw [mfderiv_comp y hm2 hch_d, mfderiv_eq_fderiv] at hc2
      have hvid : ∀ v, mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) v = (v : Model 4) :=
        fun v => by
          have hw : writtenInExtChartAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (p (x, q)) Sol4.vec = id := rfl
          have hm : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) Sol4.vec (p (x, q)) =
              (ContinuousLinearMap.id ℝ (Model 4) :
                TangentSpace 𝓘(ℝ, Model 4) (p (x, q)) →L[ℝ] Model 4) := by
            refine ContinuousLinearMap.ext fun u => ?_; simp only [mfderiv, hv1, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]; change fderiv ℝ (id : Model 4 → Model 4) _ u = u; exact congr_fun (congr_arg DFunLike.coe fderiv_id) u
          rw [hm]; rfl
      exact (congr_arg (fun L => L (unsplit2 u)) hc2).trans (hvid _)
  -- Local inverse `Ψ` of `Φ` around `z₀` via IFT!
  have hΦ_ca : ContDiffAt ℝ ∞ Φ w₀ := (hΦ_sm w₀ hw0_W).contDiffAt (hW_open.mem_nhds hw0_W)
  have hch_inj : ∀ y ∈ ch.target,
      Function.Injective (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y) := fun y hy u v huv => by
    have h1 : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y) :=
      (contMDiffOn_chart (x := q₀) (ch.symm y) (ch.map_target hy) |>.contMDiffAt
        (ch.open_source.mem_nhds (ch.map_target hy))).mdifferentiableAt infty_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y :=
      (contMDiffOn_chart_symm (x := q₀) y hy |>.contMDiffAt
        (ch.open_target.mem_nhds hy)).mdifferentiableAt infty_ne_zero
    have hid : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (ch ∘ ch.symm) y =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Model k) y) := by
      have hev : ch ∘ ch.symm =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (ch.open_target.mem_nhds hy) fun y' hy' => ch.right_inv hy'
      rw [hev.mfderiv_eq, mfderiv_id]
    rw [mfderiv_comp y h1 h2] at hid
    have h3 : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y u) = u :=
      congr_arg (fun L => L u) hid
    have h4 : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y v) = v :=
      congr_arg (fun L => L v) hid
    rw [← h3, ← h4, huv]
  have hdΦ_inj : ∀ w ∈ {v : Model 4 | (unsplit v).2 ∈ ch.target},
      Function.Injective (fderiv ℝ Φ w) := fun w hw u v huv => by
    have h0 : fderiv ℝ Φ w (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hiso := hp_iso (unsplit w).1 (ch.symm (unsplit w).2) (unsplit1 (u - v)) (unsplit1 (u - v))
      (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v)))
      (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v)))
    rw [sol4_inner_eq] at hiso
    have hsum0 : gBilin (Φ w) (fderiv ℝ Φ w (u - v)) (fderiv ℝ Φ w (u - v)) = 0 := by
      rw [h0, map_zero]
    have hiso' : gBilin (Φ w) (fderiv ℝ Φ w (u - v)) (fderiv ℝ Φ w (u - v)) =
        inner ℝ (unsplit1 (u - v)) (unsplit1 (u - v)) +
        inner ℝ (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v)))
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v))) := by
      have hd := hdΦ_split w hw (u - v)
      have hcg : gBilin (Φ w) (fderiv ℝ Φ w (u - v)) (fderiv ℝ Φ w (u - v)) =
          gBilin (Φ w) _ _ := congr_arg₂ (fun a b => gBilin (Φ w) a b) hd hd
      exact hcg.trans hiso
    rw [hsum0] at hiso'
    clear hiso; rename' hiso' => hiso
    have hu1_nn : (0 : ℝ) ≤ inner ℝ (unsplit1 (u - v)) (unsplit1 (u - v)) := real_inner_self_nonneg
    have hu2_nn : (0 : ℝ) ≤ inner ℝ
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v)))
        (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (unsplit w).2 (unsplit2 (u - v))) :=
      real_inner_self_nonneg
    have hu1 : unsplit1 (u - v) = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) hu1_nn)
    have hu2m := inner_self_eq_zero.mp (le_antisymm (by linarith) hu2_nn)
    have hu2 : unsplit2 (u - v) = 0 :=
      hch_inj (unsplit w).2 hw (hu2m.trans (map_zero _).symm)
    have hun : unsplit (u - v) = 0 := Prod.ext hu1 hu2
    have hsp := congr_arg splitL hun
    rw [hsplit_unsplit, show splitL 0 = 0 by simp [splitL]] at hsp
    exact sub_eq_zero.mp hsp
  obtain ⟨Ψ, V, hΨ0, hVopen, hzV, hV_sm, hV_tgt, hV_inv⟩ :=
    exists_smooth_local_right_inv hW_open hw0_W hΦ0 hΦ_sm hdΦ_inj
  have hdΨ_dΦ : ∀ z ∈ V, ∀ u : Model 4, fderiv ℝ Ψ z (fderiv ℝ Φ (Ψ z) u) = u := fun z hz u => by
    have hΨd := ((hV_sm z hz).contDiffAt (hVopen.mem_nhds hz)).differentiableAt infty_ne_zero
    have hΦd := ((hΦ_sm (Ψ z) (hV_tgt z hz)).contDiffAt
      (hW_open.mem_nhds (hV_tgt z hz))).differentiableAt infty_ne_zero
    have hid : fderiv ℝ (Φ ∘ Ψ) z = ContinuousLinearMap.id ℝ (Model 4) :=
      ((hasFDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVopen.mem_nhds hz) fun y hy => hV_inv y hy)).fderiv
    have hc := (hΦd.hasFDerivAt.comp z hΨd.hasFDerivAt).fderiv
    exact hdΦ_inj (Ψ z) (hV_tgt z hz)
      (by simpa [hid] using congr_arg (fun L => L (fderiv ℝ Φ (Ψ z) u)) hc.symm)
  -- Local pushforward of any `G : Model 4 → Model 4` smooth on `W` to a smooth `VField 4 Sol4`:
  -- `push G` agrees near `z₀` with `z ↦ fderiv ℝ Φ (Ψ z) (G (Ψ z))`!
  let Wset : Set (Model 4) := {w : Model 4 | (unsplit w).2 ∈ ch.target}
  have push_ex : ∀ G : Model 4 → Model 4, ContDiffOn ℝ ∞ G Wset →
      ∃ X : VField 4 Sol4, IsSmoothField X ∧
        ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G (Ψ z)) := fun G hG =>
    exists_smooth_field_eq_near (hVopen.mem_nhds hzV)
      (((hΦ_sm.fderivWithin (m := (∞ : ℕ∞ω)) (hW_open.uniqueDiffOn) infty_add_one_le).comp hV_sm hV_tgt).clm_apply
        (hG.comp hV_sm hV_tgt) |>.congr fun z hz => by
          dsimp only [Function.comp_apply]; rw [fderivWithin_of_isOpen hW_open (hV_tgt z hz)])
  -- Lie bracket of pushforwards: `[push G₁, push G₂] ⟨z⟩ = dΦ (Ψ z) (dG₂(G₁) - dG₁(G₂))`!
  have push_lie : ∀ {G₁ G₂ : Model 4 → Model 4} {X₁ X₂ : VField 4 Sol4},
      ContDiffOn ℝ ∞ G₁ Wset → ContDiffOn ℝ ∞ G₂ Wset →
      IsSmoothField X₁ → IsSmoothField X₂ →
      (∀ᶠ z in 𝓝 z₀, (X₁ ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G₁ (Ψ z))) →
      (∀ᶠ z in 𝓝 z₀, (X₂ ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (G₂ (Ψ z))) →
      ∀ᶠ z in 𝓝 z₀, (mlieBracket 𝓘(ℝ, Model 4) X₁ X₂ ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (fderiv ℝ G₂ (Ψ z) (G₁ (Ψ z)) - fderiv ℝ G₁ (Ψ z) (G₂ (Ψ z))) := by
    intro G₁ G₂ X₁ X₂ hG1 hG2 hX1 hX2 he1 he2
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hVopen.mem_nhds hzV) (Filter.inter_mem he1 he2))
    filter_upwards [hUopen.mem_nhds hzU] with z hz
    rcases hUsub hz with ⟨hzVm, hx1, hx2⟩
    have hwW : Ψ z ∈ Wset := hV_tgt z hzVm
    have hdir : ∀ (A B : Model 4 → Model 4), ContDiffOn ℝ ∞ B Wset →
        fderiv ℝ (fun y => fderiv ℝ Φ (Ψ y) (B (Ψ y))) z (fderiv ℝ Φ (Ψ z) (A (Ψ z))) =
          fderiv ℝ (fderiv ℝ Φ) (Ψ z) (A (Ψ z)) (B (Ψ z)) +
            fderiv ℝ Φ (Ψ z) (fderiv ℝ B (Ψ z) (A (Ψ z))) := fun A B hB => by
      have hΦ2 := (((hΦ_sm.contDiffAt (hW_open.mem_nhds hwW)).fderiv_right (m := (∞ : ℕ∞ω)) infty_add_one_le).differentiableAt
        (by norm_num)).hasFDerivAt
      have hBd := ((hB.contDiffAt (hW_open.mem_nhds hwW)).differentiableAt infty_ne_zero).hasFDerivAt
      have hΨd := (((hV_sm z hzVm).contDiffAt (hVopen.mem_nhds hzVm)).differentiableAt infty_ne_zero).hasFDerivAt
      have hc := ((hΦ2.clm_apply hBd).comp z hΨd).fderiv
      change (fderiv ℝ ((fun w => fderiv ℝ Φ w (B w)) ∘ Ψ) z) _ = _
      rw [hc]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.flip_apply, hdΨ_dΦ z hzVm]; abel
    have he1' : ∀ᶠ y in 𝓝 z, (X₁ ⟨y⟩ : Model 4) = fderiv ℝ Φ (Ψ y) (G₁ (Ψ y)) :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun y hy => (hUsub hy).2.1
    have he2' : ∀ᶠ y in 𝓝 z, (X₂ ⟨y⟩ : Model 4) = fderiv ℝ Φ (Ψ y) (G₂ (Ψ y)) :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun y hy => (hUsub hy).2.2
    rw [sol4_mlieBracket_eq ((sol4_field_smooth_iff.mp hX1).differentiable infty_ne_zero z)
        ((sol4_field_smooth_iff.mp hX2).differentiable infty_ne_zero z),
      Filter.EventuallyEq.fderiv_eq he2', Filter.EventuallyEq.fderiv_eq he1', hx1, hx2, hdir G₁ G₂ hG2, hdir G₂ G₁ hG1,
      (hΦ_sm.contDiffAt (hW_open.mem_nhds hwW)).isSymmSndFDerivAt minSmooth2_le_infty
        (G₁ (Ψ z)) (G₂ (Ψ z)), map_sub]
    abel
  -- Pullback of any smooth `W : VField k N` to a vector field `liftN W : Model 4 → Model 4` on `Wset`:
  let liftE : Fin (4 - k) → Model 4 → Model 4 := fun a _ => splitL (stdE a, 0)
  let dch : ∀ y : Model k, TangentSpace 𝓘(ℝ, Model k) (ch.symm y) →L[ℝ] Model k := fun y =>
    mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
  let liftN : VField k N → Model 4 → Model 4 := fun W w =>
    splitL (0, dch (unsplit w).2 (W (ch.symm (unsplit w).2)))
  have hsplitL_clm : ∃ L : Model (4 - k) × Model k →L[ℝ] Model 4, ∀ r, L r = splitL r := by
    refine ⟨∑ i : Fin 4, (if h : i.1 < 4 - k then
        ((EuclideanSpace.proj ⟨i.1, h⟩ : Model (4 - k) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (Model (4 - k)) (Model k)))
      else ((EuclideanSpace.proj ⟨i.1 - (4 - k), by omega⟩ : Model k →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (Model (4 - k)) (Model k)))).smulRight (stdE i),
      fun r => PiLp.ext fun i => by
        rw [hsplit_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, ofLp_sum4]
        have ht : ∀ j : Fin 4,
            (((if h : j.1 < 4 - k then
              (EuclideanSpace.proj ⟨j.1, h⟩ : Model (4 - k) →L[ℝ] ℝ).comp
                (ContinuousLinearMap.fst ℝ (Model (4 - k)) (Model k))
              else (EuclideanSpace.proj ⟨j.1 - (4 - k), by omega⟩ : Model k →L[ℝ] ℝ).comp
                (ContinuousLinearMap.snd ℝ (Model (4 - k)) (Model k))).smulRight
                  (stdE j)) r).ofLp i =
            if i = j then (if h : j.1 < 4 - k then r.1.ofLp ⟨j.1, h⟩
              else r.2.ofLp ⟨j.1 - (4 - k), by omega⟩) else 0 := fun j => by
          rw [ContinuousLinearMap.smulRight_apply, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero]
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]; split_ifs <;> rfl
          · simp [hij]
        rw [Finset.sum_congr rfl fun j _ => ht j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]⟩
  rcases hsplitL_clm with ⟨splitCLM, hsplitCLM⟩
  have hch_right : ∀ y ∈ ch.target, ∀ v : TangentSpace 𝓘(ℝ, Model k) (ch.symm y),
      mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y (dch y v) = v := fun y hy v => by
    have h1 : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y) :=
      (contMDiffOn_chart (x := q₀) (ch.symm y) (ch.map_target hy) |>.contMDiffAt
        (ch.open_source.mem_nhds (ch.map_target hy))).mdifferentiableAt infty_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y :=
      (contMDiffOn_chart_symm (x := q₀) y hy |>.contMDiffAt
        (ch.open_target.mem_nhds hy)).mdifferentiableAt infty_ne_zero
    have hid : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (ch.symm ∘ ch) (ch.symm y) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Model k) (ch.symm y)) := by
      have hev : ch.symm ∘ ch =ᶠ[𝓝 (ch.symm y)] id :=
        Filter.eventually_of_mem (ch.open_source.mem_nhds (ch.map_target hy)) fun q hq => ch.left_inv hq
      rw [hev.mfderiv_eq, mfderiv_id]
    have h2' : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch (ch.symm y)) := by
      rwa [ch.right_inv hy]
    rw [mfderiv_comp (ch.symm y) h2' h1] at hid
    have h3 : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch (ch.symm y)) (dch y v) = v :=
      congr_arg (fun L => L v) hid
    have h4 : ∀ (z : Model k) (hz : z = ch (ch.symm y))
        (w : TangentSpace 𝓘(ℝ, Model k) (ch.symm z)),
          w = cast (by rw [hz]) (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm (ch (ch.symm y)) (dch y v)) →
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm z (dch y v) = w := by
      rintro _ rfl _ rfl; rfl
    exact (h4 y (ch.right_inv hy).symm v (by rw [h3]; rfl))
  have hliftN_sm : ∀ {W : VField k N}, IsSmoothField W → ContDiffOn ℝ ∞ (liftN W) Wset := by
    intro W hW w hw
    -- In chart `ch`, `y ↦ dch y (W (ch.symm y))` IS the local representation of `T% W`!
    have hloc : ContDiffOn ℝ ∞ (fun y : Model k => dch y (W (ch.symm y))) ch.target := by
      intro y hy
      let tr0 := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q₀
      have hqs0 : ch.symm y ∈ ch.source := ch.map_target hy
      have hmem0 : (⟨ch.symm y, W (ch.symm y)⟩ : TangentBundle 𝓘(ℝ, Model k) N) ∈ tr0.source :=
        tr0.mem_source.mpr hqs0
      have htr_sm : ContMDiffAt 𝓘(ℝ, Model k) (𝓘(ℝ, Model k).prod 𝓘(ℝ, Model k)) ∞
          (fun q => tr0 ⟨q, W q⟩) (ch.symm y) :=
        ((tr0.contMDiffOn (IB := 𝓘(ℝ, Model k)) _ hmem0).contMDiffAt
          (tr0.open_source.mem_nhds hmem0)).comp (ch.symm y) (hW (ch.symm y))
      have hs : ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞
          (fun q => (tr0 ⟨q, W q⟩).2) (ch.symm y) := contMDiffAt_snd.comp (ch.symm y) htr_sm
      have hcs : ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞ ch.symm y :=
        (contMDiffOn_chart_symm (x := q₀) y hy).contMDiffAt (ch.open_target.mem_nhds hy)
      have hc := ((hs.comp y hcs).contDiffAt).contDiffWithinAt (s := ch.target)
      have heq_pt : ∀ y' ∈ ch.target, (tr0 ⟨ch.symm y', W (ch.symm y')⟩).2 =
          dch y' (W (ch.symm y')) := fun y' hy' => by
        have hqs : ch.symm y' ∈ (chartAt (Model k) q₀).source := ch.map_target hy'
        have hmb : ch.symm y' ∈ tr0.baseSet := hqs
        have ht := congr_arg (fun L => L (W (ch.symm y')))
          (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, Model k)) hqs)
        have hl : tr0.continuousLinearMapAt ℝ (ch.symm y') (W (ch.symm y')) =
            (tr0 ⟨ch.symm y', W (ch.symm y')⟩).2 :=
          congr_fun (tr0.coe_linearMapAt_of_mem (R := ℝ) hmb) (W (ch.symm y'))
        have hext : mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (extChartAt 𝓘(ℝ, Model k) q₀)
            (ch.symm y') = dch y' := by
          simp only [dch, ch, extChartAt_coe, modelWithCornersSelf_coe]; rfl
        exact hl.symm.trans (ht.trans (congr_arg (fun L => L (W (ch.symm y'))) hext))
      exact hc.congr (fun y' hy' => (heq_pt y' hy').symm) (heq_pt y hy).symm
    have hfn : liftN W = fun v => splitCLM (0, dch (unsplit2 v) (W (ch.symm (unsplit2 v)))) := by
      funext v; exact (hsplitCLM _).symm
    rw [hfn]
    exact splitCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (hloc.comp unsplit2.contDiff.contDiffOn fun v hv => hv)) w hw
  -- Inner products and directional derivatives of pushed fields on `Sol4` match the product metric!
  have push_inner : ∀ (u₁ u₂ : Model (4 - k)) (W₁ W₂ : VField k N) {w : Model 4}, w ∈ Wset →
      gBilin (Φ w) (fderiv ℝ Φ w (splitL (u₁, dch (unsplit w).2 (W₁ (ch.symm (unsplit w).2)))))
        (fderiv ℝ Φ w (splitL (u₂, dch (unsplit w).2 (W₂ (ch.symm (unsplit w).2))))) =
        inner ℝ u₁ u₂ + inner ℝ (W₁ (ch.symm (unsplit w).2)) (W₂ (ch.symm (unsplit w).2)) := by
    intro u₁ u₂ W₁ W₂ w hw
    have hu1 : ∀ a b, unsplit1 (splitL (a, b)) = a := fun a b => congr_arg Prod.fst (hunsplit_split (a, b))
    have hu2 : ∀ a b, unsplit2 (splitL (a, b)) = b := fun a b => congr_arg Prod.snd (hunsplit_split (a, b))
    rw [hdΦ_split w hw, hdΦ_split w hw, hu1, hu1, hu2, hu2,
      hch_right (unsplit w).2 hw, hch_right (unsplit w).2 hw]
    exact hp_iso (unsplit w).1 (ch.symm (unsplit w).2) u₁ u₂ _ _
  -- Pushforward preserves Levi-Civita covariant derivative!
  have hlie_rel : ∀ (ua ub : Model (4 - k)) (Wa Wb : VField k N),
      IsSmoothField Wa → IsSmoothField Wb → ∀ w ∈ Wset,
      fderiv ℝ (fun v => splitL (ub, dch (unsplit v).2 (Wb (ch.symm (unsplit v).2)))) w
          (splitL (ua, dch (unsplit w).2 (Wa (ch.symm (unsplit w).2)))) -
        fderiv ℝ (fun v => splitL (ua, dch (unsplit v).2 (Wa (ch.symm (unsplit v).2)))) w
          (splitL (ub, dch (unsplit w).2 (Wb (ch.symm (unsplit w).2)))) =
        liftN (mlieBracket 𝓘(ℝ, Model k) Wa Wb) w := by
    intro ua ub Wa Wb hWa hWb w hw
    set y := (unsplit w).2
    have hloc_d : ∀ (uc : Model (4 - k)) (Wc : VField k N) (ud : Model (4 - k)) (vd : Model k),
        IsSmoothField Wc →
        fderiv ℝ (fun v => splitL (uc, dch (unsplit v).2 (Wc (ch.symm (unsplit v).2)))) w
            (splitL (ud, vd)) =
          splitL (0, fderiv ℝ (fun y' => dch y' (Wc (ch.symm y'))) y vd) := by
      intro uc Wc ud vd hWc
      let fw : Model k → Model k := fun y' => dch y' (Wc (ch.symm y'))
      have hfw : DifferentiableAt ℝ fw y := by
        have := ((hliftN_sm hWc).contDiffAt (hW_open.mem_nhds hw)).differentiableAt infty_ne_zero
        have heq : ∀ y' : Model k, fw y' = unsplit2 (liftN Wc (splitCLM (0, y'))) := fun y' => by
          have hu2 : (unsplit (splitL (0, y'))).2 = y' :=
            congr_arg Prod.snd (hunsplit_split (0, y'))
          dsimp only [liftN]; rw [hsplitCLM, hu2]
          exact (congr_arg Prod.snd (hunsplit_split (0, fw y'))).symm
        have hsw : splitCLM (0, y) ∈ Wset := by
          change (unsplit (splitCLM (0, y))).2 ∈ ch.target
          rw [hsplitCLM, hunsplit_split]; exact hw
        have hd1 : DifferentiableAt ℝ (fun y' : Model k =>
            unsplit2 (liftN Wc (splitCLM (0, y')))) y :=
          DifferentiableAt.comp (g := unsplit2) y unsplit2.differentiableAt
            (DifferentiableAt.comp (g := liftN Wc) y
              (((hliftN_sm hWc).contDiffAt (hW_open.mem_nhds hsw)).differentiableAt infty_ne_zero)
              (DifferentiableAt.comp (g := splitCLM) y splitCLM.differentiableAt
                ((differentiableAt_const (0 : Model (4 - k))).prodMk differentiableAt_id)))
        exact hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
      have hfn : (fun v => splitL (uc, fw (unsplit v).2)) =
          fun v => splitCLM (uc, 0) + splitCLM (0, fw (unsplit2 v)) := by
        funext v; simp [← hsplitCLM, ← map_add, unsplit]
      have hd := ((hasFDerivAt_const (splitCLM (uc, 0)) w).add
        (splitCLM.hasFDerivAt.comp w ((hasFDerivAt_const (0 : Model (4 - k)) w).prodMk
          (hfw.hasFDerivAt.comp w unsplit2.hasFDerivAt)))).fderiv
      have hfeq : fderiv ℝ (fun v => splitL (uc, fw (unsplit v).2)) w =
          fderiv ℝ (fun v => splitCLM (uc, 0) + splitCLM (0, fw (unsplit2 v))) w :=
        congr_arg (fun g => fderiv ℝ g w) hfn
      have hu2 : unsplit2 (splitL (ud, vd)) = vd := congr_arg Prod.snd (hunsplit_split (ud, vd))
      exact (congr_arg (fun L => L (splitL (ud, vd))) (hfeq.trans hd)).trans
        (by simp only [ContinuousLinearMap.zero_apply, zero_add,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hu2, hsplitCLM]
            rfl)
    refine (congr_arg₂ (· - ·)
      (hloc_d ub Wb ua (dch y (Wa (ch.symm y))) hWb)
      (hloc_d ua Wa ub (dch y (Wb (ch.symm y))) hWa)).trans ?_
    simp only [← hsplitCLM, ← map_sub, liftN, Prod.mk_sub_mk, sub_self]
    congr 2
    -- Local formula for `dch y (mlieBracket Wa Wb (ch.symm y))` in chart `ch`!
    have hq_src : ch.symm y ∈ ch.source := ch.map_target hw
    have hbr : dch y (mlieBracket 𝓘(ℝ, Model k) Wa Wb (ch.symm y)) =
        fderiv ℝ (fun y' => dch y' (Wb (ch.symm y'))) y (dch y (Wa (ch.symm y))) -
        fderiv ℝ (fun y' => dch y' (Wa (ch.symm y'))) y (dch y (Wb (ch.symm y))) := by
      have hch_d : ∀ y' ∈ ch.target,
          MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y') := fun y' hy' =>
        ((contMDiffOn_chart (x := q₀) (ch.symm y') (ch.map_target hy')).contMDiffAt
          (ch.open_source.mem_nhds (ch.map_target hy'))).mdifferentiableAt infty_ne_zero
      -- Direct via `mpullback`: `mpullback ch W y' = dch y' (W (ch.symm y'))` on `ch.target`!
      have hcs_d : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y :=
        ((contMDiffOn_chart_symm (x := q₀) y hw).contMDiffAt
          (ch.open_target.mem_nhds hw)).mdifferentiableAt infty_ne_zero
      have hmp : ∀ (Wc : VField k N),
          (VectorField.mpullback 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm Wc) =ᶠ[𝓝 y]
            fun y' => dch y' (Wc (ch.symm y')) := fun Wc =>
        Filter.eventually_of_mem (ch.open_target.mem_nhds (show y ∈ ch.target from hw)) fun y' hy' => by
          have hinv : Function.LeftInverse (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y'))
              (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y') := fun u =>
            hch_inj y' hy' (hch_right y' hy' _)
          have hrinv := hch_right y' hy'
          let eC : TangentSpace 𝓘(ℝ, Model k) y' ≃L[ℝ] TangentSpace 𝓘(ℝ, Model k) (ch.symm y') :=
            { toLinearEquiv :=
                { toFun := mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y'
                  invFun := dch y'
                  left_inv := hinv
                  right_inv := hrinv
                  map_add' := map_add _
                  map_smul' := map_smul _ }
              continuous_toFun := (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y').continuous
              continuous_invFun := (dch y').continuous }
          have hinv_eq : ContinuousLinearMap.inverse
              (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y') = (eC.symm : _ →L[ℝ] _) :=
            ContinuousLinearMap.inverse_equiv eC
          simp only [VectorField.mpullback, VectorField.mpullbackWithin, mfderivWithin_univ,
            hinv_eq]; rfl
      have : IsManifold 𝓘(ℝ, Model k) (minSmoothness ℝ 2) N :=
        IsManifold.of_le (n := ∞) minSmooth2_le_infty
      have hmp_br := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, Model k))
        (I' := 𝓘(ℝ, Model k)) (x₀ := y)
        ((hWa (ch.symm y)).mdifferentiableAt infty_ne_zero)
        ((hWb (ch.symm y)).mdifferentiableAt infty_ne_zero)
        ((contMDiffOn_chart_symm (x := q₀) y hw).contMDiffAt (ch.open_target.mem_nhds hw))
        minSmooth2_le_infty
      have h1 := (hmp (mlieBracket 𝓘(ℝ, Model k) Wa Wb)).self_of_nhds
      refine h1.symm.trans (hmp_br.trans ?_)
      have hd_eq : mlieBracket 𝓘(ℝ, Model k)
          (VectorField.mpullback 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm Wa)
          (VectorField.mpullback 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm Wb) y =
          mlieBracket 𝓘(ℝ, Model k) (fun y' => dch y' (Wa (ch.symm y')))
            (fun y' => dch y' (Wb (ch.symm y'))) y :=
        Filter.EventuallyEq.mlieBracket_vectorField_eq (hmp Wa) (hmp Wb)
      refine hd_eq.trans ?_
      have hml := VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := Model k) (V := fun y' => dch y' (Wa (ch.symm y')))
        (W := fun y' => dch y' (Wb (ch.symm y'))) (s := Set.univ)
      exact (congr_fun hml y).trans (by simp only [VectorField.lieBracketWithin, fderivWithin_univ]; rfl)
    exact hbr.symm
  refine ⟨Φ, Ψ, V, splitCLM, unsplit, hVopen, hzV, ((hV_sm z₀ hzV).contDiffAt (hVopen.mem_nhds hzV)).continuousAt,
    hΨ0.trans (hsplitCLM (x₀, y₀)).symm, hV_tgt, hV_inv,
    fun r => by rw [hsplitCLM]; exact hunsplit_split r,
    fun a => by
      rw [hsplitCLM]; refine PiLp.ext fun r => ?_
      simp only [splitL, ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.zero_apply]
      by_cases hr : r.1 < 4 - k
      · rw [dif_pos hr]; simp only [Fin.ext_iff]
      · rw [dif_neg hr]; simp only [Fin.ext_iff]; exact (if_neg (by omega)).symm,
    fun b => by
      rw [hsplitCLM]; refine PiLp.ext fun r => ?_
      simp only [splitL, ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.zero_apply]
      by_cases hr : r.1 < 4 - k
      · rw [dif_pos hr]; simp only [Fin.ext_iff]; exact (if_neg (by omega)).symm
      · rw [dif_neg hr]; simp only [Fin.ext_iff]
        by_cases hrb : r.1 - (4 - k) = b.1
        · rw [if_pos hrb, if_pos (by omega)]
        · rw [if_neg hrb, if_neg (by omega)],
    fun z hz => hdΦ_inj (Ψ z) (hV_tgt z hz),
    push_ex,
    fun {W} hW => (hliftN_sm hW).congr (fun w _ => hsplitCLM _),
    fun u₁ u₂ W₁ W₂ {w} hw => by
      rw [hsplitCLM, hsplitCLM]; exact push_inner u₁ u₂ W₁ W₂ hw,
    fun h1 h2 h3 h4 h5 h6 => push_lie h1 h2 h3 h4 h5 h6,
    fun ua ub Wa Wb hWa hWb w hw => by
      have hfn : ∀ (u : Model (4 - k)) (Wc : VField k N),
          (fun v : Model 4 => splitCLM (u, mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch
            (ch.symm (unsplit v).2) (Wc (ch.symm (unsplit v).2)))) =
          (fun v : Model 4 => splitL (u, dch (unsplit v).2 (Wc (ch.symm (unsplit v).2)))) :=
        fun u Wc => funext fun v => hsplitCLM _
      rw [hfn ub Wb, hfn ua Wa, hsplitCLM, hsplitCLM, hsplitCLM]
      exact hlie_rel ua ub Wa Wb hWa hWb w hw,
    hΦ_sm, hV_sm, hdΨ_dΦ,
    hch_inj, hch_right⟩

theorem gBilin_eq_of_forall_basis {z : Model 4} (a b : Model 4)
    {L : Model 4 →L[ℝ] Model 4} (hLinj : Function.Injective L)
    (h : ∀ i : Fin 4, gBilin z a (L (stdE i)) = gBilin z b (L (stdE i))) :
    a = b := by
  let diff : Model 4 := a - b
  have horth : ∀ i : Fin 4, gBilin z diff (L (stdE i)) = 0 := fun i => by
    dsimp only [diff]
    rw [sub_eq_add_neg, gBilin_add_left, gBilin_neg_left, h i, add_neg_cancel]
  rcases LinearMap.injective_iff_surjective.mp hLinj diff with ⟨u, hu⟩
  have hu_exp : u = ∑ i : Fin 4, u.ofLp i • stdE i := PiLp.ext fun r => by
    simp only [ofLp_sum4, ofLp_smul4, stdE_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hself : gBilin z diff diff = 0 := by
    have hd_exp : diff = ∑ i : Fin 4, u.ofLp i • L (stdE i) := by
      rw [← hu]; conv_lhs => rw [hu_exp]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => L.map_smul _ _
    conv_lhs => arg 2; rw [hd_exp]
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, smul_eq_mul, horth i, mul_zero]
  have hle : c0Sol ^ 2 * ‖diff‖ ^ 2 ≤ 0 := (gBilin_lower z diff).trans_eq hself
  have hc2 : 0 < c0Sol ^ 2 := sq_pos_of_pos c0Sol_spec.1
  have hsq0 : ‖diff‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg ‖diff‖)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

theorem exists_product_push_cov (k : ℕ) (hk : k ≤ 4)
    (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (Model k) N] [IsManifold 𝓘(ℝ, Model k) ∞ N]
    [RiemannianBundle (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model k) ∞ (Model k) (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    (covN : Connection k N) (hcovN_sm : covN.ContMDiffCovariantDerivative ∞)
    (hLCN : IsLeviCivita covN) (alpha : ℝ)
    (hEin : IsEinstein k N covN alpha)
    (p : Model (4 - k) × N → Sol4)
    (hp_sm : ContMDiff (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model 4) ∞ p)
    (hp_iso : ∀ (x : Model (4 - k)) (q : N)
        (u₁ u₂ : Model (4 - k)) (w₁ w₂ : TangentSpace 𝓘(ℝ, Model k) q),
      inner ℝ
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₁ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₁)
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₂ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₂) =
        inner ℝ u₁ u₂ + inner ℝ w₁ w₂)
    (x₀ : Model (4 - k)) (q₀ : N) :
    ∃ (pushF : Model (4 - k) → VField k N → Model 4 → Model 4),
      (∀ (u : Model (4 - k)) (W : VField k N), IsSmoothField W →
        ∃ X : VField 4 Sol4, IsSmoothField X ∧
          ∀ᶠ z in 𝓝 (p (x₀, q₀)).vec, (X ⟨z⟩ : Model 4) = pushF u W z) ∧
      (∀ (u₁ u₂ : Model (4 - k)) (W₁ W₂ : VField k N),
        gBilin (p (x₀, q₀)).vec (pushF u₁ W₁ (p (x₀, q₀)).vec) (pushF u₂ W₂ (p (x₀, q₀)).vec) =
          inner ℝ u₁ u₂ + inner ℝ (W₁ q₀) (W₂ q₀)) ∧
      (∀ (W₁ W₂ : VField k N),
        pushF 0 W₁ (p (x₀, q₀)).vec - pushF 0 W₂ (p (x₀, q₀)).vec =
          pushF 0 (fun q => W₁ q - W₂ q) (p (x₀, q₀)).vec) ∧
      (∀ {u₁ u₂ : Model (4 - k)} {W₁ W₂ : VField k N} {X₁ X₂ : VField 4 Sol4},
        IsSmoothField W₁ → IsSmoothField W₂ → IsSmoothField X₁ → IsSmoothField X₂ →
        (∀ᶠ z in 𝓝 (p (x₀, q₀)).vec, (X₁ ⟨z⟩ : Model 4) = pushF u₁ W₁ z) →
        (∀ᶠ z in 𝓝 (p (x₀, q₀)).vec, (X₂ ⟨z⟩ : Model 4) = pushF u₂ W₂ z) →
        ∀ᶠ z in 𝓝 (p (x₀, q₀)).vec, (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩) : Model 4) =
          pushF 0 (fun q => covN W₂ q (W₁ q)) z) ∧
      (∀ y ∈ (chartAt (Model k) q₀).target,
        Function.Injective (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀).symm y)) ∧
      (∀ y ∈ (chartAt (Model k) q₀).target,
        ∀ v : TangentSpace 𝓘(ℝ, Model k) ((chartAt (Model k) q₀).symm y),
        mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀).symm y
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (chartAt (Model k) q₀)
            ((chartAt (Model k) q₀).symm y) v) = v) := by
  let z₀ : Model 4 := (p (x₀, q₀)).vec
  let ch := chartAt (Model k) q₀
  let y₀ : Model k := ch q₀
  have hq0_src : q₀ ∈ ch.source := mem_chart_source (Model k) q₀
  let dch : ∀ y : Model k, TangentSpace 𝓘(ℝ, Model k) (ch.symm y) →L[ℝ] Model k :=
    fun y => mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
  obtain ⟨Φ, Ψ, V, splitCLM, unsplit, hVopen, hzV, hΨ_ca, hΨ0, hV_tgt, hV_inv, hunsplit_split,
    hspE, hspN, hdΦ_injV, push_ex, hliftN_sm, push_inner, push_lie, hlie_rel, hΦ_sm, hV_sm, hdΨ_dΦ,
    hch_inj, hch_right⟩ :=
    exists_product_push_raw k hk N covN hcovN_sm hLCN alpha hEin p hp_sm hp_iso x₀ q₀
  let splitL : Model (4 - k) × Model k → Model 4 := splitCLM
  have hsplitCLM : ∀ r, splitCLM r = splitL r := fun _ => rfl
  let w₀ : Model 4 := splitL (x₀, y₀)
  let liftE : Fin (4 - k) → Model 4 → Model 4 := fun a _ => splitL (stdE a, 0)
  let liftN : VField k N → Model 4 → Model 4 :=
    fun W w => splitL (0, dch (unsplit w).2 (W (ch.symm (unsplit w).2)))
  let Wset : Set (Model 4) := {w | (unsplit w).2 ∈ ch.target}
  let unsplit2 : Model 4 →L[ℝ] Model k := (ContinuousLinearMap.snd ℝ (Model (4 - k)) (Model k)).comp unsplit
  have hW_open : IsOpen Wset := ch.open_target.preimage (continuous_snd.comp unsplit.continuous)
  have hdir_rel : ∀ (ua ub uc : Model (4 - k)) (Wa Wb Wc : VField k N) (Xa Xb Xc : VField 4 Sol4),
      IsSmoothField Wa → IsSmoothField Wb → IsSmoothField Wc →
      (∀ᶠ z in 𝓝 z₀, (Xa ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (splitL (ua, dch (unsplit (Ψ z)).2 (Wa (ch.symm (unsplit (Ψ z)).2))))) →
      (∀ᶠ z in 𝓝 z₀, (Xb ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (splitL (ub, dch (unsplit (Ψ z)).2 (Wb (ch.symm (unsplit (Ψ z)).2))))) →
      (∀ᶠ z in 𝓝 z₀, (Xc ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (splitL (uc, dch (unsplit (Ψ z)).2 (Wc (ch.symm (unsplit (Ψ z)).2))))) →
      ∀ᶠ z in 𝓝 z₀,
        dirDeriv (fun x : Sol4 => inner ℝ (Xb x) (Xc x)) Xa ⟨z⟩ =
          dirDeriv (fun q : N => inner ℝ (Wb q) (Wc q)) Wa (ch.symm (unsplit (Ψ z)).2) := by
    intro ua ub uc Wa Wb Wc Xa Xb Xc hWa hWb hWc ha hb hc
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hVopen.mem_nhds hzV) (Filter.inter_mem ha (Filter.inter_mem hb hc)))
    filter_upwards [hUopen.mem_nhds hzU] with z hz
    rcases hUsub hz with ⟨hzVm, haz, _, _⟩
    set y := (unsplit (Ψ z)).2; set q := ch.symm y
    have hy : y ∈ ch.target := hV_tgt z hzVm
    let fn : N → ℝ := fun q' => inner ℝ (Wb q') (Wc q')
    have hcs_d : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y :=
      ((contMDiffOn_chart_symm (x := q₀) y hy).contMDiffAt
        (ch.open_target.mem_nhds hy)).mdifferentiableAt infty_ne_zero
    have hcomp_d : DifferentiableAt ℝ (fun y' => fn (ch.symm y')) y := by
      let emb : Model k → Model 4 := fun y' => splitCLM (0, y')
      have hemb_d : DifferentiableAt ℝ emb y :=
        splitCLM.differentiableAt.comp y
          ((differentiableAt_const (0 : Model (4 - k))).prodMk differentiableAt_id)
      have hemb_w : emb y ∈ Wset := by
        change (unsplit (splitCLM (0, y))).2 ∈ ch.target
        rw [hsplitCLM, hunsplit_split]; exact hy
      have hw_nhd : Wset ∈ 𝓝 (emb y) := hW_open.mem_nhds hemb_w
      have hdΦ_w : DifferentiableAt ℝ (fderiv ℝ Φ) (emb y) :=
        (((hΦ_sm.contDiffAt hw_nhd).fderiv_right (m := (∞ : ℕ∞ω))
          infty_add_one_le).differentiableAt infty_ne_zero)
      have hΦ_d : DifferentiableAt ℝ Φ (emb y) :=
        ((hΦ_sm.contDiffAt hw_nhd).differentiableAt infty_ne_zero)
      have hvb : DifferentiableAt ℝ (fun y' => fderiv ℝ Φ (emb y') (liftN Wb (emb y'))) y :=
        (hdΦ_w.comp y hemb_d).clm_apply
          ((((hliftN_sm hWb).contDiffAt hw_nhd).differentiableAt infty_ne_zero).comp y hemb_d)
      have hvc : DifferentiableAt ℝ (fun y' => fderiv ℝ Φ (emb y') (liftN Wc (emb y'))) y :=
        (hdΦ_w.comp y hemb_d).clm_apply
          ((((hliftN_sm hWc).contDiffAt hw_nhd).differentiableAt infty_ne_zero).comp y hemb_d)
      have hsum_d : DifferentiableAt ℝ (fun y' : Model k =>
          gBilin (Φ (emb y')) (fderiv ℝ Φ (emb y') (liftN Wb (emb y')))
            (fderiv ℝ Φ (emb y') (liftN Wc (emb y')))) y := by
        simp only [gBilin_apply]
        refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (((gMat_smooth i j).differentiable infty_ne_zero _).comp y (hΦ_d.comp y hemb_d)).mul
            ((((EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ).differentiableAt.comp y hvb)).mul
             (((EuclideanSpace.proj j : Model 4 →L[ℝ] ℝ).differentiableAt.comp y hvc)))
      refine hsum_d.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ch.open_target.mem_nhds hy) fun y' hy' => ?_)
      have hyw : emb y' ∈ Wset := by
        change (unsplit (splitCLM (0, y'))).2 ∈ ch.target
        rw [hsplitCLM, hunsplit_split]; exact hy'
      have hpi := push_inner 0 0 Wb Wc hyw
      have hu2 : (unsplit (emb y')).2 = y' := by
        dsimp only [emb]; rw [hsplitCLM, hunsplit_split]
      have hpi' : inner ℝ (Wb (ch.symm (unsplit (emb y')).2)) (Wc (ch.symm (unsplit (emb y')).2)) =
          gBilin (Φ (emb y')) (fderiv ℝ Φ (emb y') (liftN Wb (emb y')))
            (fderiv ℝ Φ (emb y') (liftN Wc (emb y'))) := by
        have h0 := hpi.symm; rw [inner_zero_left, zero_add] at h0; exact h0
      dsimp only [fn]; rwa [hu2] at hpi'
    have hfn_d : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, ℝ) fn q := by
      have hqs : q ∈ ch.source := ch.map_target hy
      have hch_d : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q :=
        ((contMDiffOn_chart (x := q₀) q hqs).contMDiffAt
          (ch.open_source.mem_nhds hqs)).mdifferentiableAt infty_ne_zero
      have hcd : MDifferentiableAt 𝓘(ℝ, Model k) 𝓘(ℝ, ℝ) (fun y' => fn (ch.symm y')) (ch q) := by
        rw [ch.right_inv hy]; exact hcomp_d.mdifferentiableAt
      exact (hcd.comp q hch_d).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ch.open_source.mem_nhds hqs) fun q' hq' => by
          simp [Function.comp, ch.left_inv hq'])
    have hev_f : (fun x : Sol4 => inner ℝ (Xb x) (Xc x)) =ᶠ[𝓝 ⟨z⟩]
        fun x : Sol4 => inner ℝ ub uc + fn (ch.symm (unsplit2 (Ψ x.vec))) := by
      filter_upwards [sol4Homeo.continuous.continuousAt.preimage_mem_nhds
        (hUopen.mem_nhds hz)] with x hx
      rcases hUsub hx with ⟨hxV, _, hbx, hcx⟩
      rw [sol4_inner_eq]
      have hbx' : (Xb x : Model 4) = fderiv ℝ Φ (Ψ x.vec)
          (splitL (ub, dch (unsplit (Ψ x.vec)).2 (Wb (ch.symm (unsplit (Ψ x.vec)).2)))) := hbx
      have hcx' : (Xc x : Model 4) = fderiv ℝ Φ (Ψ x.vec)
          (splitL (uc, dch (unsplit (Ψ x.vec)).2 (Wc (ch.symm (unsplit (Ψ x.vec)).2)))) := hcx
      change gBilin x.vec (Xb x : Model 4) (Xc x : Model 4) = _
      rw [hbx', hcx']
      conv_lhs => arg 1; arg 1; rw [← hV_inv x.vec hxV]
      exact push_inner ub uc Wb Wc (hV_tgt x.vec hxV)
    have hΨd : DifferentiableAt ℝ Ψ z := ((hV_sm z hzVm).contDiffAt (hVopen.mem_nhds hzVm)).differentiableAt infty_ne_zero
    have htot_d : HasFDerivAt (fun z' : Model 4 => inner ℝ ub uc + fn (ch.symm (unsplit2 (Ψ z'))))
        ((fderiv ℝ (fun y' => fn (ch.symm y')) y).comp (unsplit2.comp (fderiv ℝ Ψ z))) z := by
      exact (hcomp_d.hasFDerivAt.comp z
        (unsplit2.hasFDerivAt.comp z hΨd.hasFDerivAt)).const_add (inner ℝ ub uc)
    have hd1 : dirDeriv (fun x : Sol4 => inner ℝ (Xb x) (Xc x)) Xa ⟨z⟩ =
        dirDeriv (fun x : Sol4 => inner ℝ ub uc + fn (ch.symm (unsplit2 (Ψ x.vec)))) Xa ⟨z⟩ := by
      let zpt : Sol4 := ⟨z⟩
      exact congr_arg (fun L : TangentSpace 𝓘(ℝ, Model 4) zpt →L[ℝ] ℝ => L (Xa zpt))
        (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓘(ℝ, ℝ)) hev_f)
    rw [hd1, sol4_dirDeriv_eq htot_d.differentiableAt Xa, htot_d.fderiv, haz]
    simp only [ContinuousLinearMap.comp_apply, hdΨ_dΦ z hzVm,
      show unsplit2 (splitL (ua, dch y (Wa q))) = dch y (Wa q) from
        congr_arg Prod.snd (hunsplit_split _)]
    have hmc := mfderiv_comp y hfn_d hcs_d
    rw [mfderiv_eq_fderiv] at hmc
    have happ := congr_arg (fun L => L (dch y (Wa q))) hmc
    have hu2a : unsplit2 (splitL (ua, dch (unsplit (Ψ z)).2 (Wa (ch.symm (unsplit (Ψ z)).2)))) =
        dch y (Wa q) := congr_arg Prod.snd (hunsplit_split _)
    rw [hu2a]
    refine happ.trans ?_
    simp only [ContinuousLinearMap.comp_apply, dirDeriv]
    exact congrArg (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, ℝ) fn q) (hch_right y hy (Wa q))
  have hzeroN_sm : IsSmoothField (0 : VField k N) := fun q => by
    let trq := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q
    exact (contMDiffAt_section q).mpr ((contMDiffAt_const (c := (0 : Model k))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (trq.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q))
        fun q' hq' => show (trq ⟨q', 0⟩).2 = 0 from (trq.linear ℝ hq').map_zero))
  have hcoordN_ex : ∀ b : Fin k, ∃ Z : VField k N, IsSmoothField Z ∧
      ∀ᶠ y in 𝓝 y₀, dch y (Z (ch.symm y)) = stdE b :=
    exists_chart_coord_field (k := k) (N := N) q₀ hch_inj hch_right
  choose ZN hZN_sm hZN_ev using hcoordN_ex
  have hUE_ex : ∀ a : Fin (4 - k), ∃ X : VField 4 Sol4, IsSmoothField X ∧
      ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (splitL (stdE a, 0)) := fun a =>
    push_ex (liftE a) contDiffOn_const
  choose UE hUE_sm hUE_ev using hUE_ex
  have hUN_ex : ∀ b : Fin k, ∃ X : VField 4 Sol4, IsSmoothField X ∧
      ∀ᶠ z in 𝓝 z₀, (X ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (liftN (ZN b) (Ψ z)) := fun b =>
    push_ex (liftN (ZN b)) (hliftN_sm (hZN_sm b))
  choose UN hUN_sm hUN_ev using hUN_ex
  have push_cov : ∀ {u₁ u₂ : Model (4 - k)} {W₁ W₂ : VField k N} {X₁ X₂ : VField 4 Sol4},
      IsSmoothField W₁ → IsSmoothField W₂ → IsSmoothField X₁ → IsSmoothField X₂ →
      (∀ᶠ z in 𝓝 z₀, (X₁ ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (splitL (u₁, dch (unsplit (Ψ z)).2 (W₁ (ch.symm (unsplit (Ψ z)).2))))) →
      (∀ᶠ z in 𝓝 z₀, (X₂ ⟨z⟩ : Model 4) =
        fderiv ℝ Φ (Ψ z) (splitL (u₂, dch (unsplit (Ψ z)).2 (W₂ (ch.symm (unsplit (Ψ z)).2))))) →
      ∀ᶠ z in 𝓝 z₀, (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩) : Model 4) =
        fderiv ℝ Φ (Ψ z) (liftN (fun q => covN W₂ q (W₁ q)) (Ψ z)) := by
    intro u₁ u₂ W₁ W₂ X₁ X₂ hW1 hW2 hX1 hX2 he1 he2
    let G₁ : Model 4 → Model 4 := fun w => splitL (u₁, dch (unsplit w).2 (W₁ (ch.symm (unsplit w).2)))
    let G₂ : Model 4 → Model 4 := fun w => splitL (u₂, dch (unsplit w).2 (W₂ (ch.symm (unsplit w).2)))
    have hG_sm : ∀ (u : Model (4 - k)) {W : VField k N}, IsSmoothField W →
        ContDiffOn ℝ ∞ (fun w => splitL (u, dch (unsplit w).2 (W (ch.symm (unsplit w).2)))) Wset :=
      fun u {W} hW => ((contDiffOn_const (c := splitCLM (u, 0))).add (hliftN_sm hW)).congr fun w _ =>
        ((splitCLM.map_add _ _).symm.trans (congrArg splitCLM (Prod.ext (add_zero u) (zero_add _)))).symm
    -- Test against a fixed local frame: `push (liftE a)` for `a : Fin (4 - k)` and `push (liftN (coordN b))` for `b : Fin k`!
    -- Build smooth vector fields `coordN b` on `N` with `dch y (coordN b (ch.symm y)) = stdE b` near `y₀`!
    -- Generic Koszul equality against ANY `(u₃, W₃, X₃)`!
    have hkosz : ∀ (u₃ : Model (4 - k)) (W₃ : VField k N) (X₃ : VField 4 Sol4),
        IsSmoothField W₃ → IsSmoothField X₃ →
        (∀ᶠ z in 𝓝 z₀, (X₃ ⟨z⟩ : Model 4) =
          fderiv ℝ Φ (Ψ z) (splitL (u₃, dch (unsplit (Ψ z)).2 (W₃ (ch.symm (unsplit (Ψ z)).2))))) →
        ∀ᶠ z in 𝓝 z₀,
          gBilin z (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩) : Model 4) (X₃ ⟨z⟩ : Model 4) =
            gBilin z (fderiv ℝ Φ (Ψ z) (liftN (fun q => covN W₂ q (W₁ q)) (Ψ z)))
              (X₃ ⟨z⟩ : Model 4) := by
      intro u₃ W₃ X₃ hW3 hX3 he3
      let G₃ : Model 4 → Model 4 := fun w =>
        splitL (u₃, dch (unsplit w).2 (W₃ (ch.symm (unsplit w).2)))
      have hL12 := push_lie (hG_sm u₁ hW1) (hG_sm u₂ hW2) hX1 hX2 he1 he2
      have hL23 := push_lie (hG_sm u₂ hW2) (hG_sm u₃ hW3) hX2 hX3 he2 he3
      have hL31 := push_lie (hG_sm u₃ hW3) (hG_sm u₁ hW1) hX3 hX1 he3 he1
      have hD1 := hdir_rel u₁ u₂ u₃ W₁ W₂ W₃ X₁ X₂ X₃ hW1 hW2 hW3 he1 he2 he3
      have hD2 := hdir_rel u₂ u₃ u₁ W₂ W₃ W₁ X₂ X₃ X₁ hW2 hW3 hW1 he2 he3 he1
      have hD3 := hdir_rel u₃ u₁ u₂ W₃ W₁ W₂ X₃ X₁ X₂ hW3 hW1 hW2 he3 he1 he2
      have hE123 := he1.and (he2.and he3)
      have hL123 := hL12.and (hL23.and hL31)
      have hD123 := hD1.and (hD2.and hD3)
      exact (Filter.Eventually.and (hVopen.mem_nhds hzV) (hE123.and (hL123.and hD123))).mono fun z h_all => by
        rcases h_all with ⟨hzVm, ⟨hx1, hx2, hx3⟩, ⟨hl12, hl23, hl31⟩, ⟨hd1, hd2, hd3⟩⟩
        have hw : Ψ z ∈ Wset := hV_tgt z hzVm
        let q : N := ch.symm (unsplit (Ψ z)).2
        have hkM := koszul_formula solCov_isLeviCivita ⟨z⟩ hX1 hX2 hX3
        have hkN := koszul_formula hLCN q hW1 hW2 hW3
        have hpi0 : ∀ (u : Model (4 - k)) (A B : VField k N) (X : VField 4 Sol4),
            (X ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (splitL (u, dch (unsplit (Ψ z)).2 (B q))) →
            gBilin z (fderiv ℝ Φ (Ψ z) (liftN A (Ψ z))) (X ⟨z⟩ : Model 4) =
              inner ℝ (A q) (B q) := fun u A B X hXz =>
          have h1 : gBilin z (fderiv ℝ Φ (Ψ z) (liftN A (Ψ z))) (X ⟨z⟩ : Model 4) =
              gBilin (Φ (Ψ z)) (fderiv ℝ Φ (Ψ z) (liftN A (Ψ z)))
                (fderiv ℝ Φ (Ψ z) (splitL (u, dch (unsplit (Ψ z)).2 (B q)))) :=
            (congrArg (fun v => gBilin z (fderiv ℝ Φ (Ψ z) (liftN A (Ψ z))) v) hXz).trans
              (congrArg (fun y => gBilin y (fderiv ℝ Φ (Ψ z) (liftN A (Ψ z)))
                (fderiv ℝ Φ (Ψ z) (splitL (u, dch (unsplit (Ψ z)).2 (B q))))) (hV_inv z hzVm).symm)
          have h2 : inner ℝ (0 : Model (4 - k)) u + inner ℝ (A q) (B q) = inner ℝ (A q) (B q) :=
            (congrArg (· + inner ℝ (A q) (B q)) (inner_zero_left u)).trans (zero_add _)
          h1.trans ((push_inner 0 u A B hw).trans h2)
        have hbr_inn : ∀ (ua ub uc : Model (4 - k)) (Wa Wb Wc : VField k N)
            (Xa Xb Xc : VField 4 Sol4),
            IsSmoothField Wa → IsSmoothField Wb →
            (mlieBracket 𝓘(ℝ, Model 4) Xa Xb ⟨z⟩ : Model 4) =
              fderiv ℝ Φ (Ψ z)
                (fderiv ℝ (fun w => splitL (ub, dch (unsplit w).2 (Wb (ch.symm (unsplit w).2)))) (Ψ z)
                    (splitL (ua, dch (unsplit (Ψ z)).2 (Wa (ch.symm (unsplit (Ψ z)).2)))) -
                  fderiv ℝ (fun w => splitL (ua, dch (unsplit w).2 (Wa (ch.symm (unsplit w).2)))) (Ψ z)
                    (splitL (ub, dch (unsplit (Ψ z)).2 (Wb (ch.symm (unsplit (Ψ z)).2))))) →
            (Xc ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (splitL (uc, dch (unsplit (Ψ z)).2 (Wc q))) →
            inner ℝ (mlieBracket 𝓘(ℝ, Model 4) Xa Xb ⟨z⟩) (Xc ⟨z⟩) =
              inner ℝ (mlieBracket 𝓘(ℝ, Model k) Wa Wb q) (Wc q) :=
          fun ua ub uc Wa Wb Wc Xa Xb Xc hWa hWb hl hXc =>
            (sol4_inner_eq ⟨z⟩ (mlieBracket 𝓘(ℝ, Model 4) Xa Xb ⟨z⟩) (Xc ⟨z⟩)).trans
              ((congrArg (fun v => gBilin z v (Xc ⟨z⟩ : Model 4))
                (hl.trans (congrArg (fderiv ℝ Φ (Ψ z)) (hlie_rel ua ub Wa Wb hWa hWb (Ψ z) hw)))).trans
                (hpi0 uc (mlieBracket 𝓘(ℝ, Model k) Wa Wb) Wc Xc hXc))
        have hi12 := hbr_inn u₁ u₂ u₃ W₁ W₂ W₃ X₁ X₂ X₃ hW1 hW2 hl12 hx3
        have hi23 := hbr_inn u₂ u₃ u₁ W₂ W₃ W₁ X₂ X₃ X₁ hW2 hW3 hl23 hx1
        have hi31 := hbr_inn u₃ u₁ u₂ W₃ W₁ W₂ X₃ X₁ X₂ hW3 hW1 hl31 hx2
        have hrhs := hpi0 u₃ (fun q' => covN W₂ q' (W₁ q')) W₃ X₃ hx3
        have hkm0 := sol4_inner_eq ⟨z⟩ (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩)) (X₃ ⟨z⟩)
        have halg2 : ∀ (gL gR iL iR e1 e2 e3 d1 d2 d3 a1 a2 a3 b1 b2 b3 : ℝ),
            iL = gL → 2 * iL = e1 + e2 - e3 + a1 - a2 + a3 →
            2 * iR = d1 + d2 - d3 + b1 - b2 + b3 →
            e1 = d1 → e2 = d2 → e3 = d3 →
            a1 = b1 → a2 = b2 → a3 = b3 → gR = iR → gL = gR := by intros; linarith
        exact halg2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hkm0 hkM hkN hd1 hd2 hd3 hi12 hi23 hi31 hrhs
    have hkE : ∀ a : Fin (4 - k), ∀ᶠ z in 𝓝 z₀,
        gBilin z (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩) : Model 4) (UE a ⟨z⟩ : Model 4) =
          gBilin z (fderiv ℝ Φ (Ψ z) (liftN (fun q => covN W₂ q (W₁ q)) (Ψ z)))
            (UE a ⟨z⟩ : Model 4) := fun a =>
      hkosz (stdE a) 0 (UE a) hzeroN_sm (hUE_sm a)
        ((hUE_ev a).mono fun z hz => by
          have hz0 : dch (unsplit (Ψ z)).2 (0 : TangentSpace 𝓘(ℝ, Model k) (ch.symm (unsplit (Ψ z)).2)) = 0 :=
            ContinuousLinearMap.map_zero _
          exact hz.trans (congrArg (fun v => fderiv ℝ Φ (Ψ z) (splitL (stdE a, v))) hz0.symm))
    have hkN : ∀ b : Fin k, ∀ᶠ z in 𝓝 z₀,
        gBilin z (solCov X₂ ⟨z⟩ (X₁ ⟨z⟩) : Model 4) (UN b ⟨z⟩ : Model 4) =
          gBilin z (fderiv ℝ Φ (Ψ z) (liftN (fun q => covN W₂ q (W₁ q)) (Ψ z)))
            (UN b ⟨z⟩ : Model 4) := fun b =>
      hkosz 0 (ZN b) (UN b) (hZN_sm b) (hUN_sm b) (hUN_ev b)
    have hZN_z : ∀ b : Fin k, ∀ᶠ z in 𝓝 z₀,
        dch (unsplit (Ψ z)).2 (ZN b (ch.symm (unsplit (Ψ z)).2)) = stdE b := fun b =>
      ((continuous_snd.comp unsplit.continuous).continuousAt.comp hΨ_ca).eventually
        (by have heq : (((Prod.snd ∘ ⇑unsplit) ∘ Ψ) (p (x₀, q₀)).vec) = y₀ := by
              change (unsplit (Ψ z₀)).2 = y₀; rw [hΨ0, hunsplit_split]
            rw [heq]; exact hZN_ev b)
    filter_upwards [hVopen.mem_nhds hzV, Filter.eventually_all.mpr hUE_ev,
      Filter.eventually_all.mpr hUN_ev, Filter.eventually_all.mpr hkE,
      Filter.eventually_all.mpr hkN, Filter.eventually_all.mpr hZN_z]
      with z hzVm huE huN hke hkn hzn
    refine gBilin_eq_of_forall_basis (z := z) _ _ (hdΦ_injV z hzVm) fun i => ?_
    by_cases hi : i.1 < 4 - k
    · let a : Fin (4 - k) := ⟨i.1, hi⟩
      have hv : (UE a ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (stdE i) :=
        (huE a).trans (congrArg (fderiv ℝ Φ (Ψ z)) (hspE a))
      exact (congrArg (gBilin z _) hv.symm).trans ((hke a).trans (congrArg (gBilin z _) hv))
    · let b : Fin k := ⟨i.1 - (4 - k), by omega⟩
      have hsp : liftN (ZN b) (Ψ z) = stdE i :=
        (congrArg (fun v => splitL (0, v)) (hzn b)).trans
          ((hspN b).trans (congrArg stdE (Fin.ext (by dsimp [b]; omega))))
      have hv : (UN b ⟨z⟩ : Model 4) = fderiv ℝ Φ (Ψ z) (stdE i) :=
        (huN b).trans (congrArg (fderiv ℝ Φ (Ψ z)) hsp)
      exact (congrArg (gBilin z _) hv.symm).trans ((hkn b).trans (congrArg (gBilin z _) hv))
  refine ⟨fun u W z => fderiv ℝ Φ (Ψ z)
      (splitL (u, dch (unsplit (Ψ z)).2 (W (ch.symm (unsplit (Ψ z)).2)))),
    fun u W hW => push_ex (fun w => splitL (u, dch (unsplit w).2 (W (ch.symm (unsplit w).2))))
      (((contDiffOn_const (c := splitCLM (u, 0))).add (hliftN_sm hW)).congr fun w _ =>
        ((splitCLM.map_add _ _).symm.trans (congrArg splitCLM (Prod.ext (add_zero u) (zero_add _)))).symm),
    fun u₁ u₂ W₁ W₂ => by
      have h0 := push_inner u₁ u₂ W₁ W₂ (hV_tgt z₀ hzV)
      have hq_z0 : ch.symm (unsplit (Ψ z₀)).2 = q₀ := by
        rw [hΨ0, hunsplit_split]; exact ch.left_inv hq0_src
      exact (congrArg (fun y => gBilin y
        (fderiv ℝ Φ (Ψ z₀) (splitL (u₁, dch (unsplit (Ψ z₀)).2 (W₁ (ch.symm (unsplit (Ψ z₀)).2)))))
        (fderiv ℝ Φ (Ψ z₀) (splitL (u₂, dch (unsplit (Ψ z₀)).2 (W₂ (ch.symm (unsplit (Ψ z₀)).2))))))
        (hV_inv z₀ hzV).symm).trans (h0.trans (by rw [hq_z0])),
    fun W₁ W₂ => by
      rw [← map_sub]; congr 1
      simp only [← hsplitCLM, ← map_sub, Prod.mk_sub_mk, sub_self],
    fun hW1 hW2 hX1 hX2 he1 he2 => push_cov hW1 hW2 hX1 hX2 he1 he2,
    hch_inj, hch_right⟩

theorem scalCoord_eq_of_product_isometry (k : ℕ) (hk : k ≤ 4)
    (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (Model k) N] [IsManifold 𝓘(ℝ, Model k) ∞ N]
    [RiemannianBundle (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model k) ∞ (Model k) (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    (covN : Connection k N) (hcovN_sm : covN.ContMDiffCovariantDerivative ∞)
    (hLCN : IsLeviCivita covN) (alpha : ℝ)
    (hEin : IsEinstein k N covN alpha)
    (p : Model (4 - k) × N → Sol4)
    (hp_sm : ContMDiff (𝓘(ℝ, Model (4 - k)).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model 4) ∞ p)
    (hp_iso : ∀ (x : Model (4 - k)) (q : N)
        (u₁ u₂ : Model (4 - k)) (w₁ w₂ : TangentSpace 𝓘(ℝ, Model k) q),
      inner ℝ
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₁ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₁)
        (mfderiv 𝓘(ℝ, Model (4 - k)) 𝓘(ℝ, Model 4) (fun x' => p (x', q)) x u₂ +
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model 4) (fun q' => p (x, q')) q w₂) =
        inner ℝ u₁ u₂ + inner ℝ w₁ w₂)
    (x₀ : Model (4 - k)) (q₀ : N) :
    scalCoord (p (x₀, q₀)).vec = (k : ℝ) * alpha := by
  let z₀ : Model 4 := (p (x₀, q₀)).vec
  let ch := chartAt (Model k) q₀
  let y₀ : Model k := ch q₀
  have hq0_src : q₀ ∈ ch.source := mem_chart_source (Model k) q₀
  have hy0_tgt : y₀ ∈ ch.target := ch.map_source hq0_src
  let dch : ∀ y : Model k, TangentSpace 𝓘(ℝ, Model k) (ch.symm y) →L[ℝ] Model k :=
    fun y => mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch (ch.symm y)
  obtain ⟨pushF, pushF_ex, pushF_inn0, pushF_sub0, push_cov, hch_inj, hch_right⟩ :=
    exists_product_push_cov k hk N covN hcovN_sm hLCN alpha hEin p hp_sm hp_iso x₀ q₀
  -- Zero & linear combinations of smooth vector fields on `N` are smooth.
  have hzeroN_sm : IsSmoothField (0 : VField k N) := fun q => by
    let trq := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q
    exact (contMDiffAt_section q).mpr ((contMDiffAt_const (c := (0 : Model k))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (trq.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q))
        fun q' hq' => show (trq ⟨q', 0⟩).2 = 0 from (trq.linear ℝ hq').map_zero))
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Model k) q₀) := by
    change FiniteDimensional ℝ (Model k); infer_instance
  have hfinN : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model k) q₀) = k := by
    change Module.finrank ℝ (Model k) = k; simp
  let onbN : OrthonormalBasis (Fin k) ℝ (TangentSpace 𝓘(ℝ, Model k) q₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Model k) q₀)).reindex
      (Fintype.equivFinOfCardEq (by rw [hfinN, Fintype.card_fin]))
  -- Extend `onbN` smoothly via `exists_chart_coord_field`!
  choose ZN hZN_sm hZN_ev using exists_chart_coord_field (k := k) (N := N) q₀ hch_inj hch_right
  let coeffN : Fin k → Fin k → ℝ :=
    fun b c => (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q₀ (onbN b)).ofLp c
  let WN : Fin k → VField k N := fun b q => ∑ c : Fin k, coeffN b c • ZN c q
  have hWN_sm : ∀ b : Fin k, IsSmoothField (WN b) := fun b q => by
    let trq := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q
    have hsum : ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞
        (fun q' => ∑ c : Fin k, coeffN b c • (trq ⟨q', ZN c q'⟩).2) q := by
      have hrec : ∀ s : Finset (Fin k), ContMDiffAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞
          (fun q' => ∑ c ∈ s, coeffN b c • (trq ⟨q', ZN c q'⟩).2) q := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using (contMDiffAt_const (c := (0 : Model k)))
        | @insert c s hc ih =>
          exact (((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := coeffN b c)).smul
            ((contMDiffAt_section q).mp (hZN_sm c q))).add ih).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q' => Finset.sum_insert hc)
      exact hrec Finset.univ
    exact (contMDiffAt_section q).mpr (hsum.congr_of_eventuallyEq
      (Filter.eventually_of_mem (trq.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q)) fun q' hq' => by
          have hl : ∀ v, (trq ⟨q', v⟩).2 = trq.linearMapAt ℝ q' v :=
            fun v => (congr_fun (trq.coe_linearMapAt_of_mem (R := ℝ) hq') v).symm
          change (trq ⟨q', ∑ c : Fin k, coeffN b c • ZN c q'⟩).2 = _
          rw [hl, map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, ← hl]))
  have hWN_0 : ∀ b : Fin k, WN b q₀ = onbN b := fun b => by
    have hZ0 : ∀ c : Fin k, dch y₀ (ZN c (ch.symm y₀)) = stdE c := fun c => (hZN_ev c).self_of_nhds
    have hgen : ∀ (q : N) (e : ch.symm y₀ = q) (u v : TangentSpace 𝓘(ℝ, Model k) q),
        (∀ c : Fin k, (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q u).ofLp c =
          (mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q v).ofLp c) →
        (∀ w : TangentSpace 𝓘(ℝ, Model k) (ch.symm y₀),
          mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch.symm y₀ (dch y₀ w) = w) →
        u = v := by
      rintro _ rfl u v hcoord hri
      have heq : dch y₀ u = dch y₀ v := PiLp.ext hcoord
      exact (hri u).symm.trans ((congrArg _ heq).trans (hri v))
    refine hgen q₀ (ch.left_inv hq0_src) (WN b q₀) (onbN b) (fun r => ?_) (hch_right y₀ hy0_tgt)
    have hZc : ∀ c : Fin k, mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q₀ (ZN c q₀) = stdE c :=
      fun c => (show ∀ (q : N), ch.symm y₀ = q → dch y₀ (ZN c (ch.symm y₀)) = stdE c →
        mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q (ZN c q) = stdE c by
        rintro _ rfl h; exact h) q₀ (ch.left_inv hq0_src) (hZ0 c)
    let L0 := mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ch q₀
    have hmap : L0 (WN b q₀) = ∑ c : Fin k, coeffN b c • stdE c := by
      have hm : ∀ s : Finset (Fin k),
          L0 (∑ c ∈ s, coeffN b c • ZN c q₀) = ∑ c ∈ s, coeffN b c • stdE c := fun s => by
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          exact L0.map_zero
        | @insert c s hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc]
          exact (L0.map_add _ _).trans
            (congrArg₂ (· + ·) ((L0.map_smul _ _).trans (congrArg (coeffN b c • ·) (hZc c))) ih)
      exact hm Finset.univ
    have hof : (∑ c : Fin k, coeffN b c • stdE c).ofLp r = coeffN b r := by
      have hsum_of : ∀ s : Finset (Fin k),
          (∑ c ∈ s, coeffN b c • stdE c).ofLp r =
            ∑ c ∈ s, coeffN b c * (if r = c then (1 : ℝ) else 0) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; rfl
        | @insert c s hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc]
          have ha : (coeffN b c • stdE c + ∑ d ∈ s, coeffN b d • stdE d).ofLp r =
              coeffN b c * (stdE c).ofLp r + (∑ d ∈ s, coeffN b d • stdE d).ofLp r := rfl
          rw [ha, ih, stdE_apply]
      rw [hsum_of Finset.univ]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (congrArg (fun v : Model k => v.ofLp r) hmap).trans hof
  have hWN_on : Orthonormal ℝ (fun b => WN b q₀) := by simpa only [hWN_0] using onbN.orthonormal
  -- Build the 4 orthonormal fields `e i` on `Sol4`!
  let uE : Fin 4 → Model (4 - k) := fun i => if h : i.1 < 4 - k then stdE ⟨i.1, h⟩ else 0
  let wN : Fin 4 → VField k N := fun i =>
    if h : i.1 < 4 - k then 0 else WN ⟨i.1 - (4 - k), by omega⟩
  have hwN_sm : ∀ i : Fin 4, IsSmoothField (wN i) := fun i => by
    dsimp only [wN]; split_ifs with h
    · exact hzeroN_sm
    · exact hWN_sm _
  choose e he_sm he_ev using fun i => pushF_ex (uE i) (wN i) (hwN_sm i)
  have he_on : Orthonormal ℝ (fun i => e i ⟨z₀⟩) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [sol4_inner_eq, (he_ev i).self_of_nhds, (he_ev j).self_of_nhds,
      pushF_inn0 (uE i) (uE j) (wN i) (wN j)]
    by_cases hi : i.1 < 4 - k <;> by_cases hj : j.1 < 4 - k
    · simp only [uE, wN, dif_pos hi, dif_pos hj, Pi.zero_apply, inner_zero_left, add_zero]
      rw [PiLp.inner_apply]
      simp only [stdE_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Fin.ext_iff]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [uE, wN, dif_pos hi, dif_neg hj, Pi.zero_apply, inner_zero_left,
        inner_zero_right, add_zero, if_neg hij]
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [uE, wN, dif_neg hi, dif_pos hj, Pi.zero_apply, inner_zero_left,
        inner_zero_right, add_zero, if_neg hij]
    · simp only [uE, wN, dif_neg hi, dif_neg hj, inner_zero_left, zero_add,
        orthonormal_iff_ite.mp hWN_on, Fin.ext_iff]
      by_cases hij : i.1 = j.1
      · simp [hij]
      · have hne : i.1 - (4 - k) ≠ j.1 - (4 - k) := by omega
        simp [hij, hne]
  -- Smoothness of `covN V · (U ·)` and curvature pullback at `⟨z₀⟩`!
  have hcov_sm : ∀ (U V : VField k N), IsSmoothField U → IsSmoothField V →
      IsSmoothField (fun q => covN V q (U q)) := fun U V hU hV q => by
    let trq := trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q
    have hVon : ContMDiffOn 𝓘(ℝ, Model k) 𝓘(ℝ, Model k).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, Model k) N)) Set.univ :=
      fun x _ => (hV x).contMDiffWithinAt
    have hL := (contMDiffAt_hom_bundle _).mp
      ((hcovN_sm.contMDiff.contMDiff hVon q trivial).contMDiffAt Filter.univ_mem)
    have hUq := (contMDiffAt_section q).mp (hU q)
    exact (contMDiffAt_section q).mpr ((hL.2.clm_apply hUq).congr_of_eventuallyEq
      (Filter.eventually_of_mem (trq.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (Model k) (TangentSpace 𝓘(ℝ, Model k)) q)) fun q' hq' => by
          have hl : ∀ w, trq.continuousLinearMapAt ℝ q' w = (trq ⟨q', w⟩).2 := fun w =>
            congr_fun (trq.coe_linearMapAt_of_mem (R := ℝ) hq') w
          have hs : trq.symmL ℝ q' (trq ⟨q', U q'⟩).2 = U q' := by
            rw [← hl (U q')]; exact trq.symmL_continuousLinearMapAt hq' (U q')
          change (trq ⟨q', covN V q' (U q')⟩).2 =
            trq.continuousLinearMapAt ℝ q' (covN V q' (trq.symmL ℝ q' (trq ⟨q', U q'⟩).2))
          rw [hs, hl]))
  have hcurv_e : ∀ (a i : Fin 4),
      inner ℝ (curvature solCov (e a) (e i) (e i) ⟨z₀⟩) (e a ⟨z₀⟩) =
        inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀) := fun a i => by
    have hc_ii := push_cov (hwN_sm i) (hwN_sm i) (he_sm i) (he_sm i) (he_ev i) (he_ev i)
    have hc_ai := push_cov (hwN_sm a) (hwN_sm i) (he_sm a) (he_sm i) (he_ev a) (he_ev i)
    obtain ⟨Yii, hYii_sm, hYii_ev⟩ := pushF_ex 0 (fun q => covN (wN i) q (wN i q))
      (hcov_sm _ _ (hwN_sm i) (hwN_sm i))
    obtain ⟨Yai, hYai_sm, hYai_ev⟩ := pushF_ex 0 (fun q => covN (wN i) q (wN a q))
      (hcov_sm _ _ (hwN_sm a) (hwN_sm i))
    have h1 := (push_cov (hwN_sm a) (hcov_sm _ _ (hwN_sm i) (hwN_sm i))
      (he_sm a) hYii_sm (he_ev a) hYii_ev).self_of_nhds
    have h2 := (push_cov (hwN_sm i) (hcov_sm _ _ (hwN_sm a) (hwN_sm i))
      (he_sm i) hYai_sm (he_ev i) hYai_ev).self_of_nhds
    have hms2 : IsManifold 𝓘(ℝ, Model k) (minSmoothness ℝ 2) N :=
      IsManifold.of_le minSmooth2_le_infty
    have hms1 : IsManifold 𝓘(ℝ, Model k) ((∞ : WithTop ℕ∞) + 1) N :=
      IsManifold.of_le infty_add_one_le
    have hbr_sm : IsSmoothField (mlieBracket 𝓘(ℝ, Model k) (wN a) (wN i)) :=
      fun q => (hwN_sm a q).mlieBracket_vectorField (hwN_sm i q)
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact infty_add_one_le)
    obtain ⟨Ybr, hYbr_sm, hYbr_ev⟩ := pushF_ex 0 (mlieBracket 𝓘(ℝ, Model k) (wN a) (wN i)) hbr_sm
    have h3 := (push_cov hbr_sm (hwN_sm i) hYbr_sm (he_sm i) hYbr_ev (he_ev i)).self_of_nhds
    let zpt : Sol4 := ⟨z₀⟩
    have heq1 : (solCov (fun y => solCov (e i) y (e i y)) zpt (e a zpt) : Model 4) =
        (solCov Yii ⟨z₀⟩ (e a ⟨z₀⟩) : Model 4) :=
      congrArg (fun v : TangentSpace 𝓘(ℝ, Model 4) zpt => (v : Model 4))
        (solCov_congr_near rfl ((hc_ii.and hYii_ev).mono fun _ ⟨u, v⟩ => u.trans v.symm))
    have heq2 : (solCov (fun y => solCov (e i) y (e a y)) ⟨z₀⟩ (e i ⟨z₀⟩) : Model 4) =
        (solCov Yai ⟨z₀⟩ (e i ⟨z₀⟩) : Model 4) :=
      congrArg (fun v : TangentSpace 𝓘(ℝ, Model 4) zpt => (v : Model 4))
        (solCov_congr_near rfl ((hc_ai.and hYai_ev).mono fun _ ⟨u, v⟩ => u.trans v.symm))
    have hbr_eq : (mlieBracket 𝓘(ℝ, Model 4) (e a) (e i) ⟨z₀⟩ : Model 4) = (Ybr ⟨z₀⟩ : Model 4) := by
      have h3' := (push_cov (hwN_sm a) (hwN_sm i) (he_sm a) (he_sm i) (he_ev a) (he_ev i)).self_of_nhds
      have h4' := (push_cov (hwN_sm i) (hwN_sm a) (he_sm i) (he_sm a) (he_ev i) (he_ev a)).self_of_nhds
      have ht := solCov_isLeviCivita.2 zpt (e a) (e i) (he_sm a) (he_sm i)
      have ht' : (mlieBracket 𝓘(ℝ, Model 4) (e a) (e i) ⟨z₀⟩ : Model 4) =
          (solCov (e i) ⟨z₀⟩ (e a ⟨z₀⟩) : Model 4) - (solCov (e a) ⟨z₀⟩ (e i ⟨z₀⟩) : Model 4) :=
        (congrArg (fun v : TangentSpace 𝓘(ℝ, Model 4) zpt => (v : Model 4)) ht).symm
      have hsub1 := pushF_sub0 (fun q => covN (wN i) q (wN a q)) (fun q => covN (wN a) q (wN i q))
      have htf : (fun q => covN (wN i) q (wN a q) - covN (wN a) q (wN i q)) =
          mlieBracket 𝓘(ℝ, Model k) (wN a) (wN i) :=
        funext fun q => hLCN.2 q (wN a) (wN i) (hwN_sm a) (hwN_sm i)
      exact ht'.trans ((congrArg₂ (· - ·) h3' h4').trans
        (hsub1.trans ((congrArg (fun W => pushF 0 W z₀) htf).trans (hYbr_ev.self_of_nhds).symm)))
    have h3_eq : (solCov (e i) ⟨z₀⟩ (mlieBracket 𝓘(ℝ, Model 4) (e a) (e i) ⟨z₀⟩) : Model 4) =
        (solCov (e i) ⟨z₀⟩ (Ybr ⟨z₀⟩) : Model 4) :=
      congrArg (fun v : TangentSpace 𝓘(ℝ, Model 4) zpt => (solCov (e i) ⟨z₀⟩ v : Model 4)) hbr_eq
    have hcurv_val : (curvature solCov (e a) (e i) (e i) ⟨z₀⟩ : Model 4) =
        pushF 0 (curvature covN (wN a) (wN i) (wN i)) z₀ := by
      let W1 : VField k N := fun q => covN (fun r => covN (wN i) r (wN i r)) q (wN a q)
      let W2 : VField k N := fun q => covN (fun r => covN (wN i) r (wN a r)) q (wN i q)
      let W3 : VField k N := fun q => covN (wN i) q (mlieBracket 𝓘(ℝ, Model k) (wN a) (wN i) q)
      have hs12 : pushF 0 W1 z₀ - pushF 0 W2 z₀ = pushF 0 (fun q => W1 q - W2 q) z₀ :=
        pushF_sub0 W1 W2
      have hs123 : pushF 0 (fun q => W1 q - W2 q) z₀ - pushF 0 W3 z₀ =
          pushF 0 (curvature covN (wN a) (wN i) (wN i)) z₀ :=
        pushF_sub0 (fun q => W1 q - W2 q) W3
      exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (heq1.trans h1) (heq2.trans h2))
        (h3_eq.trans h3)).trans ((congrArg (· - pushF 0 W3 z₀) hs12).trans hs123)
    rw [sol4_inner_eq]
    change gBilin z₀ (curvature solCov (e a) (e i) (e i) ⟨z₀⟩ : Model 4) (e a ⟨z₀⟩ : Model 4) = _
    rw [hcurv_val, (he_ev a).self_of_nhds]
    exact (pushF_inn0 0 (uE a) (curvature covN (wN a) (wN i) (wN i)) (wN a)).trans
      (by rw [inner_zero_left, zero_add])
  -- Sum over `a` and `i` and use `IsEinstein k N covN alpha`!
  have hsc_eq := (sol4_ricci_scal_hess_eq ⟨z₀⟩ he_sm he_on (he_sm 0) (he_sm 0)).2.1
  rw [show scalCoord (p (x₀, q₀)).vec = scalCoord z₀ from rfl, ← hsc_eq]
  simp only [scalarCurvatureAt, ricciAt, hcurv_e]
  have hsum_a : ∀ i : Fin 4,
      (∑ a : Fin 4, inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀)) =
        if i.1 < 4 - k then 0 else alpha := fun i => by
    have hsplit : (∑ a : Fin 4, inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀)) =
        ricciAt covN WN (wN i) (wN i) q₀ := by
      unfold ricciAt
      have h0 : ∀ a : Fin 4, a.1 < 4 - k →
          inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀) = 0 := fun a ha => by
        have hw : wN a = 0 := dif_pos ha
        rw [hw]; exact inner_zero_right _
      have hflt : (∑ a : Fin 4, inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin 4 => ¬ a.1 < 4 - k),
            inner ℝ (curvature covN (wN a) (wN i) (wN i) q₀) (wN a q₀) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha =>
          h0 a (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha; exact ha)).symm
      rw [hflt]; symm
      refine Finset.sum_bij (fun (b : Fin k) _ => (⟨4 - k + b.1, by have := b.2; omega⟩ : Fin 4))
        (fun b _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun b₁ _ b₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have ha2 := a.2
          exact ⟨⟨a.1 - (4 - k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun b _ => by
          have hnb : ¬ (4 - k + b.1 < 4 - k) := by omega
          have hwa : wN ⟨4 - k + b.1, by have := b.2; omega⟩ = WN b := by
            dsimp only [wN]; rw [dif_neg hnb]; congr 1; ext; dsimp; omega
          rw [hwa])
    rw [hsplit, hEin q₀ WN hWN_sm hWN_on (wN i) (wN i) (hwN_sm i) (hwN_sm i)]
    by_cases hi : i.1 < 4 - k
    · simp only [hi, ↓reduceIte, wN, dif_pos hi, Pi.zero_apply, inner_zero_left, mul_zero]
    · simp only [hi, ↓reduceIte, wN, dif_neg hi, orthonormal_iff_ite.mp hWN_on, mul_one]
  simp only [hsum_a, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hv3 : ((3 : Fin 4)).1 = 3 := rfl
  rw [hv3]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with h | h | h | h | h <;>
    (rw [h]; norm_num; try ring)

/-- `(Sol4, g, solF, -1)` is NOT a rigid gradient Schouten soliton! -/
theorem sol4_not_rigid : ¬ IsRigidGradientSchoutenSoliton 4 Sol4 solF (-1) := by
  rintro ⟨k, hk, N, mN, _, scN, chN, manN, rbN, srbN, _, covN, hcovN_sm, hLCN, hEin,
    p, _, _, hcov_p, hp_sm, hp_iso, _⟩
  letI := mN; have := scN; letI := chN; have := manN; letI := rbN; have := srbN
  have : Nonempty N := inferInstance
  have hsurj : Function.Surjective p := isCoveringMap_surjective hcov_p
  obtain ⟨⟨x₁, q₁⟩, h1⟩ := hsurj ⟨0⟩
  obtain ⟨⟨x₂, q₂⟩, h2⟩ := hsurj ⟨(2 : ℝ) • stdE 0⟩
  have hs1 := scalCoord_eq_of_product_isometry k hk N covN hcovN_sm hLCN _ hEin p hp_sm hp_iso x₁ q₁
  have hs2 := scalCoord_eq_of_product_isometry k hk N covN hcovN_sm hLCN _ hEin p hp_sm hp_iso x₂ q₂
  rw [h1] at hs1; rw [h2] at hs2
  exact sol4_scalCoord_nonconst (hs1.trans hs2.symm)

end SchoutenSoliton513659

/-- There exists a complete connected non-rigid gradient Schouten soliton of dimension `n ≥ 4`. -/
theorem OMA.solution : type_of% @OMA.S_mo_513659.main := by
  exact ⟨4, SchoutenSoliton513659.Sol4, SchoutenSoliton513659.instMetricSol4,
    SchoutenSoliton513659.instCompleteSol4, SchoutenSoliton513659.instConnectedSol4,
    SchoutenSoliton513659.instSecondCountableSol4, SchoutenSoliton513659.instChartedSol4,
    SchoutenSoliton513659.instManifoldSol4, SchoutenSoliton513659.instRiemBundleSol4,
    SchoutenSoliton513659.instSmoothRiemBundleSol4, SchoutenSoliton513659.instRiemManifoldSol4,
    SchoutenSoliton513659.solF, -1, by norm_num,
    SchoutenSoliton513659.sol4_isGradientSchoutenSoliton,
    SchoutenSoliton513659.sol4_not_rigid⟩
