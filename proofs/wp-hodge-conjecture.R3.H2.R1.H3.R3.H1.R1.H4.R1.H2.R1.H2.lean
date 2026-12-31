import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

-- Author: Xavier Butler (with AI research assistance).
-- Complete proof of wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1.H4.R1.H2.R1.H2:
-- Purity of rational cocycle readings of polynomially generated idempotents on Segre cubes
-- via Grassmannian deformation retraction, Weil Cech-de Rham representation, U(r+1) Haar
-- averaging, global smooth extension, and unitary phase invariance for pure (j, j) type.

noncomputable section
namespace HodgeChernWeilH2Aux
-- ==================== CW_Part1_IdemGr ====================

namespace CWPart1

open OMA.S_wp_hodge_conjecture Set Metric Filter
open scoped Classical BigOperators Topology ContDiff

-- Basic matrix/operator setup on L r = Fin (r + 1) → ℂ and E r = L r →L[ℂ] L r

abbrev LSpace (r : ℕ) := Fin (r + 1) → ℂ
abbrev ESpace (r : ℕ) := LSpace r →L[ℂ] LSpace r

def eVec {r : ℕ} (j : Fin (r + 1)) : LSpace r := Pi.single j (1 : ℂ)

def matEntry {r : ℕ} (a : ESpace r) (i j : Fin (r + 1)) : ℂ := a (eVec j) i

lemma apply_eq_sum_matEntry {r : ℕ} (a : ESpace r) (v : LSpace r) (i : Fin (r + 1)) :
    a v i = ∑ j : Fin (r + 1), matEntry a i j * v j := by
  have hv : v = ∑ j : Fin (r + 1), v j • eVec j := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hv, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, matEntry]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma ext_of_matEntry {r : ℕ} {a b : ESpace r}
    (h : ∀ i j, matEntry a i j = matEntry b i j) : a = b := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  rw [apply_eq_sum_matEntry, apply_eq_sum_matEntry]
  refine Finset.sum_congr rfl fun j _ => by rw [h i j]

lemma matEntry_zero {r : ℕ} (i j : Fin (r + 1)) : matEntry (0 : ESpace r) i j = 0 := rfl

lemma matEntry_one {r : ℕ} (i j : Fin (r + 1)) :
    matEntry (1 : ESpace r) i j = if i = j then 1 else 0 := by
  change (Pi.single j (1 : ℂ) : Fin (r + 1) → ℂ) i = _
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma matEntry_add {r : ℕ} (a b : ESpace r) (i j : Fin (r + 1)) :
    matEntry (a + b) i j = matEntry a i j + matEntry b i j := rfl

lemma matEntry_sub {r : ℕ} (a b : ESpace r) (i j : Fin (r + 1)) :
    matEntry (a - b) i j = matEntry a i j - matEntry b i j := rfl

lemma matEntry_neg {r : ℕ} (a : ESpace r) (i j : Fin (r + 1)) :
    matEntry (-a) i j = -matEntry a i j := rfl

lemma matEntry_smul_complex {r : ℕ} (c : ℂ) (a : ESpace r) (i j : Fin (r + 1)) :
    matEntry (c • a) i j = c * matEntry a i j := rfl

lemma matEntry_smul_real {r : ℕ} (c : ℝ) (a : ESpace r) (i j : Fin (r + 1)) :
    matEntry (c • a) i j = (c : ℂ) * matEntry a i j := by
  change (c : ℝ) • a (eVec j) i = _
  rw [Complex.real_smul]
  rfl

lemma matEntry_mul {r : ℕ} (a b : ESpace r) (i j : Fin (r + 1)) :
    matEntry (a * b) i j = ∑ k : Fin (r + 1), matEntry a i k * matEntry b k j := by
  change a (b (eVec j)) i = _
  rw [apply_eq_sum_matEntry]
  rfl

lemma clm_smul_mul {r : ℕ} (c : ℂ) (a b : ESpace r) : (c • a) * b = c • (a * b) :=
  ext_of_matEntry fun i j => by
    simp only [matEntry_mul, matEntry_smul_complex, Finset.mul_sum, mul_assoc]

lemma clm_mul_smul {r : ℕ} (c : ℂ) (a b : ESpace r) : a * (c • b) = c • (a * b) :=
  ext_of_matEntry fun i j => by
    simp only [matEntry_mul, matEntry_smul_complex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

lemma clm_rsmul_mul {r : ℕ} (c : ℝ) (a b : ESpace r) : (c • a) * b = c • (a * b) :=
  ext_of_matEntry fun i j => by
    simp only [matEntry_mul, matEntry_smul_real, Finset.mul_sum, mul_assoc]

lemma clm_mul_rsmul {r : ℕ} (c : ℝ) (a b : ESpace r) : a * (c • b) = c • (a * b) :=
  ext_of_matEntry fun i j => by
    simp only [matEntry_mul, matEntry_smul_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

def ofMat {r : ℕ} (M : Fin (r + 1) → Fin (r + 1) → ℂ) : ESpace r :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin (r + 1), (M i j) • ContinuousLinearMap.proj (R := ℂ) j

lemma matEntry_ofMat {r : ℕ} (M : Fin (r + 1) → Fin (r + 1) → ℂ) (i j : Fin (r + 1)) :
    matEntry (ofMat M) i j = M i j := by
  simp only [matEntry, ofMat, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, eVec]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have h0 : (Pi.single j (1 : ℂ) : Fin (r + 1) → ℂ) k = 0 :=
      Pi.single_eq_of_ne (M := fun _ => ℂ) hkj (1 : ℂ)
    rw [h0, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

def matEquiv (r : ℕ) : ESpace r ≃ₗ[ℝ] (Fin (r + 1) → Fin (r + 1) → ℂ) where
  toFun a i j := matEntry a i j
  invFun M := ofMat M
  map_add' _ _ := rfl
  map_smul' c a := by ext i j; exact matEntry_smul_real c a i j
  left_inv a := ext_of_matEntry fun i j => matEntry_ofMat _ i j
  right_inv M := by ext i j; exact matEntry_ofMat M i j

instance instFiniteDimensionalESpace (r : ℕ) : FiniteDimensional ℝ (ESpace r) :=
  (matEquiv r).symm.finiteDimensional

instance instProperSpaceESpace (r : ℕ) : ProperSpace (ESpace r) :=
  FiniteDimensional.proper ℝ (ESpace r)

-- Adjoint (conjugate transpose) on ESpace r

def adj {r : ℕ} (a : ESpace r) : ESpace r :=
  ofMat fun i j => star (matEntry a j i)

lemma matEntry_adj {r : ℕ} (a : ESpace r) (i j : Fin (r + 1)) :
    matEntry (adj a) i j = star (matEntry a j i) :=
  matEntry_ofMat _ i j

lemma adj_adj {r : ℕ} (a : ESpace r) : adj (adj a) = a :=
  ext_of_matEntry fun i j => by simp [matEntry_adj]

lemma adj_zero {r : ℕ} : adj (0 : ESpace r) = 0 :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_zero]

lemma adj_one {r : ℕ} : adj (1 : ESpace r) = 1 :=
  ext_of_matEntry fun i j => by
    rw [matEntry_adj, matEntry_one, matEntry_one]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']

lemma adj_add {r : ℕ} (a b : ESpace r) : adj (a + b) = adj a + adj b :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_add]

lemma adj_sub {r : ℕ} (a b : ESpace r) : adj (a - b) = adj a - adj b :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_sub]

lemma adj_neg {r : ℕ} (a : ESpace r) : adj (-a) = -adj a :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_neg]

lemma adj_smul_complex {r : ℕ} (c : ℂ) (a : ESpace r) : adj (c • a) = star c • adj a :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_smul_complex]

lemma adj_smul_real {r : ℕ} (c : ℝ) (a : ESpace r) : adj (c • a) = c • adj a :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, matEntry_smul_real]

lemma adj_mul {r : ℕ} (a b : ESpace r) : adj (a * b) = adj b * adj a :=
  ext_of_matEntry fun i j => by
    rw [matEntry_adj, matEntry_mul, matEntry_mul, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, matEntry_adj, matEntry_adj]

def adjCLM (r : ℕ) : ESpace r →L[ℝ] ESpace r :=
  LinearMap.toContinuousLinearMap
    { toFun := adj
      map_add' := adj_add
      map_smul' := adj_smul_real }

lemma adjCLM_apply {r : ℕ} (a : ESpace r) : adjCLM r a = adj a := rfl

lemma contDiff_adj {r : ℕ} : ContDiff ℝ ∞ (adj (r := r)) :=
  (adjCLM r).contDiff

lemma continuous_adj {r : ℕ} : Continuous (adj (r := r)) :=
  (adjCLM r).continuous

-- Complex helper: star z * z = (Complex.normSq z : ℂ)

lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, star_mul_self_eq_normSq]

lemma star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [star_mul_self_eq_normSq, Complex.ofReal_re]

lemma mul_star_self_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_star_self_eq_normSq, Complex.ofReal_re]

lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

lemma mul_star_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_one hz]

-- Inner product on LSpace r and Frobenius norm on ESpace r

def vecInner {r : ℕ} (v w : LSpace r) : ℂ :=
  ∑ i : Fin (r + 1), star (v i) * w i

lemma vecInner_self_re {r : ℕ} (v : LSpace r) :
    (vecInner v v).re = ∑ i : Fin (r + 1), Complex.normSq (v i) := by
  simp only [vecInner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => star_mul_self_re (v i)

lemma vecInner_self_re_nonneg {r : ℕ} (v : LSpace r) : 0 ≤ (vecInner v v).re := by
  rw [vecInner_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma vecInner_self_re_pos {r : ℕ} {v : LSpace r} (hv : v ≠ 0) : 0 < (vecInner v v).re := by
  rw [vecInner_self_re]
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall
    exact hv (funext fun i => by by_contra h; exact hall ⟨i, h⟩)
  rcases hex with ⟨i0, hi0⟩
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i0, Finset.mem_univ _, Complex.normSq_pos.mpr hi0⟩

lemma vecInner_adj {r : ℕ} (a : ESpace r) (v w : LSpace r) :
    vecInner (adj a v) w = vecInner v (a w) := by
  simp only [vecInner, apply_eq_sum_matEntry, matEntry_adj]
  simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def frobSqE {r : ℕ} (a : ESpace r) : ℝ :=
  ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), Complex.normSq (matEntry a i j)

def frobNormE {r : ℕ} (a : ESpace r) : ℝ := Real.sqrt (frobSqE a)

lemma frobSqE_nonneg {r : ℕ} (a : ESpace r) : 0 ≤ frobSqE a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma frobNormE_nonneg {r : ℕ} (a : ESpace r) : 0 ≤ frobNormE a := Real.sqrt_nonneg _

lemma frobNormE_sq {r : ℕ} (a : ESpace r) : frobNormE a ^ 2 = frobSqE a :=
  Real.sq_sqrt (frobSqE_nonneg a)

lemma frobSqE_adj {r : ℕ} (a : ESpace r) : frobSqE (adj a) = frobSqE a := by
  unfold frobSqE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matEntry_adj, Complex.star_def, Complex.normSq_conj]

lemma frobSqE_mul_le {r : ℕ} (a b : ESpace r) :
    frobSqE (a * b) ≤ frobSqE a * frobSqE b := by
  unfold frobSqE
  have hterm : ∀ i j : Fin (r + 1),
      Complex.normSq (matEntry (a * b) i j) ≤
        (∑ k : Fin (r + 1), Complex.normSq (matEntry a i k)) *
        (∑ k : Fin (r + 1), Complex.normSq (matEntry b k j)) := by
    intro i j
    rw [matEntry_mul, Complex.normSq_eq_norm_sq]
    calc ‖∑ k : Fin (r + 1), matEntry a i k * matEntry b k j‖ ^ 2
        ≤ (∑ k : Fin (r + 1), ‖matEntry a i k‖ * ‖matEntry b k j‖) ^ 2 := by
          have h1 : ‖∑ k : Fin (r + 1), matEntry a i k * matEntry b k j‖ ≤
              ∑ k : Fin (r + 1), ‖matEntry a i k‖ * ‖matEntry b k j‖ := by
            calc ‖∑ k, matEntry a i k * matEntry b k j‖
                ≤ ∑ k, ‖matEntry a i k * matEntry b k j‖ := norm_sum_le _ _
              _ = ∑ k, ‖matEntry a i k‖ * ‖matEntry b k j‖ := by simp
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k : Fin (r + 1), ‖matEntry a i k‖ ^ 2) *
          (∑ k : Fin (r + 1), ‖matEntry b k j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ k, Complex.normSq (matEntry a i k)) * (∑ k, Complex.normSq (matEntry b k j)) := by
          simp_rw [Complex.normSq_eq_norm_sq]
  calc ∑ i, ∑ j, Complex.normSq (matEntry (a * b) i j)
      ≤ ∑ i, ∑ j, (∑ k, Complex.normSq (matEntry a i k)) * (∑ k, Complex.normSq (matEntry b k j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i, ∑ k, Complex.normSq (matEntry a i k)) * (∑ j, ∑ k, Complex.normSq (matEntry b k j)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i, ∑ k, Complex.normSq (matEntry a i k)) * (∑ k, ∑ j, Complex.normSq (matEntry b k j)) := by
        congr 1; exact Finset.sum_comm

lemma frobNormE_mul_le {r : ℕ} (a b : ESpace r) :
    frobNormE (a * b) ≤ frobNormE a * frobNormE b := by
  rw [frobNormE, frobNormE, frobNormE, ← Real.sqrt_mul (frobSqE_nonneg a)]
  exact Real.sqrt_le_sqrt (frobSqE_mul_le a b)

lemma norm_le_frobNormE {r : ℕ} (a : ESpace r) :
    ‖a‖ ≤ ((r + 1 : ℕ) : ℝ) * frobNormE a := by
  have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * frobNormE a :=
    mul_nonneg (Nat.cast_nonneg _) (frobNormE_nonneg a)
  refine ContinuousLinearMap.opNorm_le_bound a hnn fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hnn (norm_nonneg v))]
  intro i
  rw [apply_eq_sum_matEntry]
  have hterm : ∀ j : Fin (r + 1), ‖matEntry a i j * v j‖ ≤ frobNormE a * ‖v‖ := fun j => by
    rw [norm_mul]
    have h1 : ‖matEntry a i j‖ ≤ frobNormE a := by
      have hsq : ‖matEntry a i j‖ ^ 2 ≤ frobSqE a := by
        rw [← Complex.normSq_eq_norm_sq]
        have hrow : Complex.normSq (matEntry a i j) ≤ ∑ k, Complex.normSq (matEntry a i k) :=
          Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        exact hrow.trans (Finset.single_le_sum
          (fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
      exact le_of_sq_le_sq (by rwa [frobNormE_sq]) (frobNormE_nonneg a)
    exact mul_le_mul h1 (norm_le_pi_norm v j) (norm_nonneg _) (frobNormE_nonneg a)
  calc ‖∑ j : Fin (r + 1), matEntry a i j * v j‖
      ≤ ∑ j : Fin (r + 1), ‖matEntry a i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (r + 1), (frobNormE a * ‖v‖) := Finset.sum_le_sum fun j _ => hterm j
    _ = ((r + 1 : ℕ) : ℝ) * frobNormE a * ‖v‖ := by simp [mul_assoc]

lemma frobNormE_le_norm {r : ℕ} (a : ESpace r) :
    frobNormE a ≤ ((r + 1 : ℕ) : ℝ) * ‖a‖ := by
  have hsq : frobSqE a ≤ (((r + 1 : ℕ) : ℝ) * ‖a‖) ^ 2 := by
    have hterm : ∀ i j : Fin (r + 1), Complex.normSq (matEntry a i j) ≤ ‖a‖ ^ 2 := fun i j => by
      rw [Complex.normSq_eq_norm_sq]
      have h1 : ‖matEntry a i j‖ ≤ ‖a‖ := by
        calc ‖a (eVec j) i‖ ≤ ‖a (eVec j)‖ := norm_le_pi_norm _ i
          _ ≤ ‖a‖ * ‖eVec j‖ := a.le_opNorm _
          _ ≤ ‖a‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro k
              change ‖(Pi.single j (1 : ℂ) : Fin (r + 1) → ℂ) k‖ ≤ 1
              by_cases h : k = j
              · subst h; simp
              · simp [Pi.single_eq_of_ne h]
          _ = ‖a‖ := mul_one _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc frobSqE a ≤ ∑ _i : Fin (r + 1), ∑ _j : Fin (r + 1), ‖a‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (((r + 1 : ℕ) : ℝ) * ‖a‖) ^ 2 := by simp; ring
  exact le_of_sq_le_sq (by rwa [frobNormE_sq]) (by positivity)

lemma continuous_matEntry {r : ℕ} (i j : Fin (r + 1)) :
    Continuous (fun a : ESpace r => matEntry a i j) :=
  (continuous_apply i).comp ((ContinuousLinearMap.apply ℂ (LSpace r) (eVec j)).continuous)

lemma continuous_frobSqE {r : ℕ} : Continuous (frobSqE (r := r)) := by
  unfold frobSqE
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp (continuous_matEntry i j)

lemma continuous_frobNormE {r : ℕ} : Continuous (frobNormE (r := r)) :=
  Real.continuous_sqrt.comp continuous_frobSqE

-- Part 1.1: Idempotents Idem, Grassmannian Gr, and algebraic retraction p

def Idem (r : ℕ) : Set (ESpace r) := {a : ESpace r | a * a = a}

def Gr (r : ℕ) : Set (ESpace r) := {a : ESpace r | a * a = a ∧ adj a = a}

lemma gr_subset_idem (r : ℕ) : Gr r ⊆ Idem r := fun _ h => h.1

def orthoS {r : ℕ} (a : ESpace r) : ESpace r := a + adj a - 1

def orthoProj {r : ℕ} (a : ESpace r) : ESpace r :=
  a * Ring.inverse (orthoS a)

lemma orthoS_sq_of_idem {r : ℕ} {a : ESpace r} (ha : a ∈ Idem r) :
    orthoS a * orthoS a = 1 + (a - adj a) * adj (a - adj a) := by
  have ha2 : a * a = a := ha
  have hadj2 : adj a * adj a = adj a := by rw [← adj_mul, ha2]
  have h1 : adj (a - adj a) = adj a - a := by rw [adj_sub, adj_adj]
  rw [orthoS, h1]
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, ha2, hadj2]
  abel

lemma isUnit_orthoS_of_idem {r : ℕ} {a : ESpace r} (ha : a ∈ Idem r) :
    IsUnit (orthoS a) := by
  have hinj : Function.Injective (orthoS a).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have h0 : (orthoS a * orthoS a) v = 0 := by
      change orthoS a (orthoS a v) = 0
      have hv' : orthoS a v = 0 := hv
      rw [hv', map_zero]
    have hsq := orthoS_sq_of_idem ha
    have hv1 : vecInner v ((orthoS a * orthoS a) v) = 0 := by
      rw [h0]; simp [vecInner]
    rw [hsq] at hv1
    have hre : (vecInner v ((1 + (a - adj a) * adj (a - adj a)) v)).re =
        (vecInner v v).re + (vecInner (adj (a - adj a) v) (adj (a - adj a) v)).re := by
      have hadd : (1 + (a - adj a) * adj (a - adj a)) v =
          v + (a - adj a) (adj (a - adj a) v) := rfl
      rw [hadd]
      have hlin : vecInner v (v + (a - adj a) (adj (a - adj a) v)) =
          vecInner v v + vecInner v ((a - adj a) (adj (a - adj a) v)) := by
        simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hlin, ← vecInner_adj, Complex.add_re]
    have hpos : 0 < (vecInner v v).re := vecInner_self_re_pos hne
    have hnn : 0 ≤ (vecInner (adj (a - adj a) v) (adj (a - adj a) v)).re :=
      vecInner_self_re_nonneg _
    have hz : (vecInner v ((1 + (a - adj a) * adj (a - adj a)) v)).re = 0 := by
      rw [hv1]; simp
    linarith
  have hsurj : Function.Surjective (orthoS a).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : LSpace r ≃ₗ[ℂ] LSpace r := LinearEquiv.ofBijective (orthoS a).toLinearMap ⟨hinj, hsurj⟩
  let invCLM : ESpace r := e.symm.toLinearMap.toContinuousLinearMap
  have hL : invCLM * orthoS a = 1 := by
    apply ContinuousLinearMap.ext; intro v; exact e.symm_apply_apply v
  have hR : orthoS a * invCLM = 1 := by
    apply ContinuousLinearMap.ext; intro v; exact e.apply_symm_apply v
  exact ⟨⟨orthoS a, invCLM, hR, hL⟩, rfl⟩

lemma adj_ringInverse {r : ℕ} {b : ESpace r} (hb : IsUnit b) :
    adj (Ring.inverse b) = Ring.inverse (adj b) := by
  rcases hb with ⟨u, rfl⟩
  have hL : adj ((u⁻¹ : (ESpace r)ˣ) : ESpace r) * adj (u : ESpace r) = 1 := by
    rw [← adj_mul, Units.mul_inv, adj_one]
  have hR : adj (u : ESpace r) * adj ((u⁻¹ : (ESpace r)ˣ) : ESpace r) = 1 := by
    rw [← adj_mul, Units.inv_mul, adj_one]
  let v : (ESpace r)ˣ := ⟨adj (u : ESpace r), adj ((u⁻¹ : (ESpace r)ˣ) : ESpace r), hR, hL⟩
  have hv : (v : ESpace r) = adj (u : ESpace r) := rfl
  rw [← hv, Ring.inverse_unit, Ring.inverse_unit]
  rfl

lemma orthoProj_props {r : ℕ} {a : ESpace r} (ha : a ∈ Idem r) :
    orthoProj a ∈ Gr r ∧ orthoProj a * a = a ∧ a * orthoProj a = orthoProj a := by
  have hu := isUnit_orthoS_of_idem ha
  have hadjS : adj (orthoS a) = orthoS a := by
    simp only [orthoS, adj_sub, adj_add, adj_adj, adj_one]
    abel
  have hcomm : adj a * orthoS a = orthoS a * a := by
    have ha2 : a * a = a := ha
    have hadj2 : adj a * adj a = adj a := by rw [← adj_mul, ha2]
    simp only [orthoS, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, ha2, hadj2]
    abel
  have hinv_comm : Ring.inverse (orthoS a) * adj a = a * Ring.inverse (orthoS a) := by
    have h1 := congrArg (fun x => Ring.inverse (orthoS a) * x * Ring.inverse (orthoS a)) hcomm
    simp only [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at h1
    rw [← mul_assoc (Ring.inverse (orthoS a)) (orthoS a), Ring.inverse_mul_cancel _ hu, one_mul] at h1
    exact h1
  have hadjP : adj (orthoProj a) = orthoProj a := by
    rw [orthoProj, adj_mul, adj_ringInverse hu, hadjS, hinv_comm]
  have hPa : orthoProj a * a = a := by
    have h1 : adj a * a = orthoS a * a := by
      have ha2 : a * a = a := ha
      simp only [orthoS, sub_mul, add_mul, one_mul, ha2]
      abel
    rw [orthoProj, ← hinv_comm, mul_assoc, h1, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have haP : a * orthoProj a = orthoProj a := by
    rw [orthoProj, ← mul_assoc, ha]
  have hP2 : orthoProj a * orthoProj a = orthoProj a := by
    calc orthoProj a * orthoProj a
        = orthoProj a * (a * Ring.inverse (orthoS a)) := rfl
      _ = (orthoProj a * a) * Ring.inverse (orthoS a) := (mul_assoc _ _ _).symm
      _ = a * Ring.inverse (orthoS a) := by rw [hPa]
      _ = orthoProj a := rfl
  exact ⟨⟨hP2, hadjP⟩, hPa, haP⟩

lemma orthoProj_eq_self_of_gr {r : ℕ} {a : ESpace r} (ha : a ∈ Gr r) :
    orthoProj a = a := by
  have hS2 : orthoS a * orthoS a = 1 := by
    rw [orthoS_sq_of_idem ha.1, ha.2, sub_self, zero_mul, add_zero]
  have hinv : Ring.inverse (orthoS a) = orthoS a := by
    let u : (ESpace r)ˣ := ⟨orthoS a, orthoS a, hS2, hS2⟩
    change Ring.inverse (u : ESpace r) = orthoS a
    rw [Ring.inverse_unit]
    rfl
  rw [orthoProj, hinv, orthoS, ha.2]
  have ha2 : a * a = a := ha.1
  simp only [mul_sub, mul_add, mul_one, ha2]
  abel

lemma orthoProj_line_mem_idem {r : ℕ} {a : ESpace r} (ha : a ∈ Idem r) (t : ℝ) :
    (1 - t) • a + t • orthoProj a ∈ Idem r := by
  obtain ⟨⟨hP2, _⟩, hPa, haP⟩ := orthoProj_props ha
  have ha2 : a * a = a := ha
  change ((1 - t) • a + t • orthoProj a) * ((1 - t) • a + t • orthoProj a) =
    (1 - t) • a + t • orthoProj a
  rw [add_mul, mul_add, mul_add]
  simp only [clm_rsmul_mul, clm_mul_rsmul, smul_smul, ha2, hP2, hPa, haP]
  ext v i
  simp only [add_apply, smul_apply, Pi.add_apply,
    Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

lemma contDiffAt_orthoProj_of_idem {r : ℕ} {a : ESpace r} (ha : a ∈ Idem r) :
    ContDiffAt ℝ ∞ (orthoProj (r := r)) a := by
  have hS_cd : ContDiff ℝ ∞ (orthoS (r := r)) :=
    (contDiff_id.add contDiff_adj).sub contDiff_const
  rcases isUnit_orthoS_of_idem ha with ⟨u, hu⟩
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (orthoS a) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact contDiffAt_id.mul (hinv.comp a hS_cd.contDiffAt)

-- Part 1.2: Compactness of Gr r and continuous U(r+1)-equivariant tubular retraction R_tub

lemma isClosed_gr (r : ℕ) : IsClosed (Gr r) := by
  have h1 : IsClosed {a : ESpace r | a * a = a} :=
    isClosed_eq (continuous_id.mul continuous_id) continuous_id
  have h2 : IsClosed {a : ESpace r | adj a = a} :=
    isClosed_eq continuous_adj continuous_id
  exact h1.inter h2

lemma frobSqE_eq_trace_of_gr {r : ℕ} {a : ESpace r} (ha : a ∈ Gr r) :
    frobSqE a ≤ (r + 1 : ℝ) := by
  have hdiag : ∀ i : Fin (r + 1), ∑ j : Fin (r + 1), Complex.normSq (matEntry a i j) = (matEntry a i i).re := by
    intro i
    have hmul := congrArg (fun x => matEntry x i i) ha.1
    rw [matEntry_mul] at hmul
    have hre := congrArg Complex.re hmul
    rw [Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadj := congrArg (fun x => matEntry x j i) ha.2
    rw [matEntry_adj] at hadj
    rw [← hadj, mul_star_self_re]
  have hle1 : ∀ i : Fin (r + 1), (matEntry a i i).re ≤ 1 := by
    intro i
    have h1 : (matEntry a i i).re ^ 2 ≤ Complex.normSq (matEntry a i i) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (matEntry a i i).im]
    have h2 : Complex.normSq (matEntry a i i) ≤ (matEntry a i i).re := by
      rw [← hdiag i]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    nlinarith
  unfold frobSqE
  calc ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), Complex.normSq (matEntry a i j)
      = ∑ i : Fin (r + 1), (matEntry a i i).re := Finset.sum_congr rfl fun i _ => hdiag i
    _ ≤ ∑ _i : Fin (r + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hle1 i
    _ = (r + 1 : ℝ) := by simp

lemma isCompact_gr (r : ℕ) : IsCompact (Gr r) := by
  have hsub : Gr r ⊆ closedBall (0 : ESpace r) (((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℝ)) := by
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖a‖ ≤ ((r + 1 : ℕ) : ℝ) * frobNormE a := norm_le_frobNormE a
      _ ≤ ((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (frobSqE_eq_trace_of_gr ha)) (by positivity)
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_gr r) hsub

-- Polynomial iteration P ↦ 3 P^2 - 2 P^3 giving a continuous U(r+1)-equivariant tubular retraction onto Gr r

def hermPart {r : ℕ} (a : ESpace r) : ESpace r := (1 / 2 : ℝ) • (a + adj a)

lemma adj_hermPart {r : ℕ} (a : ESpace r) : adj (hermPart a) = hermPart a := by
  simp only [hermPart, adj_smul_real, adj_add, adj_adj, add_comm]

lemma hermPart_eq_self_of_gr {r : ℕ} {a : ESpace r} (ha : a ∈ Gr r) : hermPart a = a := by
  rw [hermPart, ha.2]
  ext v i
  simp only [smul_apply, add_apply, Pi.smul_apply,
    Pi.add_apply, Complex.real_smul]
  push_cast
  ring

lemma continuous_hermPart {r : ℕ} : Continuous (hermPart (r := r)) := by
  unfold hermPart
  exact (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add continuous_adj)

def newtonStep {r : ℕ} (a : ESpace r) : ESpace r :=
  (3 : ℝ) • (a * a) - (2 : ℝ) • (a * a * a)

lemma continuous_newtonStep {r : ℕ} : Continuous (newtonStep (r := r)) := by
  unfold newtonStep
  have h2 : Continuous (fun a : ESpace r => a * a) := continuous_id.mul continuous_id
  have h3 : Continuous (fun a : ESpace r => a * a * a) := h2.mul continuous_id
  exact ((continuous_const (y := (3 : ℝ))).smul h2).sub ((continuous_const (y := (2 : ℝ))).smul h3)

lemma adj_newtonStep {r : ℕ} {a : ESpace r} (ha : adj a = a) :
    adj (newtonStep a) = newtonStep a := by
  simp only [newtonStep, adj_sub, adj_smul_real, adj_mul, ha, mul_assoc]

lemma newtonStep_eq_self_of_idem {r : ℕ} {a : ESpace r} (ha : a * a = a) :
    newtonStep a = a := by
  rw [newtonStep, ha, ha]
  ext v i
  simp only [sub_apply, smul_apply, Pi.sub_apply,
    Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

lemma newtonStep_err {r : ℕ} (a : ESpace r) :
    newtonStep a * newtonStep a - newtonStep a =
      (a * a - a) * (a * a - a) * ((4 : ℝ) • (a * a - a) - (3 : ℝ) • (1 : ESpace r)) := by
  simp only [newtonStep, mul_sub, sub_mul, clm_rsmul_mul, clm_mul_rsmul, smul_smul, mul_one,
    mul_assoc]
  ext w k
  simp only [sub_apply, smul_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

lemma newtonStep_sub_self {r : ℕ} (a : ESpace r) :
    newtonStep a - a = -(((2 : ℝ) • a - 1) * (a * a - a)) := by
  simp only [newtonStep, mul_sub, sub_mul, clm_rsmul_mul, one_mul, mul_assoc]
  ext v i
  simp only [sub_apply, neg_apply, smul_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

lemma frobSqE_one {r : ℕ} : frobSqE (1 : ESpace r) = (r + 1 : ℝ) := by
  unfold frobSqE
  have hrow : ∀ i : Fin (r + 1), ∑ j : Fin (r + 1), Complex.normSq (matEntry (1 : ESpace r) i j) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [matEntry_one]
    · intro j _ hji; simp [matEntry_one, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hrow]

lemma frobNormE_one {r : ℕ} : frobNormE (1 : ESpace r) = Real.sqrt (r + 1 : ℝ) := by
  rw [frobNormE, frobSqE_one]

lemma frobNormE_one_le {r : ℕ} : frobNormE (1 : ESpace r) ≤ (r + 1 : ℝ) := by
  rw [frobNormE_one]
  have h1 : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  calc Real.sqrt (r + 1 : ℝ) ≤ Real.sqrt ((r + 1 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = (r + 1 : ℝ) := Real.sqrt_sq (by positivity)

lemma frobNormE_add_le {r : ℕ} (a b : ESpace r) :
    frobNormE (a + b) ≤ frobNormE a + frobNormE b := by
  have hsq : frobSqE (a + b) ≤ (frobNormE a + frobNormE b) ^ 2 := by
    have hinner : ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ‖matEntry a i j‖ * ‖matEntry b i j‖ ≤ frobNormE a * frobNormE b := by
      have hcs : (∑ p : Fin (r + 1) × Fin (r + 1), ‖matEntry a p.1 p.2‖ * ‖matEntry b p.1 p.2‖) ^ 2 ≤
          (∑ p : Fin (r + 1) × Fin (r + 1), ‖matEntry a p.1 p.2‖ ^ 2) *
          (∑ p : Fin (r + 1) × Fin (r + 1), ‖matEntry b p.1 p.2‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
      have ha_eq : (∑ i, ∑ j, ‖matEntry a i j‖ ^ 2) = frobSqE a := by
        unfold frobSqE; simp_rw [Complex.normSq_eq_norm_sq]
      have hb_eq : (∑ i, ∑ j, ‖matEntry b i j‖ ^ 2) = frobSqE b := by
        unfold frobSqE; simp_rw [Complex.normSq_eq_norm_sq]
      rw [ha_eq, hb_eq, ← frobNormE_sq a, ← frobNormE_sq b, ← mul_pow] at hcs
      exact le_of_sq_le_sq hcs (mul_nonneg (frobNormE_nonneg a) (frobNormE_nonneg b))
    have htri : frobSqE (a + b) ≤ frobSqE a + 2 * (∑ i, ∑ j, ‖matEntry a i j‖ * ‖matEntry b i j‖) + frobSqE b := by
      unfold frobSqE
      simp_rw [matEntry_add, Complex.normSq_eq_norm_sq]
      have hpt : ∀ i j : Fin (r + 1),
          ‖matEntry a i j + matEntry b i j‖ ^ 2 ≤
            ‖matEntry a i j‖ ^ 2 + 2 * (‖matEntry a i j‖ * ‖matEntry b i j‖) + ‖matEntry b i j‖ ^ 2 := by
        intro i j
        have h1 := norm_add_le (matEntry a i j) (matEntry b i j)
        nlinarith [norm_nonneg (matEntry a i j), norm_nonneg (matEntry b i j),
          norm_nonneg (matEntry a i j + matEntry b i j)]
      calc ∑ i, ∑ j, ‖matEntry a i j + matEntry b i j‖ ^ 2
          ≤ ∑ i, ∑ j, (‖matEntry a i j‖ ^ 2 + 2 * (‖matEntry a i j‖ * ‖matEntry b i j‖) + ‖matEntry b i j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = (∑ i, ∑ j, ‖matEntry a i j‖ ^ 2) +
            2 * (∑ i, ∑ j, ‖matEntry a i j‖ * ‖matEntry b i j‖) +
            (∑ i, ∑ j, ‖matEntry b i j‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    nlinarith [frobNormE_sq a, frobNormE_sq b]
  exact le_of_sq_le_sq (by rwa [frobNormE_sq]) (add_nonneg (frobNormE_nonneg a) (frobNormE_nonneg b))

lemma frobNormE_neg {r : ℕ} (a : ESpace r) : frobNormE (-a) = frobNormE a := by
  unfold frobNormE frobSqE
  simp_rw [matEntry_neg, Complex.normSq_neg]

lemma frobNormE_sub_le {r : ℕ} (a b : ESpace r) :
    frobNormE (a - b) ≤ frobNormE a + frobNormE b := by
  rw [sub_eq_add_neg]
  exact (frobNormE_add_le a (-b)).trans (by rw [frobNormE_neg])

lemma frobNormE_smul_real {r : ℕ} (c : ℝ) (a : ESpace r) :
    frobNormE (c • a) = |c| * frobNormE a := by
  have hsq : frobSqE (c • a) = c ^ 2 * frobSqE a := by
    unfold frobSqE
    simp_rw [matEntry_smul_real, map_mul, Complex.normSq_ofReal, ← sq, ← Finset.mul_sum]
  rw [frobNormE, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, frobNormE]

def O_tub (r : ℕ) : Set (ESpace r) :=
  {a : ESpace r | frobNormE (hermPart a * hermPart a - hermPart a) < 1 / (32 * ((r + 3 : ℕ) : ℝ)) ∧
    frobNormE (hermPart a) < (r + 2 : ℝ)}

lemma isOpen_O_tub (r : ℕ) : IsOpen (O_tub r) := by
  have hc1 : Continuous (fun a : ESpace r => frobNormE (hermPart a * hermPart a - hermPart a)) :=
    continuous_frobNormE.comp ((continuous_hermPart.mul continuous_hermPart).sub continuous_hermPart)
  have hc2 : Continuous (fun a : ESpace r => frobNormE (hermPart a)) :=
    continuous_frobNormE.comp continuous_hermPart
  exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)

lemma gr_subset_O_tub (r : ℕ) : Gr r ⊆ O_tub r := by
  intro a ha
  rw [O_tub, Set.mem_ofPred_eq, hermPart_eq_self_of_gr ha, ha.1, sub_self]
  refine ⟨?_, ?_⟩
  · have h0 : frobNormE (0 : ESpace r) = 0 := by
      unfold frobNormE frobSqE; simp [matEntry_zero]
    rw [h0]
    positivity
  · have h1 : frobNormE a ≤ Real.sqrt (r + 1 : ℝ) := Real.sqrt_le_sqrt (frobSqE_eq_trace_of_gr ha)
    have h2 : Real.sqrt (r + 1 : ℝ) ≤ (r + 1 : ℝ) := by
      have : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
      calc Real.sqrt (r + 1 : ℝ) ≤ Real.sqrt ((r + 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (r + 1 : ℝ) := Real.sqrt_sq (by positivity)
    linarith

def newtonIter (r : ℕ) (m : ℕ) (a : ESpace r) : ESpace r :=
  newtonStep^[m] (hermPart a)

lemma newtonIter_succ (r m : ℕ) (a : ESpace r) :
    newtonIter r (m + 1) a = newtonStep (newtonIter r m a) :=
  Function.iterate_succ_apply' _ _ _

lemma continuous_newtonIter (r m : ℕ) : Continuous (newtonIter r m) := by
  unfold newtonIter
  exact (continuous_newtonStep.iterate m).comp continuous_hermPart

lemma adj_newtonIter {r : ℕ} (m : ℕ) (a : ESpace r) :
    adj (newtonIter r m a) = newtonIter r m a := by
  induction m with
  | zero => exact adj_hermPart a
  | succ m ih =>
    rw [newtonIter_succ]
    exact adj_newtonStep ih

lemma newtonIter_eq_self_of_gr {r : ℕ} (m : ℕ) {a : ESpace r} (ha : a ∈ Gr r) :
    newtonIter r m a = a := by
  induction m with
  | zero => exact hermPart_eq_self_of_gr ha
  | succ m ih =>
    rw [newtonIter_succ, ih]
    exact newtonStep_eq_self_of_idem ha.1

lemma newtonIter_err_bound {r : ℕ} {a : ESpace r} (ha : a ∈ O_tub r) :
    ∀ m : ℕ, frobNormE (newtonIter r m a * newtonIter r m a - newtonIter r m a) ≤
      (1 / 2 : ℝ) ^ m * (1 / (32 * ((r + 3 : ℕ) : ℝ)))
  | 0 => by simpa [newtonIter] using le_of_lt ha.1
  | m + 1 => by
    have ih := newtonIter_err_bound ha m
    set x := newtonIter r m a
    set e := x * x - x
    have he_le : frobNormE e ≤ 1 / (32 * ((r + 3 : ℕ) : ℝ)) := by
      have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc frobNormE e ≤ (1 / 2 : ℝ) ^ m * (1 / (32 * ((r + 3 : ℕ) : ℝ))) := ih
        _ ≤ 1 * (1 / (32 * ((r + 3 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 1 / (32 * ((r + 3 : ℕ) : ℝ)) := one_mul _
    have h43 : frobNormE ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r)) ≤ 4 * ((r + 3 : ℕ) : ℝ) := by
      have h1 := frobNormE_sub_le ((4 : ℝ) • e) ((3 : ℝ) • (1 : ESpace r))
      rw [frobNormE_smul_real, frobNormE_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
      have he4 : 4 * frobNormE e ≤ 1 := by
        have hpos : (0 : ℝ) < 32 * ((r + 3 : ℕ) : ℝ) := by positivity
        have h2 : 32 * ((r + 3 : ℕ) : ℝ) * frobNormE e ≤ 1 := by
          have := mul_le_mul_of_nonneg_left he_le (le_of_lt hpos)
          rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
        have hr3 : (3 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [frobNormE_nonneg e]
      have h31 : 3 * frobNormE (1 : ESpace r) ≤ 3 * ((r + 1 : ℕ) : ℝ) := by
        have := frobNormE_one_le (r := r)
        push_cast; linarith
      push_cast at h31 ⊢
      linarith
    have hstep : newtonIter r (m + 1) a * newtonIter r (m + 1) a - newtonIter r (m + 1) a =
        e * e * ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r)) := by
      rw [newtonIter_succ]
      exact newtonStep_err x
    rw [hstep]
    have hmul1 : frobNormE (e * e * ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r))) ≤
        frobNormE e * frobNormE e * (4 * ((r + 3 : ℕ) : ℝ)) := by
      calc frobNormE (e * e * ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r)))
          ≤ frobNormE (e * e) * frobNormE ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r)) := frobNormE_mul_le _ _
        _ ≤ (frobNormE e * frobNormE e) * (4 * ((r + 3 : ℕ) : ℝ)) :=
            mul_le_mul (frobNormE_mul_le e e) h43 (frobNormE_nonneg _)
              (mul_nonneg (frobNormE_nonneg e) (frobNormE_nonneg e))
    have hfac : frobNormE e * (4 * ((r + 3 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have h2 := mul_le_mul_of_nonneg_right he_le (by positivity : (0 : ℝ) ≤ 4 * ((r + 3 : ℕ) : ℝ))
      have hcalc : (1 / (32 * ((r + 3 : ℕ) : ℝ))) * (4 * ((r + 3 : ℕ) : ℝ)) = 1 / 8 := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < ((r + 3 : ℕ) : ℝ))]
        ring
      linarith
    calc frobNormE (e * e * ((4 : ℝ) • e - (3 : ℝ) • (1 : ESpace r)))
        ≤ frobNormE e * (frobNormE e * (4 * ((r + 3 : ℕ) : ℝ))) := by linarith
      _ ≤ frobNormE e * (1 / 2) := mul_le_mul_of_nonneg_left hfac (frobNormE_nonneg e)
      _ ≤ ((1 / 2 : ℝ) ^ m * (1 / (32 * ((r + 3 : ℕ) : ℝ)))) * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (m + 1) * (1 / (32 * ((r + 3 : ℕ) : ℝ))) := by rw [pow_succ]; ring

lemma newtonIter_diff_bound {r : ℕ} {a : ESpace r} (ha : a ∈ O_tub r) :
    ∀ m : ℕ, frobNormE (newtonIter r m a) ≤ (r + 2 : ℝ) + (1 - (1 / 2 : ℝ) ^ m) ∧
      frobNormE (newtonIter r (m + 1) a - newtonIter r m a) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    have h0 : frobNormE (newtonIter r 0 a) ≤ (r + 2 : ℝ) + (1 - (1 / 2 : ℝ) ^ 0) := by
      simp only [pow_zero, sub_self, add_zero, newtonIter, Function.iterate_zero, id_eq]
      exact le_of_lt ha.2
    refine ⟨h0, ?_⟩
    set x := newtonIter r 0 a
    set e := x * x - x
    have h2x1 : frobNormE ((2 : ℝ) • x - 1) ≤ 3 * ((r + 3 : ℕ) : ℝ) := by
      have h1 := frobNormE_sub_le ((2 : ℝ) • x) (1 : ESpace r)
      rw [frobNormE_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have h1le := frobNormE_one_le (r := r)
      have hx : frobNormE x ≤ (r + 2 : ℝ) := by simpa [x] using h0
      push_cast; linarith
    have he := newtonIter_err_bound ha 0
    have hstep : newtonIter r 1 a - x = -(((2 : ℝ) • x - 1) * e) := newtonStep_sub_self x
    rw [hstep, frobNormE_neg]
    calc frobNormE (((2 : ℝ) • x - 1) * e)
        ≤ frobNormE ((2 : ℝ) • x - 1) * frobNormE e := frobNormE_mul_le _ _
      _ ≤ (3 * ((r + 3 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ 0 * (1 / (32 * ((r + 3 : ℕ) : ℝ)))) :=
          mul_le_mul h2x1 he (frobNormE_nonneg e) (by positivity)
      _ = 3 / 32 := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < ((r + 3 : ℕ) : ℝ))]
      _ ≤ (1 / 2 : ℝ) ^ 1 := by norm_num
  | succ m ih =>
    have hnext : frobNormE (newtonIter r (m + 1) a) ≤ (r + 2 : ℝ) + (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
      have htri : frobNormE (newtonIter r (m + 1) a) ≤
          frobNormE (newtonIter r m a) + frobNormE (newtonIter r (m + 1) a - newtonIter r m a) := by
        have : newtonIter r (m + 1) a = newtonIter r m a + (newtonIter r (m + 1) a - newtonIter r m a) := by abel
        conv_lhs => rw [this]
        exact frobNormE_add_le _ _
      rw [pow_succ] at ih ⊢
      linarith [ih.1, ih.2]
    refine ⟨hnext, ?_⟩
    set x := newtonIter r (m + 1) a
    set e := x * x - x
    have hx : frobNormE x ≤ (r + 3 : ℝ) := by
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    have h2x1 : frobNormE ((2 : ℝ) • x - 1) ≤ 3 * ((r + 3 : ℕ) : ℝ) := by
      have h1 := frobNormE_sub_le ((2 : ℝ) • x) (1 : ESpace r)
      rw [frobNormE_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have h1le := frobNormE_one_le (r := r)
      push_cast; linarith
    have he := newtonIter_err_bound ha (m + 1)
    have hstep : newtonIter r (m + 2) a - x = -(((2 : ℝ) • x - 1) * e) := by
      rw [newtonIter_succ]
      exact newtonStep_sub_self x
    rw [hstep, frobNormE_neg]
    calc frobNormE (((2 : ℝ) • x - 1) * e)
        ≤ frobNormE ((2 : ℝ) • x - 1) * frobNormE e := frobNormE_mul_le _ _
      _ ≤ (3 * ((r + 3 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ (m + 1) * (1 / (32 * ((r + 3 : ℕ) : ℝ)))) :=
          mul_le_mul h2x1 he (frobNormE_nonneg e) (by positivity)
      _ = (3 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < ((r + 3 : ℕ) : ℝ))]
      _ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
          rw [pow_succ (1 / 2 : ℝ) (m + 1)]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)]

def R_tub (r : ℕ) (a : ESpace r) : ESpace r :=
  hermPart a + ∑' m : ℕ, (newtonIter r (m + 1) a - newtonIter r m a)

lemma tendsto_newtonIter_R_tub {r : ℕ} {a : ESpace r} (ha : a ∈ O_tub r) :
    Tendsto (fun m => newtonIter r m a) atTop (𝓝 (R_tub r a)) := by
  have hsum : Summable (fun m : ℕ => newtonIter r (m + 1) a - newtonIter r m a) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ?_ ?_
    · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective).mul_left _
    · intro m
      exact (norm_le_frobNormE _).trans
        (mul_le_mul_of_nonneg_left (newtonIter_diff_bound ha m).2 (by positivity))
  have htele : ∀ N : ℕ, hermPart a + ∑ m ∈ Finset.range N, (newtonIter r (m + 1) a - newtonIter r m a) =
      newtonIter r N a := by
    intro N
    induction N with
    | zero => simp [newtonIter]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      abel
  have hlim := hsum.hasSum.tendsto_sum_nat.const_add (hermPart a)
  exact hlim.congr fun N => htele N

lemma continuousOn_R_tub (r : ℕ) : ContinuousOn (R_tub r) (O_tub r) := by
  unfold R_tub
  refine continuous_hermPart.continuousOn.add ?_
  refine continuousOn_tsum (u := fun m : ℕ => ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ?_ ?_ ?_
  · intro m
    exact ((continuous_newtonIter r (m + 1)).sub (continuous_newtonIter r m)).continuousOn
  · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective).mul_left _
  · intro m a ha
    exact (norm_le_frobNormE _).trans
      (mul_le_mul_of_nonneg_left (newtonIter_diff_bound ha m).2 (by positivity))

lemma R_tub_mapsTo_gr (r : ℕ) : MapsTo (R_tub r) (O_tub r) (Gr r) := by
  intro a ha
  have hlim := tendsto_newtonIter_R_tub ha
  refine ⟨?_, ?_⟩
  · have hlim_err : Tendsto (fun m => frobNormE (newtonIter r m a * newtonIter r m a - newtonIter r m a))
        atTop (𝓝 (frobNormE (R_tub r a * R_tub r a - R_tub r a))) :=
      (continuous_frobNormE.comp ((continuous_id.mul continuous_id).sub continuous_id)).continuousAt.tendsto.comp hlim
    have hlim0 : Tendsto (fun m => frobNormE (newtonIter r m a * newtonIter r m a - newtonIter r m a))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => frobNormE_nonneg _) (fun m => newtonIter_err_bound ha m) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
        (1 / (32 * ((r + 3 : ℕ) : ℝ)))
    have hfn0 : frobNormE (R_tub r a * R_tub r a - R_tub r a) = 0 := tendsto_nhds_unique hlim_err hlim0
    have hnorm0 : ‖R_tub r a * R_tub r a - R_tub r a‖ = 0 := by
      have h1 := norm_le_frobNormE (R_tub r a * R_tub r a - R_tub r a)
      rw [hfn0, mul_zero] at h1
      exact le_antisymm h1 (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · have hlim_adj : Tendsto (fun m => adj (newtonIter r m a)) atTop (𝓝 (adj (R_tub r a))) :=
      continuous_adj.continuousAt.tendsto.comp hlim
    have hlim_same : Tendsto (fun m => adj (newtonIter r m a)) atTop (𝓝 (R_tub r a)) :=
      hlim.congr fun m => (adj_newtonIter m a).symm
    exact tendsto_nhds_unique hlim_adj hlim_same

lemma R_tub_eq_self_of_gr {r : ℕ} {a : ESpace r} (ha : a ∈ Gr r) : R_tub r a = a := by
  have hlim := tendsto_newtonIter_R_tub (gr_subset_O_tub r ha)
  have hconst : Tendsto (fun m => newtonIter r m a) atTop (𝓝 a) :=
    tendsto_const_nhds.congr fun m => (newtonIter_eq_self_of_gr m ha).symm
  exact tendsto_nhds_unique hlim hconst

-- Part 1.3: Unitary group UGroup r (Compact, T2, TopologicalGroup, PathConnected, conjugation equivariance)

abbrev UGroup (r : ℕ) := {g : ESpace r // adj g * g = 1 ∧ g * adj g = 1}

instance instGroupUGroup (r : ℕ) : Group (UGroup r) where
  one := ⟨1, by simp [adj_one], by simp [adj_one]⟩
  mul g h := ⟨g.1 * h.1, by
    rw [adj_mul, mul_assoc, ← mul_assoc (adj g.1) g.1, g.2.1, one_mul, h.2.1], by
    rw [adj_mul, mul_assoc, ← mul_assoc h.1 (adj h.1), h.2.2, one_mul, g.2.2]⟩
  inv g := ⟨adj g.1, by rw [adj_adj]; exact g.2.2, by rw [adj_adj]; exact g.2.1⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext a.2.1

instance instIsTopologicalGroupUGroup (r : ℕ) : IsTopologicalGroup (UGroup r) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_adj.comp continuous_subtype_val) _

lemma frobSqE_of_mem_ugroup {r : ℕ} (g : UGroup r) : frobSqE g.1 = (r + 1 : ℝ) := by
  have hrow : ∀ j : Fin (r + 1), ∑ i : Fin (r + 1), Complex.normSq (matEntry g.1 i j) = 1 := by
    intro j
    have hmul := congrArg (fun x => matEntry x j j) g.2.1
    rw [matEntry_mul, matEntry_one, if_pos rfl] at hmul
    have hre := congrArg Complex.re hmul
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matEntry_adj, star_mul_self_re]
  unfold frobSqE
  rw [Finset.sum_comm]
  simp [hrow]

instance instCompactSpaceUGroup (r : ℕ) : CompactSpace (UGroup r) := by
  have hcl : IsClosed {g : ESpace r | adj g * g = 1 ∧ g * adj g = 1} :=
    (isClosed_eq (continuous_adj.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_adj) continuous_const)
  have hsub : {g : ESpace r | adj g * g = 1 ∧ g * adj g = 1} ⊆
      closedBall (0 : ESpace r) (((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℝ)) := by
    intro g hg
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : frobSqE g = (r + 1 : ℝ) := frobSqE_of_mem_ugroup ⟨g, hg⟩
    have hfn : frobNormE g = Real.sqrt (r + 1 : ℝ) := by rw [frobNormE, hsq]
    exact (norm_le_frobNormE g).trans (by rw [hfn])
  exact isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).of_isClosed_subset hcl hsub)

def conjE {r : ℕ} (g : UGroup r) (a : ESpace r) : ESpace r := g.1 * a * adj g.1

lemma conjE_one {r : ℕ} (a : ESpace r) : conjE (1 : UGroup r) a = a := by
  change (1 : ESpace r) * a * adj 1 = a
  simp [adj_one]

lemma conjE_mul {r : ℕ} (g h : UGroup r) (a : ESpace r) :
    conjE (g * h) a = conjE g (conjE h a) := by
  change (g.1 * h.1) * a * adj (g.1 * h.1) = g.1 * (h.1 * a * adj h.1) * adj g.1
  rw [adj_mul]
  simp only [mul_assoc]

lemma conjE_add {r : ℕ} (g : UGroup r) (a b : ESpace r) :
    conjE g (a + b) = conjE g a + conjE g b := by
  simp only [conjE, mul_add, add_mul]

lemma conjE_sub {r : ℕ} (g : UGroup r) (a b : ESpace r) :
    conjE g (a - b) = conjE g a - conjE g b := by
  simp only [conjE, mul_sub, sub_mul]

lemma conjE_smul_real {r : ℕ} (g : UGroup r) (c : ℝ) (a : ESpace r) :
    conjE g (c • a) = c • conjE g a := by
  simp only [conjE, clm_mul_rsmul, clm_rsmul_mul]

lemma conjE_mul_op {r : ℕ} (g : UGroup r) (a b : ESpace r) :
    conjE g (a * b) = conjE g a * conjE g b := by
  simp only [conjE, mul_assoc]
  rw [← mul_assoc (adj g.1) g.1, g.2.1, one_mul]

lemma conjE_adj {r : ℕ} (g : UGroup r) (a : ESpace r) :
    conjE g (adj a) = adj (conjE g a) := by
  simp only [conjE, adj_mul, adj_adj, mul_assoc]

lemma frobSqE_conjE {r : ℕ} (g : UGroup r) (a : ESpace r) :
    frobSqE (conjE g a) = frobSqE a := by
  have htr : ∀ x : ESpace r, frobSqE x = (∑ j : Fin (r + 1), matEntry (adj x * x) j j).re := by
    intro x
    rw [Complex.re_sum]
    unfold frobSqE
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matEntry_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matEntry_adj, star_mul_self_re]
  have htr_cyc : ∀ x y : ESpace r,
      ∑ j : Fin (r + 1), matEntry (x * y) j j = ∑ j : Fin (r + 1), matEntry (y * x) j j := by
    intro x y
    simp_rw [matEntry_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [htr, htr, ← conjE_adj, ← conjE_mul_op]
  change (∑ j, matEntry (g.1 * (adj a * a) * adj g.1) j j).re = _
  rw [htr_cyc (g.1 * (adj a * a)) (adj g.1), ← mul_assoc, g.2.1, one_mul]

lemma frobNormE_conjE {r : ℕ} (g : UGroup r) (a : ESpace r) :
    frobNormE (conjE g a) = frobNormE a := by
  rw [frobNormE, frobSqE_conjE, frobNormE]

lemma conjE_mem_gr {r : ℕ} (g : UGroup r) {a : ESpace r} (ha : a ∈ Gr r) :
    conjE g a ∈ Gr r :=
  ⟨by rw [← conjE_mul_op, ha.1], by rw [← conjE_adj, ha.2]⟩

lemma conjE_mem_O_tub {r : ℕ} (g : UGroup r) {a : ESpace r} (ha : a ∈ O_tub r) :
    conjE g a ∈ O_tub r := by
  have hh : hermPart (conjE g a) = conjE g (hermPart a) := by
    simp only [hermPart, conjE_smul_real, conjE_add, conjE_adj]
  rw [O_tub, Set.mem_ofPred_eq, hh, ← conjE_mul_op, ← conjE_sub, frobNormE_conjE, frobNormE_conjE]
  exact ha

def conjCLM {r : ℕ} (g : UGroup r) : ESpace r →L[ℝ] ESpace r :=
  LinearMap.toContinuousLinearMap
    { toFun := conjE g
      map_add' := conjE_add g
      map_smul' := conjE_smul_real g }

lemma conjCLM_apply {r : ℕ} (g : UGroup r) (a : ESpace r) : conjCLM g a = conjE g a := rfl

-- Elementary proof that UGroup r is path-connected via complex Householder reflections + phases

private lemma complex_unit_path (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ γ : C(unitInterval, ℂ), γ 0 = 1 ∧ γ 1 = u ∧ ∀ t, ‖γ t‖ = 1 := by
  let θ : ℝ := Complex.arg u
  refine ⟨⟨fun t => Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I), by
    refine Complex.continuous_exp.comp ?_
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const⟩,
    by simp, ?_, ?_⟩
  · change Complex.exp (((1 : ℝ) * θ : ℝ) * Complex.I) = u
    rw [one_mul]
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h
    exact h
  · intro t
    exact Complex.norm_exp_ofReal_mul_I ((t : ℝ) * θ)

private def rankOneOp {r : ℕ} (u : LSpace r) : ESpace r :=
  ofMat fun i j => u i * star (u j)

private lemma rankOneOp_apply {r : ℕ} (u v : LSpace r) :
    rankOneOp u v = vecInner u v • u := by
  ext i
  rw [apply_eq_sum_matEntry]
  simp only [rankOneOp, matEntry_ofMat, Pi.smul_apply, smul_eq_mul, vecInner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma adj_rankOneOp {r : ℕ} (u : LSpace r) : adj (rankOneOp u) = rankOneOp u :=
  ext_of_matEntry fun i j => by simp [matEntry_adj, rankOneOp, matEntry_ofMat, mul_comm]

private lemma vecInner_smul_right {r : ℕ} (u v : LSpace r) (c : ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma rankOneOp_sq {r : ℕ} {u : LSpace r} (hu : vecInner u u = 1) :
    rankOneOp u * rankOneOp u = rankOneOp u := by
  apply ContinuousLinearMap.ext; intro v
  change rankOneOp u (rankOneOp u v) = rankOneOp u v
  rw [rankOneOp_apply, rankOneOp_apply, vecInner_smul_right, hu, mul_one]

private lemma reflection_path {r : ℕ} (u : LSpace r) (hu : vecInner u u = 1) :
    Joined (1 : UGroup r) ⟨1 - (2 : ℂ) • rankOneOp u, by
      have hadj : adj (1 - (2 : ℂ) • rankOneOp u) = 1 - (2 : ℂ) • rankOneOp u := by
        simp [adj_sub, adj_one, adj_smul_complex, adj_rankOneOp]
      have hsq : (1 - (2 : ℂ) • rankOneOp u) * (1 - (2 : ℂ) • rankOneOp u) = 1 := by
        simp only [sub_mul, mul_sub, mul_one, one_mul, clm_smul_mul, clm_mul_smul, smul_smul,
          rankOneOp_sq hu]
        ext v i; simp; ring
      exact ⟨by rw [hadj]; exact hsq, by rw [hadj]; exact hsq⟩⟩ := by
  let f : unitInterval → ESpace r := fun t =>
    1 - (1 - Complex.exp (((t : ℝ) * Real.pi : ℝ) * Complex.I)) • rankOneOp u
  have hf_mem : ∀ t : unitInterval, adj (f t) * f t = 1 ∧ f t * adj (f t) = 1 := by
    intro t
    set z : ℂ := Complex.exp (((t : ℝ) * Real.pi : ℝ) * Complex.I)
    have hz : star z * z = 1 := star_mul_self_of_norm_one (Complex.norm_exp_ofReal_mul_I _)
    have hz' : z * star z = 1 := by rw [mul_comm]; exact hz
    have hcoeff : (1 - star z) + (1 - z) - (1 - star z) * (1 - z) = 0 := by
      calc (1 - star z) + (1 - z) - (1 - star z) * (1 - z)
          = 1 - star z * z := by ring
        _ = 0 := by rw [hz, sub_self]
    have hcoeff' : (1 - z) + (1 - star z) - (1 - z) * (1 - star z) = 0 := by
      calc (1 - z) + (1 - star z) - (1 - z) * (1 - star z)
          = 1 - z * star z := by ring
        _ = 0 := by rw [hz', sub_self]
    have hadj : adj (f t) = 1 - (1 - star z) • rankOneOp u := by
      simp [f, z, adj_sub, adj_one, adj_smul_complex, adj_rankOneOp]
    refine ⟨?_, ?_⟩
    · rw [hadj]
      change (1 - (1 - star z) • rankOneOp u) * (1 - (1 - z) • rankOneOp u) = 1
      simp only [sub_mul, mul_sub, mul_one, one_mul, clm_smul_mul, clm_mul_smul, smul_smul,
        rankOneOp_sq hu]
      ext v i
      simp only [sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -rankOneOp u v i * hcoeff
    · rw [hadj]
      change (1 - (1 - z) • rankOneOp u) * (1 - (1 - star z) • rankOneOp u) = 1
      simp only [sub_mul, mul_sub, mul_one, one_mul, clm_smul_mul, clm_mul_smul, smul_smul,
        rankOneOp_sq hu]
      ext v i
      simp only [sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -rankOneOp u v i * hcoeff'
  have hf_cont : Continuous f := by
    refine continuous_const.sub ?_
    refine (continuous_const.sub (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const))).smul
      continuous_const
  refine ⟨⟨⟨fun t => ⟨f t, hf_mem t⟩, hf_cont.subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change 1 - (1 - Complex.exp (((0 : ℝ) * Real.pi : ℝ) * Complex.I)) • rankOneOp u = 1
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, sub_self]
    rw [zero_smul ℂ (rankOneOp u), sub_zero]
  · apply Subtype.ext
    change 1 - (1 - Complex.exp (((1 : ℝ) * Real.pi : ℝ) * Complex.I)) • rankOneOp u =
      1 - (2 : ℂ) • rankOneOp u
    rw [one_mul, Complex.exp_pi_mul_I]
    norm_num

private lemma diag_phase_mem_ugroup {r : ℕ} (k : Fin (r + 1)) (c : ℂ) (hc : ‖c‖ = 1) :
    let M := ofMat (fun i j : Fin (r + 1) => if i = j then (if i = k then c else 1) else 0)
    adj M * M = 1 ∧ M * adj M = 1 := by
  intro M
  have hcc : star c * c = 1 := star_mul_self_of_norm_one hc
  have hcc' : c * star c = 1 := mul_star_self_of_norm_one hc
  refine ⟨ext_of_matEntry fun i j => ?_, ext_of_matEntry fun i j => ?_⟩
  · rw [matEntry_mul, matEntry_one, Finset.sum_eq_single i]
    · rw [matEntry_adj, matEntry_ofMat, matEntry_ofMat]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik; simpa [Complex.star_def] using hcc
        · simp [hik]
      · simp [hij]
    · intro l _ hli
      rw [matEntry_adj, matEntry_ofMat]
      have h0 : (if l = i then if l = k then c else 1 else 0) = 0 := if_neg hli
      rw [h0, star_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [matEntry_mul, matEntry_one, Finset.sum_eq_single i]
    · rw [matEntry_adj, matEntry_ofMat, matEntry_ofMat]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik; simpa [Complex.star_def] using hcc'
        · simp [hik]
      · simp [hij, Ne.symm hij]
    · intro l _ hli
      rw [matEntry_ofMat]
      have h0 : (if i = l then if i = k then c else 1 else 0) = 0 := if_neg (Ne.symm hli)
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma diag_phase_path {r : ℕ} (k : Fin (r + 1)) (c : ℂ) (hc : ‖c‖ = 1) :
    Joined (1 : UGroup r) ⟨ofMat (fun i j => if i = j then (if i = k then c else 1) else 0),
      diag_phase_mem_ugroup k c hc⟩ := by
  obtain ⟨γ, hγ0, hγ1, hγnorm⟩ := complex_unit_path c hc
  let f : unitInterval → ESpace r := fun t =>
    ofMat (fun i j => if i = j then (if i = k then γ t else 1) else 0)
  have hf_mem : ∀ t : unitInterval, adj (f t) * f t = 1 ∧ f t * adj (f t) = 1 :=
    fun t => diag_phase_mem_ugroup k (γ t) (hγnorm t)
  have hf_cont : Continuous f := by
    have heq : f = fun t => 1 + (γ t - 1) • rankOneOp (eVec k) := by
      funext t
      refine ext_of_matEntry fun i j => ?_
      rw [matEntry_add, matEntry_one, matEntry_smul_complex, rankOneOp, matEntry_ofMat, matEntry_ofMat]
      simp only [eVec]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      · by_cases hik : i = k
        · subst hik
          simp [hij]
        · simp [hij, Pi.single_eq_of_ne hik]
    rw [heq]
    exact continuous_const.add ((γ.continuous.sub continuous_const).smul continuous_const)
  refine ⟨⟨⟨fun t => ⟨f t, hf_mem t⟩, hf_cont.subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    refine ext_of_matEntry fun i j => ?_
    change matEntry (f 0) i j = matEntry (1 : ESpace r) i j
    rw [matEntry_ofMat, matEntry_one, hγ0]
    by_cases hij : i = j <;> simp [hij]
  · apply Subtype.ext
    refine ext_of_matEntry fun i j => ?_
    change matEntry (f 1) i j = _
    rw [matEntry_ofMat, matEntry_ofMat, hγ1]

private lemma joined_mul_ugroup {r : ℕ} {a b c d : UGroup r}
    (h1 : Joined a b) (h2 : Joined c d) : Joined (a * c) (b * d) := by
  rcases h1 with ⟨γ1⟩
  rcases h2 with ⟨γ2⟩
  exact ⟨⟨⟨fun t => γ1 t * γ2 t, γ1.continuous.mul γ2.continuous⟩, by simp, by simp⟩⟩

private lemma joined_inv_ugroup {r : ℕ} {a b : UGroup r} (h : Joined a b) :
    Joined a⁻¹ b⁻¹ := by
  rcases h with ⟨γ⟩
  exact ⟨⟨⟨fun t => (γ t)⁻¹, γ.continuous.inv⟩, by simp, by simp⟩⟩

lemma joined_one_of_ugroup {r : ℕ} (g : UGroup r) : Joined (1 : UGroup r) g := by
  suffices h : ∀ m : ℕ, m ≤ r + 1 → ∀ U : UGroup r,
      (∀ i : Fin (r + 1), i.val < m → U.1 (eVec i) = eVec i) → Joined (1 : UGroup r) U by
    exact h 0 (Nat.zero_le _) g (fun i hi => absurd hi (Nat.not_lt_zero _))
  intro m hm
  induction hd : (r + 1 - m) generalizing m with
  | zero =>
    intro U hfix
    have hU : U = 1 := by
      apply Subtype.ext
      refine ext_of_matEntry fun i j => ?_
      have hj : j.val < m := by omega
      change U.1 (eVec j) i = (1 : ESpace r) (eVec j) i
      rw [hfix j hj]
      rfl
    rw [hU]
  | succ d ih =>
    intro U hfix
    let k : Fin (r + 1) := ⟨m, by omega⟩
    let v : LSpace r := U.1 (eVec k)
    have hv_norm : vecInner v v = 1 := by
      rw [← vecInner_adj, show adj U.1 (U.1 (eVec k)) = (adj U.1 * U.1) (eVec k) from rfl,
        U.2.1, one_apply_eq_self]
      simp only [vecInner, eVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hv_orth : ∀ i : Fin (r + 1), i.val < m → v i = 0 := by
      intro i hi
      have h1 : vecInner (eVec i) v = v i := by
        simp only [vecInner, eVec]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [← h1, ← hfix i hi, ← vecInner_adj]
      have h2 : adj U.1 (U.1 (eVec i)) = eVec i := by
        change (adj U.1 * U.1) (eVec i) = eVec i
        rw [U.2.1]; rfl
      rw [h2]
      simp only [vecInner, eVec]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
        simp [Pi.single_eq_of_ne hjk]
      · simp [Pi.single_eq_of_ne hji]
    let c : ℂ := if hvk : v k = 0 then 1 else v k / (‖v k‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      by_cases hvk : v k = 0
      · simp [c, hvk]
      · simp only [c, hvk, ↓reduceDIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr hvk), div_self (ne_of_gt (norm_pos_iff.mpr hvk))]
    have hcvk : star c * v k = ((‖v k‖ : ℝ) : ℂ) := by
      by_cases hvk : v k = 0
      · simp [c, hvk]
      · simp only [c, hvk, ↓reduceDIte, map_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
        have hne : (‖v k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hvk))
        field_simp [hne]
    let w : LSpace r := v - c • eVec k
    have hstep : ∃ H : UGroup r, Joined (1 : UGroup r) H ∧
        H.1 v = c • eVec k ∧ ∀ i : Fin (r + 1), i.val < m → H.1 (eVec i) = eVec i := by
      by_cases hw : w = 0
      · refine ⟨1, Joined.refl 1, ?_, fun _ _ => rfl⟩
        exact sub_eq_zero.mp hw
      · have hww_pos : 0 < (vecInner w w).re := vecInner_self_re_pos hw
        let s : ℝ := Real.sqrt (vecInner w w).re
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hww_pos
        let u : LSpace r := ((s : ℂ)⁻¹) • w
        have hww_real : vecInner w w = ((vecInner w w).re : ℂ) := by
          apply Complex.ext
          · simp
          · simp only [vecInner, Complex.im_sum, Complex.ofReal_im]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [star_mul_self_eq_normSq, Complex.ofReal_im]
        have hu_norm : vecInner u u = 1 := by
          have h1 : vecInner u u = (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * vecInner w w := by
            simp only [vecInner, u, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
              Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hww_real]
          have hs2 : (s : ℂ) * (s : ℂ) = ((vecInner w w).re : ℂ) := by
            norm_cast
            exact Real.mul_self_sqrt (le_of_lt hww_pos)
          have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
          rw [← hs2]
          field_simp [hne]
        let H : UGroup r := ⟨1 - (2 : ℂ) • rankOneOp u, by
          have hadj : adj (1 - (2 : ℂ) • rankOneOp u) = 1 - (2 : ℂ) • rankOneOp u := by
            simp [adj_sub, adj_one, adj_smul_complex, adj_rankOneOp]
          have hsq : (1 - (2 : ℂ) • rankOneOp u) * (1 - (2 : ℂ) • rankOneOp u) = 1 := by
            simp only [sub_mul, mul_sub, mul_one, one_mul, clm_smul_mul, clm_mul_smul, smul_smul,
              rankOneOp_sq hu_norm]
            ext x i; simp; ring
          exact ⟨by rw [hadj]; exact hsq, by rw [hadj]; exact hsq⟩⟩
        refine ⟨H, reflection_path u hu_norm, ?_, ?_⟩
        · have hinner_vw : vecInner w w = 2 * vecInner w v := by
            have hcc : star c * c = 1 := star_mul_self_of_norm_one hc_norm
            have hck : vecInner (c • eVec k) (c • eVec k) = 1 := by
              simp only [vecInner, Pi.smul_apply, smul_eq_mul, eVec]
              rw [Finset.sum_eq_single k]
              · simpa [Complex.star_def] using hcc
              · intro i _ hik; simp [Pi.single_eq_of_ne hik]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hcv : vecInner (c • eVec k) v = ((‖v k‖ : ℝ) : ℂ) := by
              simp only [vecInner, Pi.smul_apply, smul_eq_mul, eVec]
              rw [Finset.sum_eq_single k]
              · simpa using hcvk
              · intro i _ hik; simp [Pi.single_eq_of_ne hik]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hvc : vecInner v (c • eVec k) = ((‖v k‖ : ℝ) : ℂ) := by
              have h1 : star (vecInner (c • eVec k) v) = vecInner v (c • eVec k) := by
                simp only [vecInner, star_sum, star_mul, star_star]
              rw [← h1, hcv, Complex.star_def, Complex.conj_ofReal]
            have hexp1 : vecInner w w = vecInner v v - vecInner v (c • eVec k) -
                vecInner (c • eVec k) v + vecInner (c • eVec k) (c • eVec k) := by
              simp only [vecInner, w, Pi.sub_apply, star_sub, sub_mul, mul_sub,
                Finset.sum_sub_distrib]
              abel
            have hexp2 : vecInner w v = vecInner v v - vecInner (c • eVec k) v := by
              simp only [vecInner, w, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
            rw [hexp1, hexp2, hv_norm, hck, hcv, hvc]
            ring
          change v - (2 : ℂ) • rankOneOp u v = c • eVec k
          rw [rankOneOp_apply]
          have h2uv : (2 : ℂ) • (vecInner u v • u) = w := by
            have huv : vecInner u v = (s : ℂ)⁻¹ * vecInner w v := by
              simp only [vecInner, u, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
                Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [huv, smul_smul, smul_smul]
            have hs2 : (s : ℂ) * (s : ℂ) = vecInner w w := by
              rw [hww_real]; norm_cast; exact Real.mul_self_sqrt (le_of_lt hww_pos)
            have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
            have hcoef : (2 : ℂ) * ((s : ℂ)⁻¹ * vecInner w v) * (s : ℂ)⁻¹ = 1 := by
              have h2v : (2 : ℂ) * vecInner w v = (s : ℂ) * (s : ℂ) := by rw [hs2, hinner_vw]
              calc (2 : ℂ) * ((s : ℂ)⁻¹ * vecInner w v) * (s : ℂ)⁻¹
                  = ((2 : ℂ) * vecInner w v) * (s : ℂ)⁻¹ * (s : ℂ)⁻¹ := by ring
                _ = ((s : ℂ) * (s : ℂ)) * (s : ℂ)⁻¹ * (s : ℂ)⁻¹ := by rw [h2v]
                _ = 1 := by field_simp [hne]
            rw [hcoef, one_smul]
          rw [h2uv]
          simp [w]
        · intro i hi
          change eVec i - (2 : ℂ) • rankOneOp u (eVec i) = eVec i
          rw [rankOneOp_apply]
          have hui : vecInner u (eVec i) = 0 := by
            simp only [vecInner, u, w, eVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · have hik : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
              simp [hv_orth i hi, Pi.single_eq_of_ne hik]
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi'; exact absurd (Finset.mem_univ i) hi'
          rw [hui, zero_smul, smul_zero, sub_zero]
    rcases hstep with ⟨H, hH_join, hHv, hHfix⟩
    have hc_star_norm : ‖star c‖ = 1 := by simpa [Complex.star_def] using hc_norm
    let D : UGroup r := ⟨ofMat (fun i j => if i = j then (if i = k then star c else 1) else 0),
      diag_phase_mem_ugroup k (star c) hc_star_norm⟩
    have hD_join : Joined (1 : UGroup r) D := diag_phase_path k (star c) hc_star_norm
    let U' : UGroup r := D * (H * U)
    have hU'_fix : ∀ i : Fin (r + 1), i.val < m + 1 → U'.1 (eVec i) = eVec i := by
      intro i hi
      by_cases him : i.val < m
      · change D.1 (H.1 (U.1 (eVec i))) = eVec i
        rw [hfix i him, hHfix i him]
        ext j
        rw [apply_eq_sum_matEntry]
        simp only [D, matEntry_ofMat, eVec]
        rw [Finset.sum_eq_single i]
        · have hik : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
          by_cases hji : j = i
          · subst hji; simp [hik]
          · simp [hji]
        · intro l _ hli; simp [Pi.single_eq_of_ne hli]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · have hik : i = k := Fin.ext (by dsimp [k]; omega)
        subst hik
        change D.1 (H.1 v) = eVec k
        rw [hHv, map_smul]
        ext j
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [apply_eq_sum_matEntry]
        simp only [D, matEntry_ofMat, eVec]
        rw [Finset.sum_eq_single k]
        · by_cases hjk : j = k
          · subst hjk
            have hcc : c * star c = 1 := mul_star_self_of_norm_one hc_norm
            simpa [Complex.star_def] using hcc
          · simp [hjk]
        · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
    have hU'_join : Joined (1 : UGroup r) U' := ih (m + 1) (by omega) (by omega) U' hU'_fix
    have hDH_join : Joined (1 : UGroup r) (D * H) := by
      simpa using joined_mul_ugroup hD_join hH_join
    have hDH_inv_join : Joined (1 : UGroup r) (D * H)⁻¹ := by
      simpa using joined_inv_ugroup hDH_join
    have hU_eq : U = (D * H)⁻¹ * U' := by
      simp [U', mul_assoc]
    rw [hU_eq]
    simpa using joined_mul_ugroup hDH_inv_join hU'_join

instance instPathConnectedSpaceUGroup (r : ℕ) : PathConnectedSpace (UGroup r) :=
  pathConnectedSpace_iff_eq.mpr ⟨1, Set.eq_univ_of_forall fun g => joined_one_of_ugroup g⟩

end CWPart1


-- ==================== CW_Part2_Stokes ====================

namespace CWPart2

open OMA.S_wp_hodge_conjecture Set Metric Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

-- Generalized simplexPeriodE and periodE on any finite-dimensional real normed space E

def simplexPeriodE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (s : Simplex j E) : ℂ :=
  let g := simplexExtension s
  ∫ t in stdSimplex j, η (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))

def periodE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (c : Chain j E) : ℂ :=
  c.sum fun s q => (q : ℂ) * simplexPeriodE η s

lemma periodE_eq_period {n j : ℕ} (η : AmbientForm (HSpace n) j) (c : Chain j (HSpace n)) :
    periodE η c = period η c := rfl

lemma periodE_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) : periodE η 0 = 0 := by
  simp [periodE]

lemma periodE_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (s : Simplex j E) (q : ℚ) :
    periodE η (Finsupp.single s q) = (q : ℂ) * simplexPeriodE η s := by
  simp [periodE]

lemma periodE_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (a b : Chain j E) :
    periodE η (a + b) = periodE η a + periodE η b := by
  unfold periodE
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s q1 q2; push_cast; ring

lemma periodE_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (a b : Chain j E) :
    periodE η (a - b) = periodE η a - periodE η b := by
  have h : periodE η (a - b) + periodE η b = periodE η a := by
    rw [← periodE_add, sub_add_cancel]
  linear_combination h

lemma periodE_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) (q : ℚ) (a : Chain j E) :
    periodE η (q • a) = (q : ℂ) * periodE η a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [periodE_zero]
  | add x y hx hy => rw [smul_add, periodE_add, periodE_add, hx, hy, mul_add]
  | single s r =>
    rw [Finsupp.smul_single, smul_eq_mul, periodE_single, periodE_single]
    push_cast; ring

lemma periodE_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {ι : Type*} (I : Finset ι) (η : AmbientForm E j) (f : ι → Chain j E) :
    periodE η (∑ i ∈ I, f i) = ∑ i ∈ I, periodE η (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [periodE_zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, periodE_add, ih]

def pullbackForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (Φ : E → F) (η : AmbientForm F j) : AmbientForm E j :=
  fun x => (η (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)

-- Geometry & measure of stdSimplex j

def stdSimplexOpen (j : ℕ) : Set (Param j) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

lemma stdSimplexOpen_subset (j : ℕ) : stdSimplexOpen j ⊆ stdSimplex j :=
  fun _ h => ⟨fun i => le_of_lt (h.1 i), le_of_lt h.2⟩

lemma isOpen_stdSimplexOpen (j : ℕ) : IsOpen (stdSimplexOpen j) := by
  have h1 : IsOpen {u : Param j | ∀ i, 0 < u i} := by
    have : {u : Param j | ∀ i, 0 < u i} = ⋂ i : Fin j, {u : Param j | 0 < u i} := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {u : Param j | ∑ i, u i < 1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma isClosed_stdSimplex (j : ℕ) : IsClosed (stdSimplex j) := by
  have h1 : IsClosed {u : Param j | ∀ i, 0 ≤ u i} := by
    have : {u : Param j | ∀ i, 0 ≤ u i} = ⋂ i : Fin j, {u : Param j | 0 ≤ u i} := by
      ext u; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {u : Param j | ∑ i, u i ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma isCompact_stdSimplex' (j : ℕ) : IsCompact (stdSimplex j) := by
  have hsub : stdSimplex j ⊆ closedBall (0 : Param j) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 i)]
    exact (Finset.single_le_sum (fun k _ => hu.1 k) (Finset.mem_univ i)).trans hu.2
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_stdSimplex j) hsub

lemma measurableSet_stdSimplex (j : ℕ) : MeasurableSet (stdSimplex j) :=
  (isClosed_stdSimplex j).measurableSet

lemma volume_stdSimplex_diff_open (j : ℕ) :
    volume (stdSimplex j \ stdSimplexOpen j) = 0 := by
  have hsub : stdSimplex j \ stdSimplexOpen j ⊆
      (⋃ i : Fin j, {u : Param j | u i = 0}) ∪ {u : Param j | ∑ i, u i = 1} := by
    intro u ⟨hu, hno⟩
    by_cases hsum : ∑ i, u i = 1
    · exact Or.inr hsum
    · left
      have hsum_lt : ∑ i, u i < 1 := lt_of_le_of_ne hu.2 hsum
      by_contra hall
      apply hno
      refine ⟨fun i => lt_of_le_of_ne (hu.1 i) ?_, hsum_lt⟩
      intro h0
      exact hall (Set.mem_iUnion.mpr ⟨i, h0.symm⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i => ?_
    let f : Param j →ₗ[ℝ] ℝ := LinearMap.proj i
    have hf : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single i (1 : ℝ) : Param j) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      have : (1 : ℝ) = 0 := by simp [f] at hmem
      norm_num at this
    have heq : {u : Param j | u i = 0} = (LinearMap.ker f : Set (Param j)) := by
      ext u; simp [f]
    rw [heq]
    exact Measure.addHaar_submodule volume (LinearMap.ker f) hf
  · cases j with
    | zero =>
      have hempty : {u : Param 0 | ∑ i : Fin 0, u i = 1} = ∅ := by
        ext u; simp
      rw [hempty, measure_empty]
    | succ k =>
      let f : Param (k + 1) →ₗ[ℝ] ℝ :=
        { toFun := fun u => ∑ i : Fin (k + 1), u i
          map_add' := fun u v => by simp [Finset.sum_add_distrib]
          map_smul' := fun c u => by simp [Finset.mul_sum] }
      have hf : LinearMap.ker f ≠ ⊤ := by
        intro htop
        have hmem : (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Param (k + 1)) ∈ LinearMap.ker f :=
          htop ▸ Submodule.mem_top
        have : (1 : ℝ) = 0 := by simp [f] at hmem
        norm_num at this
      let p0 : Param (k + 1) := Pi.single (0 : Fin (k + 1)) (1 : ℝ)
      have heq : {u : Param (k + 1) | ∑ i, u i = 1} =
          (fun x => x + p0) '' (LinearMap.ker f : Set (Param (k + 1))) := by
        ext u
        constructor
        · intro hu
          refine ⟨u - p0, ?_, sub_add_cancel u p0⟩
          change ∑ i, (u i - p0 i) = 0
          rw [Finset.sum_sub_distrib, hu]
          have hp : ∑ i, p0 i = 1 := by simp [p0]
          rw [hp, sub_self]
        · rintro ⟨x, hx, rfl⟩
          change ∑ i, (x i + p0 i) = 1
          rw [Finset.sum_add_distrib]
          have hx0 : ∑ i, x i = 0 := hx
          have hp : ∑ i, p0 i = 1 := by simp [p0]
          rw [hx0, hp, zero_add]
      rw [heq]
      have hpre : (fun x => x + p0) '' (LinearMap.ker f : Set (Param (k + 1))) =
          (fun x => x + (-p0)) ⁻¹' (LinearMap.ker f : Set (Param (k + 1))) := by
        ext u
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hu; exact ⟨u + (-p0), hu, by simp⟩
      rw [hpre]
      have hmeas_ker : MeasurableSet (LinearMap.ker f : Set (Param (k + 1))) :=
        (LinearMap.ker f).closed_of_finiteDimensional.measurableSet
      rw [(measurePreserving_add_right (volume : Measure (Param (k + 1))) (-p0)).measure_preimage
        hmeas_ker.nullMeasurableSet]
      exact Measure.addHaar_submodule volume (LinearMap.ker f) hf

def paramToBary {j : ℕ} (u : Param j) (hu : u ∈ stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simp [sub_nonneg.mpr hu.2]
      · intro k; exact hu.1 k
    · rw [Fin.sum_univ_succ]; simp⟩

lemma simplexExtension_eq_of_isSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {s : Simplex j E} (hs : IsSmoothSimplex s) :
    (∀ r : ℕ, ContDiff ℝ r (simplexExtension s)) ∧
      ∀ t : BarySimplex j, simplexExtension s (fun i => t.val i.succ) = s t := by
  simp only [simplexExtension, hs, ↓reduceDIte]
  exact Classical.choose_spec hs

lemma simplexPeriodE_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (η : AmbientForm E j) {s : Simplex j E} (hs : IsSmoothSimplex s)
    (g : Param j → E) (hg_eq : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriodE η s =
      ∫ t in stdSimplex j, η (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
  obtain ⟨_, hse_eq⟩ := simplexExtension_eq_of_isSmooth hs
  have heqOn : EqOn (simplexExtension s) g (stdSimplex j) := fun u hu => by
    have h1 := hse_eq (paramToBary u hu)
    have h2 := hg_eq (paramToBary u hu)
    have harg : (fun i : Fin j => (paramToBary u hu).val i.succ) = u := by
      ext i; simp [paramToBary]
    rw [harg] at h1 h2
    exact h1.trans h2.symm
  unfold simplexPeriodE
  have hae : ∀ᵐ t ∂(volume.restrict (stdSimplex j)),
      η (simplexExtension s t) (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) =
      η (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
    have hopen_ae : ∀ᵐ t ∂(volume.restrict (stdSimplex j)), t ∈ stdSimplexOpen j := by
      rw [ae_restrict_iff' (measurableSet_stdSimplex j)]
      have h0 := volume_stdSimplex_diff_open j
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) h0
      rw [Set.mem_ofPred_eq, Classical.not_imp] at ht
      exact ht
    filter_upwards [hopen_ae] with t ht
    have hnhds : simplexExtension s =ᶠ[𝓝 t] g := by
      filter_upwards [(isOpen_stdSimplexOpen j).mem_nhds ht] with y hy
      exact heqOn (stdSimplexOpen_subset j hy)
    rw [hnhds.eq_of_nhds, hnhds.fderiv_eq]
  exact setIntegral_congr_ae (measurableSet_stdSimplex j)
    (by
      rw [ae_restrict_iff' (measurableSet_stdSimplex j)] at hae
      exact hae)

lemma simplexPeriodE_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : AmbientForm E 0) (s : Simplex 0 E) (hs : IsSmoothSimplex s) :
    simplexPeriodE η s = η (s (_root_.stdSimplex.vertex 0)) Fin.elim0 := by
  have huniv : OMA.S_wp_hodge_conjecture.stdSimplex 0 = Set.univ := by
    ext u
    exact ⟨fun _ => trivial, fun _ => ⟨fun i => i.elim0, by simp⟩⟩
  have hconst : ∀ t : Param 0,
      η (simplexExtension s t) (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) =
      η (s (_root_.stdSimplex.vertex 0)) Fin.elim0 := by
    intro t
    have ht : t = fun i : Fin 0 => (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1)).val i.succ := by
      ext i; exact i.elim0
    have hval := (simplexExtension_eq_of_isSmooth hs).2 (_root_.stdSimplex.vertex 0)
    rw [ht, hval]
    congr 1
    ext i; exact i.elim0
  unfold simplexPeriodE
  simp_rw [hconst, huniv, setIntegral_univ, integral_const]
  have hvol : (volume (Set.univ : Set (Param 0))).toReal = 1 := by
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
    rw [Measure.pi_univ]
    simp
  rw [Measure.real, hvol, one_smul]

-- Smoothness of pushChain & simplexFace, and pullback period identity

def pushChainE {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    (f : C(E, F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s)

lemma isSmoothSimplex_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (Φ : E → F) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    {s : Simplex j E} (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((ContinuousMap.mk Φ (hΦ 0).continuous).comp s) := by
  rcases hs with ⟨g, hg, hgeq⟩
  refine ⟨Φ ∘ g, fun r => (hΦ r).comp (hg r), fun t => ?_⟩
  simp [hgeq t]

lemma isSmoothChain_pushChain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (Φ : E → F) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    {c : Chain j E} (hc : IsSmoothChain c) :
    IsSmoothChain (pushChainE (ContinuousMap.mk Φ (hΦ 0).continuous) c) := by
  intro σ hσ
  have hsub := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hσ)
  rcases Finset.mem_image.mp hsub with ⟨s, hs, rfl⟩
  exact isSmoothSimplex_comp Φ hΦ (hc s (Finsupp.mem_support_iff.mp hs))

lemma simplexPeriodE_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (Φ : E → F) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    (η : AmbientForm F j) {s : Simplex j E} (hs : IsSmoothSimplex s) :
    simplexPeriodE η ((ContinuousMap.mk Φ (hΦ 0).continuous).comp s) =
      simplexPeriodE (pullbackForm Φ η) s := by
  obtain ⟨hg_cd, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
  have hcomp_smooth := isSmoothSimplex_comp Φ hΦ hs
  rw [simplexPeriodE_eq_of_eqOn η hcomp_smooth (Φ ∘ simplexExtension s) (fun t => by simp [hg_eq t])]
  unfold simplexPeriodE pullbackForm
  refine setIntegral_congr_fun (measurableSet_stdSimplex j) fun t _ => ?_
  have hfd : fderiv ℝ (Φ ∘ simplexExtension s) t =
      (fderiv ℝ Φ (simplexExtension s t)).comp (fderiv ℝ (simplexExtension s) t) :=
    fderiv_comp t ((hΦ 1).differentiable one_ne_zero _) ((hg_cd 1).differentiable one_ne_zero t)
  simp only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd,
    ContinuousLinearMap.comp_apply]
  rfl

lemma periodE_pushChain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (Φ : E → F) (hΦ : ∀ r : ℕ, ContDiff ℝ r Φ)
    (η : AmbientForm F j) {c : Chain j E} (hc : IsSmoothChain c) :
    periodE η (pushChainE (ContinuousMap.mk Φ (hΦ 0).continuous) c) =
      periodE (pullbackForm Φ η) c := by
  have hsub : c ∈ Submodule.span ℚ {a : Chain j E | ∃ s : Simplex j E, IsSmoothSimplex s ∧ a = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [show Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℚ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hc s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [pushChainE, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, periodE_single]
    rw [simplexPeriodE_pullback Φ hΦ η hs]
  · simp [periodE_zero]
  · intro x y _ _ hx hy; simp [map_add, periodE_add, hx, hy]
  · intro q x _ hx; simp [map_smul, periodE_smul, hx]

-- Affine face maps φ_i : Param m → Param (m + 1)

def faceMap (m : ℕ) (i : Fin (m + 2)) : Param m → Param (m + 1) :=
  Fin.cases
    (fun w => Fin.cons (1 - ∑ a : Fin m, w a) w)
    (fun r w => r.insertNth (0 : ℝ) w)
    i

lemma contDiff_faceMap (m : ℕ) (i : Fin (m + 2)) : ContDiff ℝ ∞ (faceMap m i) := by
  refine Fin.cases ?_ ?_ i
  · simp only [faceMap, Fin.cases_zero]
    refine contDiff_pi.mpr fun k => ?_
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun a _ => contDiff_apply ℝ ℝ a)
    · intro a; simp only [Fin.cons_succ]; exact contDiff_apply ℝ ℝ a
  · intro r
    simp only [faceMap, Fin.cases_succ]
    refine contDiff_pi.mpr fun k => ?_
    by_cases hk : k = r
    · subst hk; simp only [Fin.insertNth_apply_same]; exact contDiff_const
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℝ ℝ b

lemma faceMap_bary {m : ℕ} (i : Fin (m + 2)) (t : BarySimplex m) :
    faceMap m i (fun a : Fin m => t.val a.succ) =
      fun k : Fin (m + 1) => (_root_.stdSimplex.map i.succAbove t).val k.succ := by
  have hmap : ∀ (i0 : Fin (m + 2)) (j : Fin (m + 2)),
      (_root_.stdSimplex.map i0.succAbove t).val j =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => i0.succAbove a = j), t.val a := by
    intro i0 j
    change FunOnFinite.linearMap ℝ ℝ i0.succAbove t.val j = _
    rw [FunOnFinite.linearMap_apply_apply]
  have hself : ∀ (i0 : Fin (m + 2)), (_root_.stdSimplex.map i0.succAbove t).val i0 = 0 := by
    intro i0; rw [hmap]
    have hempty : (Finset.univ.filter fun a : Fin (m + 1) => i0.succAbove a = i0) = ∅ := by
      ext a; simp [Fin.succAbove_ne]
    rw [hempty, Finset.sum_empty]
  have hhit : ∀ (i0 : Fin (m + 2)) (a : Fin (m + 1)),
      (_root_.stdSimplex.map i0.succAbove t).val (i0.succAbove a) = t.val a := by
    intro i0 a; rw [hmap]
    have hsing : (Finset.univ.filter fun b : Fin (m + 1) => i0.succAbove b = i0.succAbove a) = {a} := by
      ext b; simp [(Fin.succAbove_right_injective (p := i0)).eq_iff]
    rw [hsing, Finset.sum_singleton]
  refine Fin.cases ?_ ?_ i
  · ext k
    simp only [faceMap, Fin.cases_zero]
    have hk : k.succ = (0 : Fin (m + 2)).succAbove k := (congrFun Fin.succAbove_zero k).symm
    rw [hk, hhit]
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
      have hsum := t.property.2
      rw [Fin.sum_univ_succ] at hsum
      linarith
    · intro a; simp
  · intro r
    ext k
    simp only [faceMap, Fin.cases_succ]
    by_cases hk : k = r
    · subst hk; simp [hself]
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [Fin.insertNth_apply_succAbove]
      have hsucc : (r.succAbove b).succ = r.succ.succAbove b.succ := by
        apply Fin.ext
        by_cases hbr : b.castSucc < r
        · simp [Fin.succAbove, hbr]
        · simp [Fin.succAbove, hbr]
      rw [hsucc, hhit]

lemma isSmoothSimplex_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {s : Simplex (m + 1) E} (hs : IsSmoothSimplex s) (i : Fin (m + 2)) :
    IsSmoothSimplex (simplexFace s i) := by
  obtain ⟨hg_cd, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
  refine ⟨simplexExtension s ∘ faceMap m i,
    fun r => (hg_cd r).comp ((contDiff_faceMap m i).of_le (WithTop.coe_le_coe.mpr le_top)), fun t => ?_⟩
  simp only [Function.comp_apply, faceMap_bary i t, simplexFace, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  exact hg_eq (_root_.stdSimplex.map i.succAbove t)

lemma isSmoothChain_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {c : Chain (m + 1) E} (hc : IsSmoothChain c) :
    IsSmoothChain (boundary m c) := by
  intro σ hσ
  have hsum_eq : boundary m c = ∑ s ∈ c.support, (c s) • boundary m (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℚ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
  rw [hsum_eq] at hσ
  have hex : ∃ s ∈ c.support, (boundary m (Finsupp.single s 1)) σ ≠ 0 := by
    by_contra hall
    apply hσ
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h0 : (boundary m (Finsupp.single s 1)) σ = 0 := by
      by_contra hne; exact hall ⟨s, hs, hne⟩
    rw [Finsupp.smul_apply, h0, smul_zero]
  rcases hex with ⟨s, hs, hbd⟩
  simp only [boundary, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply] at hbd
  have hexi : ∃ i : Fin (m + 2), (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) σ ≠ 0 := by
    by_contra hall
    apply hbd
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hne; exact hall ⟨i, hne⟩
  rcases hexi with ⟨i, hi⟩
  have heq : σ = simplexFace s i := by
    by_contra hne
    exact hi (Finsupp.single_eq_of_ne hne)
  rw [heq]
  exact isSmoothSimplex_face (hc s (Finsupp.mem_support_iff.mp hs)) i

-- Unimodular affine involution + permutation on Param m for the 0-th face of stdSimplex (m + 1)

private def swapWithSum {m : ℕ} (a : Fin m) : Param m → Param m :=
  fun w i => if i = a then 1 - ∑ b : Fin m, w b else w i

private def swapWithSumLin {m : ℕ} (a : Fin m) : Param m ≃ₗ[ℝ] Param m where
  toFun w i := if i = a then -(∑ b : Fin m, w b) else w i
  invFun w i := if i = a then -(∑ b : Fin m, w b) else w i
  map_add' u v := by
    ext i; by_cases h : i = a
    · simp [h, Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' c u := by
    ext i; by_cases h : i = a <;> simp [h, Finset.mul_sum]
  left_inv w := by
    ext i
    by_cases h : i = a
    · subst h
      simp only [↓reduceIte]
      have hsplit : ∑ b : Fin m, (if b = i then -(∑ c, w c) else w b) = -w i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∑ b ∈ Finset.univ.erase i, (if b = i then -(∑ c, w c) else w b) =
            ∑ b ∈ Finset.univ.erase i, w b :=
          Finset.sum_congr rfl fun b hb => if_neg (Finset.mem_erase.mp hb).1
        rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      rw [hsplit, neg_neg]
    · simp [h]
  right_inv w := by
    ext i
    by_cases h : i = a
    · subst h
      simp only [↓reduceIte]
      have hsplit : ∑ b : Fin m, (if b = i then -(∑ c, w c) else w b) = -w i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∑ b ∈ Finset.univ.erase i, (if b = i then -(∑ c, w c) else w b) =
            ∑ b ∈ Finset.univ.erase i, w b :=
          Finset.sum_congr rfl fun b hb => if_neg (Finset.mem_erase.mp hb).1
        rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      rw [hsplit, neg_neg]
    · simp [h]

private lemma swapWithSum_eq_add_lin {m : ℕ} (a : Fin m) (w : Param m) :
    swapWithSum a w = swapWithSumLin a w + Pi.single a (1 : ℝ) := by
  ext i
  by_cases h : i = a
  · subst h; simp [swapWithSum, swapWithSumLin, sub_eq_neg_add]
  · simp [swapWithSum, swapWithSumLin, h]

private lemma swapWithSumLin_invol {m : ℕ} (a : Fin m) (w : Param m) :
    swapWithSumLin a (swapWithSumLin a w) = w := (swapWithSumLin a).left_inv w

private lemma measurePreserving_swapWithSum {m : ℕ} (a : Fin m) :
    MeasurePreserving (swapWithSum a) volume volume := by
  have hdet : |LinearMap.det (swapWithSumLin a : Param m →ₗ[ℝ] Param m)| = 1 := by
    have hcomp : (swapWithSumLin a : Param m →ₗ[ℝ] Param m).comp (swapWithSumLin a : Param m →ₗ[ℝ] Param m) =
        LinearMap.id :=
      LinearMap.ext fun w => swapWithSumLin_invol a w
    have hsq : LinearMap.det (swapWithSumLin a : Param m →ₗ[ℝ] Param m) *
        LinearMap.det (swapWithSumLin a : Param m →ₗ[ℝ] Param m) = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have habs : |LinearMap.det (swapWithSumLin a : Param m →ₗ[ℝ] Param m)| ^ 2 = 1 := by
      rw [sq_abs, sq, hsq]
    nlinarith [abs_nonneg (LinearMap.det (swapWithSumLin a : Param m →ₗ[ℝ] Param m))]
  have hlin_mp : MeasurePreserving (swapWithSumLin a) volume volume := by
    have hmeas : Measurable (swapWithSumLin a) := (swapWithSumLin a).toContinuousLinearEquiv.continuous.measurable
    refine ⟨hmeas, ?_⟩
    ext s hs
    have hsymm : (swapWithSumLin a).symm = swapWithSumLin a := LinearEquiv.ext fun _ => rfl
    rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv volume (swapWithSumLin a) s,
      hsymm, hdet, ENNReal.ofReal_one, one_mul]
  have hadd_mp : MeasurePreserving (fun x : Param m => x + Pi.single a (1 : ℝ)) volume volume :=
    measurePreserving_add_right (volume : Measure (Param m)) (Pi.single a (1 : ℝ))
  have heq : swapWithSum a = (fun x => x + Pi.single a (1 : ℝ)) ∘ swapWithSumLin a :=
    funext fun w => swapWithSum_eq_add_lin a w
  rw [heq]
  exact hadd_mp.comp hlin_mp

private lemma swapWithSum_invol {m : ℕ} (a : Fin m) (w : Param m) :
    swapWithSum a (swapWithSum a w) = w := by
  ext i
  rw [swapWithSum_eq_add_lin, swapWithSum_eq_add_lin, map_add, swapWithSumLin_invol]
  simp only [Pi.add_apply, swapWithSumLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

private lemma swapWithSum_mem_stdSimplex {m : ℕ} (a : Fin m) {w : Param m} :
    swapWithSum a w ∈ stdSimplex m ↔ w ∈ stdSimplex m := by
  have hdir : ∀ u : Param m, u ∈ stdSimplex m → swapWithSum a u ∈ stdSimplex m := by
    intro u hu
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [swapWithSum, sub_nonneg.mpr hu.2]
      · simp [swapWithSum, h, hu.1 i]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ i ∈ Finset.univ.erase a, swapWithSum a u i =
          ∑ i ∈ Finset.univ.erase a, u i :=
        Finset.sum_congr rfl fun i hi => by simp [swapWithSum, (Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [swapWithSum, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      linarith [hu.1 a]
  exact ⟨fun h => swapWithSum_invol a w ▸ hdir _ h, hdir w⟩

-- Cyclic permutation bringing coordinate `a` to `0`, shifting `0..a-1` up by 1
private def cyclePerm {m : ℕ} (a : Fin m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun i : Fin m =>
      if h0 : i.val = 0 then a
      else if hle : i.val ≤ a.val then ⟨i.val - 1, by omega⟩
      else i)
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro i j hij
      apply Fin.ext
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · omega
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        split_ifs at hij with hjle
        · have := congrArg Fin.val hij; dsimp at this; omega
        · have := congrArg Fin.val hij; omega
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        split_ifs at hij with hile
        · have := congrArg Fin.val hij; dsimp at this; omega
        · have := congrArg Fin.val hij; omega
      · simp only [hi0, hj0, ↓reduceDIte] at hij
        split_ifs at hij with hile hjle
        · have := congrArg Fin.val hij; dsimp at this; omega
        · have := congrArg Fin.val hij; dsimp at this; omega
        · have := congrArg Fin.val hij; dsimp at this; omega
        · have := congrArg Fin.val hij; exact this)

private lemma insertNth_succ_cycle_swap {m : ℕ} (a : Fin m) (w : Param m) :
    let u' : Param m := fun i => swapWithSum a w (cyclePerm a i)
    a.succ.insertNth (1 - ∑ i : Fin m, u' i) u' = faceMap m 0 w := by
  intro u'
  have hsum : ∑ i : Fin m, u' i = 1 - w a := by
    have h1 : ∑ i : Fin m, swapWithSum a w (cyclePerm a i) = ∑ i : Fin m, swapWithSum a w i :=
      Equiv.sum_comp (cyclePerm a) (swapWithSum a w)
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ i ∈ Finset.univ.erase a, swapWithSum a w i = ∑ i ∈ Finset.univ.erase a, w i :=
      Finset.sum_congr rfl fun i hi => by simp [swapWithSum, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [swapWithSum, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    ring
  ext k
  simp only [faceMap, Fin.cases_zero]
  by_cases hka : k = a.succ
  · subst hka
    simp only [Fin.insertNth_apply_same, Fin.cons_succ, hsum]
    ring
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hka
    simp only [Fin.insertNth_apply_succAbove]
    by_cases hi0 : i.val = 0
    · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hsucc0 : a.succ.succAbove i = 0 := by
        apply Fin.ext
        have hlt : i.castSucc < a.succ := by change i.val < a.val + 1; omega
        simp [Fin.succAbove, hlt, hi0]
      rw [hsucc0, Fin.cons_zero]
      have hcp : cyclePerm a i = a := by simp [cyclePerm, hi0]
      simp [u', hcp, swapWithSum]
    · by_cases hile : i.val ≤ a.val
      · have hlt : i.castSucc < a.succ := by change i.val < a.val + 1; omega
        have hsucc : a.succ.succAbove i = (⟨i.val - 1, by omega⟩ : Fin m).succ := by
          apply Fin.ext
          simp only [Fin.succAbove, hlt, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hsucc, Fin.cons_succ]
        have hcp : cyclePerm a i = ⟨i.val - 1, by omega⟩ := by
          change (if h0 : i.val = 0 then a else if hle : i.val ≤ a.val then ⟨i.val - 1, by omega⟩ else i) = _
          simp [hi0, hile]
        have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ a := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [u', hcp, swapWithSum, hne]
      · have hge : ¬ i.castSucc < a.succ := by change ¬ i.val < a.val + 1; omega
        have hsucc : a.succ.succAbove i = i.succ := by
          apply Fin.ext
          simp [Fin.succAbove, hge]
        rw [hsucc, Fin.cons_succ]
        have hcp : cyclePerm a i = i := by
          change (if h0 : i.val = 0 then a else if hle : i.val ≤ a.val then ⟨i.val - 1, by omega⟩ else i) = _
          simp [hi0, hile]
        have hne : i ≠ a := by intro h; subst h; exact hile le_rfl
        simp [u', hcp, swapWithSum, hne]

private lemma integral_upper_face_eq {m : ℕ} (r : Fin (m + 1)) (f : Param (m + 1) → ℂ) :
    ∫ u' in stdSimplex m, f (r.insertNth (1 - ∑ i : Fin m, u' i) u') =
      ∫ w in stdSimplex m, f (faceMap m 0 w) := by
  refine Fin.cases ?_ ?_ r
  · refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun w _ => ?_
    congr 1
    ext k
    refine Fin.cases ?_ ?_ k
    · simp [faceMap]
    · intro a; simp [faceMap]
  · intro a
    have hcont_swap : Continuous (swapWithSum a) := by
      rw [show swapWithSum a = fun w => swapWithSumLin a w + Pi.single a (1 : ℝ) from
        funext (swapWithSum_eq_add_lin a)]
      exact (swapWithSumLin a).toContinuousLinearEquiv.continuous.add continuous_const
    let hSwap : Param m ≃ₜ Param m :=
      { toFun := swapWithSum a
        invFun := swapWithSum a
        left_inv := swapWithSum_invol a
        right_inv := swapWithSum_invol a
        continuous_toFun := hcont_swap
        continuous_invFun := hcont_swap }
    let ePerm : Param m ≃ᵐ Param m := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (cyclePerm a).symm
    let eΦ : Param m ≃ᵐ Param m := hSwap.toMeasurableEquiv.trans ePerm
    have heΦ_apply : ∀ w i, eΦ w i = swapWithSum a w (cyclePerm a i) := by
      intro w i
      change (Equiv.piCongrLeft (fun _ : Fin m => ℝ) (cyclePerm a).symm (swapWithSum a w)) i = _
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin m => ℝ) (cyclePerm a).symm (swapWithSum a w) (cyclePerm a i)
      simpa using h1
    have hperm_mp : MeasurePreserving ePerm volume volume :=
      measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure ℝ)) (cyclePerm a).symm
    have hΦ_mp : MeasurePreserving eΦ volume volume :=
      hperm_mp.comp (measurePreserving_swapWithSum a)
    have hΦ_pre : eΦ ⁻¹' stdSimplex m = stdSimplex m := by
      ext w
      simp only [Set.mem_preimage]
      have hperm_mem : eΦ w ∈ stdSimplex m ↔ swapWithSum a w ∈ stdSimplex m := by
        constructor
        · intro h
          refine ⟨fun j => ?_, ?_⟩
          · have hj := h.1 ((cyclePerm a).symm j)
            rw [heΦ_apply] at hj
            simpa using hj
          · have hsum : ∑ i, eΦ w i = ∑ j, swapWithSum a w j := by
              simp_rw [heΦ_apply]
              exact Equiv.sum_comp (cyclePerm a) (swapWithSum a w)
            rw [← hsum]
            exact h.2
        · intro h
          refine ⟨fun i => ?_, ?_⟩
          · rw [heΦ_apply]; exact h.1 (cyclePerm a i)
          · have hsum : ∑ i, eΦ w i = ∑ j, swapWithSum a w j := by
              simp_rw [heΦ_apply]
              exact Equiv.sum_comp (cyclePerm a) (swapWithSum a w)
            rw [hsum]
            exact h.2
      exact hperm_mem.trans (swapWithSum_mem_stdSimplex a)
    have hcomp := hΦ_mp.setIntegral_preimage_emb eΦ.measurableEmbedding
      (fun u' => f (a.succ.insertNth (1 - ∑ i : Fin m, u' i) u')) (stdSimplex m)
    rw [← hcomp, hΦ_pre]
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun w _ => ?_
    have heq : eΦ w = fun i => swapWithSum a w (cyclePerm a i) := funext (heΦ_apply w)
    rw [heq, insertNth_succ_cycle_swap a w]

-- Alternating expansion for face 0: α(e_1 - e_0, ..., e_m - e_0) = ∑_r (-1)^r α(r.removeNth e)

private lemma alt_sub_basis_expand {m : ℕ}
    (α : Param (m + 1) [⋀^Fin m]→L[ℝ] ℂ) :
    α (fun b : Fin m => (Pi.single b.succ (1 : ℝ) : Param (m + 1)) - Pi.single 0 (1 : ℝ)) =
      ∑ r : Fin (m + 1), ((-1 : ℚ) ^ r.val : ℂ) *
        α (r.removeNth (fun i : Fin (m + 1) => (Pi.single i (1 : ℝ) : Param (m + 1)))) := by
  let e : Fin (m + 1) → Param (m + 1) := fun i => Pi.single i (1 : ℝ)
  have hexp : ∀ (S : Finset (Fin m)),
      α (fun b : Fin m => if b ∈ S then e b.succ - e 0 else e b.succ) =
        α (fun b : Fin m => e b.succ) +
          ∑ a ∈ S, ((-1 : ℂ) ^ (a.val + 1)) * α (a.succ.removeNth e) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T haT ih =>
      have hupd : (fun b : Fin m => if b ∈ insert a T then e b.succ - e 0 else e b.succ) =
          Function.update (fun b : Fin m => if b ∈ T then e b.succ - e 0 else e b.succ) a
            (e a.succ - e 0) := by
        ext b
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba]
      rw [hupd, α.map_update_sub]
      have h1 : Function.update (fun b : Fin m => if b ∈ T then e b.succ - e 0 else e b.succ) a (e a.succ) =
          fun b : Fin m => if b ∈ T then e b.succ - e 0 else e b.succ := by
        ext b
        by_cases hba : b = a
        · subst hba; simp [haT]
        · simp [hba]
      rw [h1, ih]
      have hkill : ∀ (U : Finset (Fin m)), a ∉ U →
          α (Function.update (fun b : Fin m => if b ∈ U then e b.succ - e 0 else e b.succ) a (e 0)) =
            α (Function.update (fun b : Fin m => e b.succ) a (e 0)) := by
        intro U haU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert c V hcV ihV =>
          have hac : a ≠ c := fun h => haU (h ▸ Finset.mem_insert_self a V)
          have haV : a ∉ V := fun h => haU (Finset.mem_insert_of_mem h)
          have hupd2 : Function.update (fun b : Fin m => if b ∈ insert c V then e b.succ - e 0 else e b.succ) a (e 0) =
              Function.update (Function.update (fun b : Fin m => if b ∈ V then e b.succ - e 0 else e b.succ) a (e 0)) c
                (e c.succ - e 0) := by
            ext b
            by_cases hbc : b = c
            · subst hbc; simp [hac.symm]
            · by_cases hba : b = a
              · subst hba; simp [hbc]
              · simp [hbc, hba]
          rw [hupd2, α.map_update_sub]
          have hzero : α (Function.update (Function.update (fun b : Fin m => if b ∈ V then e b.succ - e 0 else e b.succ) a (e 0)) c (e 0)) = 0 := by
            refine α.map_eq_zero_of_eq _ (i := a) (j := c) ?_ hac
            simp [hac]
          rw [hzero, sub_zero]
          have hrest : Function.update (Function.update (fun b : Fin m => if b ∈ V then e b.succ - e 0 else e b.succ) a (e 0)) c (e c.succ) =
              Function.update (fun b : Fin m => if b ∈ V then e b.succ - e 0 else e b.succ) a (e 0) := by
            ext b
            by_cases hbc : b = c
            · subst hbc; simp [hac.symm, hcV]
            · simp [hbc]
          rw [hrest, ihV haV]
      rw [hkill T haT, Finset.sum_insert haT]
      have hswap_e0 : α (Function.update (fun b : Fin m => e b.succ) a (e 0)) =
          ((-1 : ℂ) ^ a.val) * α (a.succ.removeNth e) := by
        let w : ℕ → Fin m → Param (m + 1) := fun t b =>
          if b.val < t then e b.succ
          else if b.val = t then e 0
          else if b.val ≤ a.val then e b.castSucc
          else e b.succ
        have hw0 : w 0 = a.succ.removeNth e := by
          ext b
          simp only [w, Nat.not_lt_zero, ↓reduceIte, Fin.removeNth]
          by_cases hb0 : b.val = 0
          · have hb0' : b.castSucc = 0 := Fin.ext hb0
            simp [hb0, Fin.succAbove, hb0']
          · by_cases hba : b.val ≤ a.val
            · have hlt : b.castSucc < a.succ := by change b.val < a.val + 1; omega
              simp [hb0, hba, Fin.succAbove, hlt]
            · have hlt : ¬ b.castSucc < a.succ := by change ¬ b.val < a.val + 1; omega
              simp [hb0, hba, Fin.succAbove, hlt]
        have hwa : w a.val = Function.update (fun b : Fin m => e b.succ) a (e 0) := by
          ext b
          by_cases hba : b = a
          · subst hba; simp [w]
          · have hne : b.val ≠ a.val := fun h => hba (Fin.ext h)
            by_cases hlt : b.val < a.val
            · simp [w, hba, hlt]
            · have hgt : ¬ b ≤ a := by change ¬ b.val ≤ a.val; omega
              simp [w, hba, hlt, hne, hgt]
        have hind : ∀ t ≤ a.val, α (w t) = ((-1 : ℂ) ^ t) * α (w 0) := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            let p0 : Fin m := ⟨t, by omega⟩
            let p1 : Fin m := ⟨t + 1, by omega⟩
            have hne : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
            have hcomp : w (t + 1) = w t ∘ Equiv.swap p0 p1 := by
              ext b
              simp only [Function.comp_apply]
              by_cases hb0 : b = p0
              · subst hb0
                rw [Equiv.swap_apply_left]
                have h1 : p0.val < t + 1 := by dsimp [p0]; omega
                have h2 : ¬ p1.val < t := by dsimp [p1]; omega
                have h3 : p1.val ≠ t := by dsimp [p1]; omega
                have h4 : p1 ≤ a := by change p1.val ≤ a.val; dsimp [p1]; omega
                have hidx : p0.succ = p1.castSucc := Fin.ext (by dsimp [p0, p1])
                simp [w, h1, h2, h3, h4, hidx]
              · by_cases hb1 : b = p1
                · subst hb1
                  rw [Equiv.swap_apply_right]
                  have h2 : p1.val = t + 1 := rfl
                  have h4 : p0.val = t := rfl
                  simp [w, h2, h4]
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                  have hne0 : b.val ≠ t := fun h => hb0 (Fin.ext h)
                  have hne1 : b.val ≠ t + 1 := fun h => hb1 (Fin.ext h)
                  have hiff : b.val < t + 1 ↔ b.val < t := by omega
                  simp [w, hne0, hne1, hiff]
            have hswap := α.toAlternatingMap.map_swap (w t) hne
            change α (w t ∘ Equiv.swap p0 p1) = - α (w t) at hswap
            rw [hcomp, hswap, iht (by omega), pow_succ]
            ring
        rw [← hwa, hind a.val le_rfl, hw0]
      rw [hswap_e0, pow_succ]
      ring
  have hall := hexp Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at hall
  rw [hall, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    push_cast; rfl

-- Derivatives of faceMap m i

private lemma fderiv_faceMap_zero {m : ℕ} (w : Param m) (b : Fin m) :
    fderiv ℝ (faceMap m 0) w (Pi.single b (1 : ℝ)) =
      (Pi.single b.succ (1 : ℝ) : Param (m + 1)) - Pi.single 0 (1 : ℝ) := by
  let L : Param m →L[ℝ] Param (m + 1) :=
    ContinuousLinearMap.pi fun k =>
      Fin.cases
        (-(∑ a : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a))
        (fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a)
        k
  have hdiff : HasFDerivAt (faceMap m 0) L w := by
    have heq : faceMap m 0 = fun u => L u + Pi.single 0 (1 : ℝ) := by
      ext u k
      refine Fin.cases ?_ ?_ k
      · simp [faceMap, L, sub_eq_neg_add]
      · intro a; simp [faceMap, L]
    rw [heq]
    exact (L.hasFDerivAt).add_const _
  rw [hdiff.fderiv]
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [L]
  · intro a
    by_cases h : a = b
    · subst h; simp [L]
    · have hne : a.succ ≠ b.succ := fun h' => h (Fin.succ_injective _ h')
      simp [L, Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private lemma fderiv_faceMap_succ {m : ℕ} (r : Fin (m + 1)) (w : Param m) (b : Fin m) :
    fderiv ℝ (faceMap m r.succ) w (Pi.single b (1 : ℝ)) =
      (Pi.single (r.succAbove b) (1 : ℝ) : Param (m + 1)) := by
  let Llin : Param m →ₗ[ℝ] Param (m + 1) :=
    { toFun := fun u => r.insertNth (0 : ℝ) u
      map_add' := fun u v => by
        ext k
        by_cases hk : k = r
        · subst hk; simp
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
          simp
      map_smul' := fun c u => by
        ext k
        by_cases hk : k = r
        · subst hk; simp
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
          simp }
  have hcont : Continuous Llin := (contDiff_faceMap m r.succ).continuous
  let Lc : Param m →L[ℝ] Param (m + 1) := ⟨Llin, hcont⟩
  have hdiff : HasFDerivAt (faceMap m r.succ) Lc w := Lc.hasFDerivAt
  rw [hdiff.fderiv]
  ext k
  change r.insertNth (α := fun _ => ℝ) (0 : ℝ) (Pi.single b (1 : ℝ)) k =
    (Pi.single (r.succAbove b) (1 : ℝ) : Param (m + 1)) k
  by_cases hk : k = r
  · subst hk
    simp
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
    simp only [Fin.insertNth_apply_succAbove]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : r.succAbove a ≠ r.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
      simp [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hne]

private lemma faceMap_mapsTo_stdSimplex {m : ℕ} (i : Fin (m + 2)) {w : Param m}
    (hw : w ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) :
    faceMap m i w ∈ OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) := by
  refine Fin.cases ?_ ?_ i
  · refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ k
      · simp [faceMap, sub_nonneg.mpr hw.2]
      · intro a; simp [faceMap, hw.1 a]
    · simp only [faceMap, Fin.cases_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      linarith
  · intro r
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = r
      · subst hk; simp [faceMap]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [faceMap, hw.1 a]
    · simp only [faceMap, Fin.cases_succ]
      rw [Fin.sum_univ_succAbove _ r]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
      exact hw.2

-- Main Stokes theorem on stdSimplex (m + 1) for a form smooth on an open neighborhood V

private lemma stokes_on_param_on {m : ℕ} {V : Set (Param (m + 1))} (hV : IsOpen V)
    (hsub : OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) ⊆ V)
    (α : AmbientForm (Param (m + 1)) m) (hα : ContDiffOn ℝ 2 α V) :
    ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) =
      ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val : ℂ) *
        ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex m,
          α (faceMap m i w) (fun b => fderiv ℝ (faceMap m i) w (Pi.single b (1 : ℝ))) := by
  let e : Fin (m + 1) → Param (m + 1) := fun i => Pi.single i (1 : ℝ)
  have hα_diff : ∀ u ∈ V, DifferentiableAt ℝ α u := fun u hu =>
    ((hα.of_le (by norm_num)).differentiableOn one_ne_zero u hu).differentiableAt (hV.mem_nhds hu)
  have h_ext : ∀ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), extDeriv α u e =
      ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.val) *
        fderiv ℝ (fun x => α x (r.removeNth e)) u (e r) := by
    intro u hu
    rw [extDeriv_apply (hα_diff u (hsub hu))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [zsmul_eq_mul]
  rw [setIntegral_congr_fun (measurableSet_stdSimplex (m + 1)) h_ext]
  have hint_term : ∀ r : Fin (m + 1),
      IntegrableOn (fun u => ((-1 : ℂ) ^ r.val) * fderiv ℝ (fun x => α x (r.removeNth e)) u (e r))
        (stdSimplex (m + 1)) volume := by
    intro r
    have hg_cd : ContDiffOn ℝ 2 (fun x => α x (r.removeNth e)) V :=
      (ContinuousAlternatingMap.apply ℝ (Param (m + 1)) ℂ (r.removeNth e)).contDiff.comp_contDiffOn hα
    have hcont : ContinuousOn
        (fun u => ((-1 : ℂ) ^ r.val) * fderiv ℝ (fun x => α x (r.removeNth e)) u (e r)) V :=
      continuousOn_const.mul ((hg_cd.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply continuousOn_const)
    exact (hcont.mono hsub).integrableOn_compact (isCompact_stdSimplex' (m + 1))
  rw [integral_finsetSum _ fun r _ => hint_term r]
  have hterm_eval : ∀ r : Fin (m + 1),
      ∫ u in stdSimplex (m + 1), fderiv ℝ (fun x => α x (r.removeNth e)) u (e r) =
        (∫ w in stdSimplex m, α (faceMap m 0 w) (r.removeNth e)) -
          ∫ w in stdSimplex m, α (faceMap m r.succ w) (r.removeNth e) := by
    intro r
    let g : Param (m + 1) → ℂ := fun x => α x (r.removeNth e)
    have hg_cd : ContDiffOn ℝ 2 g V :=
      (ContinuousAlternatingMap.apply ℝ (Param (m + 1)) ℂ (r.removeNth e)).contDiff.comp_contDiffOn hα
    have hg_diff : ∀ x ∈ V, DifferentiableAt ℝ g x := fun x hx =>
      ((hg_cd.of_le (by norm_num)).differentiableOn one_ne_zero x hx).differentiableAt (hV.mem_nhds hx)
    have hderiv_cont : ContinuousOn (fun u => fderiv ℝ g u (e r)) V :=
      (hg_cd.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply continuousOn_const
    let eFin : Param (m + 1) ≃ᵐ ℝ × Param m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) r
    have heFin_symm : ∀ (t : ℝ) (u' : Param m), eFin.symm (t, u') = r.insertNth t u' := by
      intro t u'; rfl
    have hmp : MeasurePreserving eFin.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) r).symm
    have hpre_eq : ∫ u in stdSimplex (m + 1), fderiv ℝ g u (e r) =
        ∫ p in eFin.symm ⁻¹' stdSimplex (m + 1), fderiv ℝ g (eFin.symm p) (e r) ∂(volume.prod volume) :=
      (hmp.setIntegral_preimage_emb eFin.symm.measurableEmbedding (fun u => fderiv ℝ g u (e r))
        (stdSimplex (m + 1))).symm
    rw [hpre_eq, ← integral_indicator (eFin.symm.measurable (measurableSet_stdSimplex (m + 1)))]
    have hint_prod : Integrable
        ((eFin.symm ⁻¹' stdSimplex (m + 1)).indicator (fun p => fderiv ℝ g (eFin.symm p) (e r)))
        (volume.prod volume) := by
      rw [integrable_indicator_iff (eFin.symm.measurable (measurableSet_stdSimplex (m + 1)))]
      have hint0 : IntegrableOn (fun u => fderiv ℝ g u (e r)) (stdSimplex (m + 1)) volume :=
        (hderiv_cont.mono hsub).integrableOn_compact (isCompact_stdSimplex' (m + 1))
      exact (hmp.integrableOn_comp_preimage eFin.symm.measurableEmbedding).mpr hint0
    rw [integral_prod_symm _ hint_prod]
    have hinner : ∀ u' : Param m,
        ∫ t : ℝ, (eFin.symm ⁻¹' stdSimplex (m + 1)).indicator
          (fun p => fderiv ℝ g (eFin.symm p) (e r)) (t, u') =
        (stdSimplex m).indicator
          (fun u' => g (r.insertNth (1 - ∑ i : Fin m, u' i) u') - g (r.insertNth 0 u')) u' := by
      intro u'
      by_cases hu' : u' ∈ stdSimplex m
      · rw [Set.indicator_of_mem hu']
        let b : ℝ := 1 - ∑ i : Fin m, u' i
        have hb : 0 ≤ b := sub_nonneg.mpr hu'.2
        have hmem_iff : ∀ t : ℝ, (t, u') ∈ eFin.symm ⁻¹' stdSimplex (m + 1) ↔ t ∈ Set.Icc 0 b := by
          intro t
          simp only [Set.mem_preimage, heFin_symm, OMA.S_wp_hodge_conjecture.stdSimplex, Set.mem_Icc, b]
          constructor
          · rintro ⟨hnn, hsum⟩
            rw [Fin.sum_univ_succAbove _ r] at hsum
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum
            refine ⟨by simpa using hnn r, by linarith⟩
          · rintro ⟨ht0, htb⟩
            refine ⟨fun k => ?_, ?_⟩
            · by_cases hk : k = r
              · subst hk; simpa using ht0
              · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
                simpa using hu'.1 a
            · rw [Fin.sum_univ_succAbove _ r]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              linarith
        have hlin_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => r.insertNth s u') (e r) t := fun t => by
          have heq : (fun s : ℝ => r.insertNth s u') = fun s => s • e r + r.insertNth 0 u' := by
            ext s k
            by_cases hk : k = r
            · subst hk; simp [e]
            · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
              simp [e]
          rw [heq]
          simpa using ((hasDerivAt_id t).smul_const (e r)).add_const (r.insertNth 0 u')
        have hind_eq : (fun t : ℝ => (eFin.symm ⁻¹' stdSimplex (m + 1)).indicator
            (fun p => fderiv ℝ g (eFin.symm p) (e r)) (t, u')) =
            (Set.Icc 0 b).indicator (fun t : ℝ => deriv (fun s => g (r.insertNth s u')) t) := by
          ext t
          by_cases ht : t ∈ Set.Icc 0 b
          · rw [Set.indicator_of_mem ((hmem_iff t).mpr ht), Set.indicator_of_mem ht, heFin_symm]
            have hmemV : r.insertNth t u' ∈ V := hsub ((hmem_iff t).mpr ht)
            exact ((hg_diff (r.insertNth t u') hmemV).hasFDerivAt.comp_hasDerivAt t (hlin_d t)).deriv.symm
          · rw [Set.indicator_of_notMem (fun h => ht ((hmem_iff t).mp h)), Set.indicator_of_notMem ht]
        rw [hind_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hb]
        have hpath_diff : ∀ t ∈ Set.uIcc 0 b, DifferentiableAt ℝ (fun s => g (r.insertNth s u')) t := by
          intro t ht
          rw [Set.uIcc_of_le hb] at ht
          have hmemV : r.insertNth t u' ∈ V := hsub ((hmem_iff t).mpr ht)
          exact ((hg_diff (r.insertNth t u') hmemV).hasFDerivAt.comp_hasDerivAt t (hlin_d t)).differentiableAt
        have hderiv_eqOn : Set.EqOn (fun t : ℝ => deriv (fun s => g (r.insertNth s u')) t)
            (fun t => fderiv ℝ g (r.insertNth t u') (e r)) (Set.uIcc 0 b) := by
          intro t ht
          rw [Set.uIcc_of_le hb] at ht
          have hmemV : r.insertNth t u' ∈ V := hsub ((hmem_iff t).mpr ht)
          exact ((hg_diff (r.insertNth t u') hmemV).hasFDerivAt.comp_hasDerivAt t (hlin_d t)).deriv
        have hint_iv : IntervalIntegrable (deriv (fun s => g (r.insertNth s u'))) volume 0 b := by
          have hins_cont : Continuous (fun t : ℝ => r.insertNth (α := fun _ => ℝ) t u') := by
            refine continuous_pi fun k => ?_
            by_cases hk : k = r
            · subst hk; simp only [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
              simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
          have hcont_t : ContinuousOn (fun t : ℝ => fderiv ℝ g (r.insertNth t u') (e r)) (Set.uIcc 0 b) := by
            refine hderiv_cont.comp hins_cont.continuousOn fun t ht => ?_
            rw [Set.uIcc_of_le hb] at ht
            exact hsub ((hmem_iff t).mpr ht)
          exact (hcont_t.congr hderiv_eqOn).intervalIntegrable
        exact intervalIntegral.integral_deriv_eq_sub hpath_diff hint_iv
      · rw [Set.indicator_of_notMem hu']
        have hzero : ∀ t : ℝ, (eFin.symm ⁻¹' stdSimplex (m + 1)).indicator
            (fun p => fderiv ℝ g (eFin.symm p) (e r)) (t, u') = 0 := by
          intro t
          refine Set.indicator_of_notMem (fun hmem => hu' ?_) _
          simp only [Set.mem_preimage, heFin_symm, OMA.S_wp_hodge_conjecture.stdSimplex] at hmem
          refine ⟨fun a => by simpa using hmem.1 (r.succAbove a), ?_⟩
          have hsum := hmem.2
          rw [Fin.sum_univ_succAbove _ r] at hsum
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum
          have ht0 : 0 ≤ t := by simpa using hmem.1 r
          linarith
        simp [hzero]
    simp_rw [hinner]
    rw [integral_indicator (measurableSet_stdSimplex m)]
    have hcont1 : ContinuousOn (fun u' : Param m => g (r.insertNth (1 - ∑ i : Fin m, u' i) u')) (stdSimplex m) := by
      have hins1 : Continuous (fun u' : Param m => r.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin m, u' i) u') := by
        refine continuous_pi fun k => ?_
        by_cases hk : k = r
        · subst hk
          simp only [Fin.insertNth_apply_same]
          exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_apply a
      refine hg_cd.continuousOn.comp hins1.continuousOn fun u' hu' => hsub ?_
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = r
        · subst hk; simp [sub_nonneg.mpr hu'.2]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [hu'.1 a]
      · rw [Fin.sum_univ_succAbove _ r]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        linarith
    have hcont2 : ContinuousOn (fun u' : Param m => g (r.insertNth 0 u')) (stdSimplex m) := by
      refine hg_cd.continuousOn.comp (contDiff_faceMap m r.succ).continuous.continuousOn fun u' hu' =>
        hsub (faceMap_mapsTo_stdSimplex r.succ hu')
    rw [integral_sub
      (hcont1.integrableOn_compact (isCompact_stdSimplex' m))
      (hcont2.integrableOn_compact (isCompact_stdSimplex' m))]
    rw [integral_upper_face_eq r g]
    rfl
  have hsum_eval : ∑ r : Fin (m + 1), ∫ u in stdSimplex (m + 1),
        ((-1 : ℂ) ^ r.val) * fderiv ℝ (fun x => α x (r.removeNth e)) u (e r) =
      (∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.val) *
        ∫ w in stdSimplex m, α (faceMap m 0 w) (r.removeNth e)) +
      (∑ r : Fin (m + 1), ((-1 : ℂ) ^ (r.val + 1)) *
        ∫ w in stdSimplex m, α (faceMap m r.succ w) (r.removeNth e)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, hterm_eval r, pow_succ]
    ring
  rw [hsum_eval]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul]
    have hint_face0 : ∀ r : Fin (m + 1),
        IntegrableOn (fun w => ((-1 : ℂ) ^ r.val) * α (faceMap m 0 w) (r.removeNth e))
          (OMA.S_wp_hodge_conjecture.stdSimplex m) volume := by
      intro r
      have hcont : ContinuousOn (fun w => ((-1 : ℂ) ^ r.val) * α (faceMap m 0 w) (r.removeNth e))
          (OMA.S_wp_hodge_conjecture.stdSimplex m) :=
        continuousOn_const.mul
          (((ContinuousAlternatingMap.apply ℝ (Param (m + 1)) ℂ (r.removeNth e)).continuous.comp_continuousOn
            hα.continuousOn).comp (contDiff_faceMap m 0).continuous.continuousOn
            fun w hw => hsub (faceMap_mapsTo_stdSimplex 0 hw))
      exact hcont.integrableOn_compact (isCompact_stdSimplex' m)
    have hpull : ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.val) *
          ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex m, α (faceMap m 0 w) (r.removeNth e) =
        ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex m,
          ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.val) * α (faceMap m 0 w) (r.removeNth e) := by
      rw [integral_finsetSum _ fun r _ => hint_face0 r]
      refine Finset.sum_congr rfl fun r _ => (integral_const_mul _ _).symm
    rw [hpull]
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun w _ => ?_
    have hexp := alt_sub_basis_expand (α (faceMap m 0 w))
    have hcast : ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.val) * α (faceMap m 0 w) (r.removeNth e) =
        ∑ r : Fin (m + 1), ((-1 : ℚ) ^ r.val : ℂ) * α (faceMap m 0 w) (r.removeNth e) := by
      refine Finset.sum_congr rfl fun r _ => ?_; push_cast; rfl
    rw [hcast, ← hexp]
    congr 1; funext b
    exact (fderiv_faceMap_zero w b).symm
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    · simp [Fin.val_succ]
    · refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun w _ => ?_
      congr 1; funext b
      exact (fderiv_faceMap_succ r w b).symm

-- Smoothness of pullbackForm via alternatization projection on ContinuousMultilinearMap

private def altProjMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ) : E [⋀^Fin m]→L[ℝ] ℂ :=
  AlternatingMap.mkContinuous
    { toFun := fun v =>
        ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)
      map_update_add' := fun v i x y => by
        have hsum : ∀ σ : Equiv.Perm (Fin m),
            M (Function.update v i (x + y) ∘ σ) =
              M (Function.update v i x ∘ σ) + M (Function.update v i y ∘ σ) := fun σ => by
          have hu : ∀ z : E, Function.update v i z ∘ σ = Function.update (v ∘ σ) (σ.symm i) z := by
            intro z; ext k
            by_cases hk : k = σ.symm i
            · subst hk; simp
            · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
              simp [hk, hne]
          rw [hu, hu, hu, M.map_update_add]
        simp_rw [hsum, smul_add, Finset.sum_add_distrib, smul_add]
      map_update_smul' := fun v i c x => by
        have hsum : ∀ σ : Equiv.Perm (Fin m),
            M (Function.update v i (c • x) ∘ σ) = c • M (Function.update v i x ∘ σ) := fun σ => by
          have hu : ∀ z : E, Function.update v i z ∘ σ = Function.update (v ∘ σ) (σ.symm i) z := by
            intro z; ext k
            by_cases hk : k = σ.symm i
            · subst hk; simp
            · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
              simp [hk, hne]
          rw [hu, hu, M.map_update_smul]
        simp_rw [hsum, smul_comm (_ : ℤ) c, ← Finset.smul_sum, smul_comm ((Nat.factorial m : ℝ)⁻¹) c]
      map_eq_zero_of_eq' := fun v i j hv hij => by
        have hsum : ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ) = 0 := by
          let τ : Equiv.Perm (Fin m) := Equiv.swap i j
          have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
          have hvτ : v ∘ τ = v := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [τ, hv]
            · by_cases hkj : k = j
              · subst hkj; simp [τ, hv]
              · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hneg : ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ) =
              -(∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)) := by
            conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hcomp : v ∘ ⇑(τ * σ) = v ∘ σ := by
              ext k; change v (τ (σ k)) = v (σ k); exact congrFun hvτ (σ k)
            change (Equiv.Perm.sign (τ * σ) : ℤ) • M (v ∘ ⇑(τ * σ)) = -((Equiv.Perm.sign σ : ℤ) • M (v ∘ σ))
            rw [hcomp, map_mul, hτ]
            simp
          have h2 : (2 : ℂ) * ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ) = 0 := by
            linear_combination hneg
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hsum, smul_zero] }
    ‖M‖
    (fun v => by
      change ‖((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)‖ ≤ ‖M‖ * ∏ i : Fin m, ‖v i‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))]
      have htri : ‖∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)‖ ≤
          ∑ σ : Equiv.Perm (Fin m), ‖M‖ * ∏ i : Fin m, ‖v i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        have hsign : ‖(Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)‖ = ‖M (v ∘ σ)‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        have hle := M.le_opNorm (v ∘ σ)
        have hprod : ∏ i : Fin m, ‖(v ∘ σ) i‖ = ∏ i : Fin m, ‖v i‖ :=
          Equiv.prod_comp σ (fun i => ‖v i‖)
        rwa [hprod] at hle
      have hsum_const : ∑ _σ : Equiv.Perm (Fin m), ‖M‖ * ∏ i : Fin m, ‖v i‖ =
          (Nat.factorial m : ℝ) * (‖M‖ * ∏ i : Fin m, ‖v i‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      calc (Nat.factorial m : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ)‖
          ≤ (Nat.factorial m : ℝ)⁻¹ * ((Nat.factorial m : ℝ) * (‖M‖ * ∏ i : Fin m, ‖v i‖)) :=
            mul_le_mul_of_nonneg_left (htri.trans_eq hsum_const) (inv_nonneg.mpr hfac_pos.le)
        _ = ‖M‖ * ∏ i : Fin m, ‖v i‖ := by field_simp [ne_of_gt hfac_pos])

private def altProjCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := altProjMap
      map_add' := fun M1 M2 => by
        ext v
        change ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) • (M1 (v ∘ σ) + M2 (v ∘ σ)) =
          ((Nat.factorial m : ℝ)⁻¹) • (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M1 (v ∘ σ)) +
          ((Nat.factorial m : ℝ)⁻¹) • (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • M2 (v ∘ σ))
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext v
        change ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) • (c • M (v ∘ σ)) =
          c • (((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) • M (v ∘ σ))
        simp_rw [smul_comm (_ : ℤ) c, ← Finset.smul_sum, smul_comm ((Nat.factorial m : ℝ)⁻¹) c] }
    1
    (fun M => by
      rw [one_mul]
      change ‖altProjMap M‖ ≤ ‖M‖
      unfold altProjMap
      exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg M) _)

private lemma altProjCLM_of_alternating {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (α : E [⋀^Fin m]→L[ℝ] ℂ) :
    altProjCLM E m α.toContinuousMultilinearMap = α := by
  ext v
  change ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) • α (v ∘ σ) = α v
  have hterm : ∀ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • α (v ∘ σ) = α v := by
    intro σ
    have hperm : α (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • α v := α.toAlternatingMap.map_perm v σ
    rw [hperm, smul_smul]
    have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_zsmul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [inv_mul_cancel₀ hne, one_smul]

private def basisMLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (f : Fin m → Fin (Module.finrank ℝ E)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ :=
  let b := Module.finBasis ℝ E
  let c : Fin m → (E →L[ℝ] ℝ) := fun k => (b.coord (f k)).toContinuousLinearMap
  MultilinearMap.mkContinuous
    { toFun := fun v => ((∏ k : Fin m, c k (v k) : ℝ) : ℂ)
      map_update_add' := fun v i x y => by
        have hsplit : ∀ z : E,
            ∏ k : Fin m, c k (Function.update v i z k) =
              c i z * ∏ k ∈ Finset.univ.erase i, c k (v k) := by
          intro z
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hsplit (x + y), hsplit x, hsplit y, map_add, add_mul, Complex.ofReal_add]
      map_update_smul' := fun v i r x => by
        have hsplit : ∀ z : E,
            ∏ k : Fin m, c k (Function.update v i z k) =
              c i z * ∏ k ∈ Finset.univ.erase i, c k (v k) := by
          intro z
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hsplit (r • x), hsplit x, map_smul, smul_eq_mul, mul_assoc, Complex.ofReal_mul,
          Complex.real_smul] }
    (∏ k : Fin m, ‖c k‖)
    (fun v => by
      change ‖((∏ k : Fin m, c k (v k) : ℝ) : ℂ)‖ ≤ (∏ k : Fin m, ‖c k‖) * ∏ k : Fin m, ‖v k‖
      rw [Complex.norm_real, ← Finset.prod_mul_distrib, Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_
      simpa [Real.norm_eq_abs] using (c k).le_opNorm (v k))

private lemma mlm_apply_eq_sum_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ) (v : Fin m → E) :
    M v = ∑ f : Fin m → Fin (Module.finrank ℝ E),
      ((∏ k : Fin m, (Module.finBasis ℝ E).repr (v k) (f k) : ℝ) : ℂ) *
        M (fun k => Module.finBasis ℝ E (f k)) := by
  let b := Module.finBasis ℝ E
  have hv : v = fun k => ∑ i ∈ Finset.univ, b.repr (v k) i • b i := by
    ext k; exact (b.sum_repr (v k)).symm
  conv_lhs => rw [hv]
  change M.toMultilinearMap (fun k => ∑ i ∈ Finset.univ, b.repr (v k) i • b i) = _
  rw [M.toMultilinearMap.map_sum_finset]
  have hpi : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) =
      Finset.univ := by
    ext f; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [M.toMultilinearMap.map_smul_univ, Complex.real_smul]
  rfl

private lemma alt_eq_sum_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (α : E [⋀^Fin m]→L[ℝ] ℂ) :
    α = ∑ f : Fin m → Fin (Module.finrank ℝ E),
      let z := α (fun k => Module.finBasis ℝ E (f k))
      let e := altProjCLM E m (basisMLM m f)
      z.re • e + z.im • (Complex.I • e) := by
  let b := Module.finBasis ℝ E
  have hmlm : α.toContinuousMultilinearMap =
      ∑ f : Fin m → Fin (Module.finrank ℝ E),
        let z := α (fun k => b (f k))
        z.re • basisMLM m f + z.im • (Complex.I • basisMLM m f) := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [mlm_apply_eq_sum_basis α.toContinuousMultilinearMap v]
    simp only [sum_apply, add_apply, smul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    change ((∏ k, b.repr (v k) (f k) : ℝ) : ℂ) * α (fun k => b (f k)) =
      (α (fun k => b (f k))).re • ((∏ k, b.repr (v k) (f k) : ℝ) : ℂ) +
      (α (fun k => b (f k))).im • (Complex.I * ((∏ k, b.repr (v k) (f k) : ℝ) : ℂ))
    simp only [Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (α (fun k => b (f k)))]
    ring
  conv_lhs => rw [← altProjCLM_of_alternating α, hmlm, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_add, map_smul, map_smul]
  refine congrArg₂ (· + ·) rfl (congrArg ((α (fun k => b (f k))).im • ·) ?_)
  ext v
  change ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) • (Complex.I * basisMLM m f (v ∘ σ)) =
    Complex.I * (((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) • basisMLM m f (v ∘ σ))
  simp only [Complex.real_smul, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

private lemma contDiffOn_finset_prod {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} (I : Finset ι) {n : WithTop ℕ∞} {S : Set G} {f : ι → G → ℝ}
    (hf : ∀ i ∈ I, ContDiffOn ℝ n (f i) S) :
    ContDiffOn ℝ n (fun x => ∏ i ∈ I, f i x) S := by
  induction I using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a t hat ih =>
    have heq : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem contDiffOn_compContinuousLinearMap_alt {G E F : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {n : WithTop ℕ∞} {S : Set G}
    {α : G → F [⋀^Fin m]→L[ℝ] ℂ} {L : G → E →L[ℝ] F}
    (hα : ContDiffOn ℝ n α S) (hL : ContDiffOn ℝ n L S) :
    ContDiffOn ℝ n (fun x => (α x).compContinuousLinearMap (L x)) S := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  have hcoeff : ∀ fE : Fin m → Fin (Module.finrank ℝ E),
      ContDiffOn ℝ n (fun x => ((α x).compContinuousLinearMap (L x)) (fun k => bE (fE k))) S := by
    intro fE
    have hsum : ContDiffOn ℝ n
        (fun x => ∑ fF : Fin m → Fin (Module.finrank ℝ F),
          ((∏ k : Fin m, bF.repr (L x (bE (fE k))) (fF k) : ℝ) : ℂ) *
            α x (fun k => bF (fF k))) S := by
      refine ContDiffOn.sum fun fF _ => ?_
      have hprod : ContDiffOn ℝ n
          (fun x => ∏ k : Fin m, bF.repr (L x (bE (fE k))) (fF k)) S := by
        refine contDiffOn_finset_prod Finset.univ fun k _ => ?_
        have hcoord : ContDiff ℝ n (bF.coord (fF k)).toContinuousLinearMap :=
          (bF.coord (fF k)).toContinuousLinearMap.contDiff
        exact hcoord.comp_contDiffOn (hL.clm_apply contDiffOn_const)
      have hprodC : ContDiffOn ℝ n
          (fun x => ((∏ k : Fin m, bF.repr (L x (bE (fE k))) (fF k) : ℝ) : ℂ)) S :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn hprod
      have hval : ContDiffOn ℝ n (fun x => α x (fun k => bF (fF k))) S :=
        (ContinuousAlternatingMap.apply ℝ F ℂ (fun k => bF (fF k))).contDiff.comp_contDiffOn hα
      exact hprodC.mul hval
    refine hsum.congr fun x _ => ?_
    exact mlm_apply_eq_sum_basis (α x).toContinuousMultilinearMap (fun k => L x (bE (fE k)))
  have hfull : ContDiffOn ℝ n
      (fun x => ∑ fE : Fin m → Fin (Module.finrank ℝ E),
        ((((α x).compContinuousLinearMap (L x)) (fun k => bE (fE k))).re •
          altProjCLM E m (basisMLM m fE) +
        (((α x).compContinuousLinearMap (L x)) (fun k => bE (fE k))).im •
          (Complex.I • altProjCLM E m (basisMLM m fE)))) S := by
    refine ContDiffOn.sum fun fE _ => ?_
    have hre : ContDiffOn ℝ n
        (fun x => (((α x).compContinuousLinearMap (L x)) (fun k => bE (fE k))).re) S :=
      Complex.reCLM.contDiff.comp_contDiffOn (hcoeff fE)
    have him : ContDiffOn ℝ n
        (fun x => (((α x).compContinuousLinearMap (L x)) (fun k => bE (fE k))).im) S :=
      Complex.imCLM.contDiff.comp_contDiffOn (hcoeff fE)
    exact (hre.smul contDiffOn_const).add (him.smul contDiffOn_const)
  exact hfull.congr fun x _ => alt_eq_sum_basis ((α x).compContinuousLinearMap (L x))

theorem contDiff_pullbackForm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {r : ℕ}
    {Φ : E → F} {η : AmbientForm F m}
    (hΦ : ContDiff ℝ (r + 1 : ℕ) Φ) (hη : ContDiff ℝ r η) :
    ContDiff ℝ r (pullbackForm Φ η) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_compContinuousLinearMap_alt
    (hη.comp (hΦ.of_le (by norm_cast; omega))).contDiffOn
    (hΦ.fderiv_right (by norm_cast)).contDiffOn

-- Local and global Stokes' theorems for smooth simplices and chains

theorem simplexPeriodE_extDeriv_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {U : Set E} (hU : IsOpen U)
    (η : AmbientForm E m) (hη : ContDiffOn ℝ 2 η U)
    {s : Simplex (m + 1) E} (hs : IsSmoothSimplex s) (hsU : Set.range s ⊆ U) :
    simplexPeriodE (extDeriv η) s = periodE η (boundary m (Finsupp.single s 1)) := by
  obtain ⟨hg_cd, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
  let g := simplexExtension s
  let V : Set (Param (m + 1)) := g ⁻¹' U
  have hV : IsOpen V := hU.preimage (hg_cd 0).continuous
  have hsub : OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) ⊆ V := fun u hu => by
    change simplexExtension s u ∈ U
    have h1 := hg_eq (paramToBary u hu)
    have harg : (fun i : Fin (m + 1) => (paramToBary u hu).val i.succ) = u := by
      ext i; simp [paramToBary]
    rw [harg] at h1
    rw [h1]
    exact hsU ⟨paramToBary u hu, rfl⟩
  let α : AmbientForm (Param (m + 1)) m := pullbackForm g η
  have hα_cd : ContDiffOn ℝ 2 α V := by
    have h1 : ContDiffOn ℝ 2 (fun u => η (g u)) V :=
      hη.comp (hg_cd 2).contDiffOn (fun _ hu => hu)
    have h2 : ContDiffOn ℝ 2 (fderiv ℝ g) V :=
      ((hg_cd 3).fderiv_right (by norm_num)).contDiffOn
    exact contDiffOn_compContinuousLinearMap_alt h1 h2
  have hpb_ext : ∀ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (m + 1),
      extDeriv α u = (extDeriv η (g u)).compContinuousLinearMap (fderiv ℝ g u) := fun u hu =>
    extDeriv_pullback
      (((hη.of_le (by norm_num)).differentiableOn one_ne_zero (g u) (hsub hu)).differentiableAt
        (hU.mem_nhds (hsub hu)))
      ((hg_cd 2).contDiffAt)
      (by simp)
  have hlhs : simplexPeriodE (extDeriv η) s =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), extDeriv α u (fun i => Pi.single i (1 : ℝ)) := by
    unfold simplexPeriodE
    refine setIntegral_congr_fun (measurableSet_stdSimplex (m + 1)) fun u hu => ?_
    rw [hpb_ext u hu]
    rfl
  rw [hlhs, stokes_on_param_on hV hsub α hα_cd]
  rw [boundary, Finsupp.linearCombination_single, one_smul, periodE_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [periodE_single]
  congr 1
  · push_cast; rfl
  · have hface_sm : IsSmoothSimplex (simplexFace s i) := isSmoothSimplex_face hs i
    rw [simplexPeriodE_eq_of_eqOn η hface_sm (g ∘ faceMap m i) (fun t => by
      simp only [Function.comp_apply, faceMap_bary i t, simplexFace, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk]
      exact hg_eq (_root_.stdSimplex.map i.succAbove t))]
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun w _ => ?_
    have hfd : fderiv ℝ (g ∘ faceMap m i) w =
        (fderiv ℝ g (faceMap m i w)).comp (fderiv ℝ (faceMap m i) w) :=
      fderiv_comp w ((hg_cd 1).differentiable one_ne_zero _)
        ((contDiff_faceMap m i).differentiable (by simp) w)
    simp only [α, pullbackForm, Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd, ContinuousLinearMap.comp_apply]
    rfl

theorem periodE_extDeriv_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {U : Set E} (hU : IsOpen U)
    (η : AmbientForm E m) (hη : ContDiffOn ℝ 2 η U)
    {c : Chain (m + 1) E} (hcU : ChainIn U c) (hc : IsSmoothChain c) :
    periodE (extDeriv η) c = periodE η (boundary m c) := by
  have hsub : c ∈ Submodule.span ℚ
      {a : Chain (m + 1) E | ∃ s : Simplex (m + 1) E,
        IsSmoothSimplex s ∧ Set.range s ⊆ U ∧ a = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [show Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℚ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    have hne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨s, hc s hne, fun _ ⟨t, ht⟩ => ht ▸ hcU s hne t, rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, hsU, rfl⟩
    rw [periodE_single, Rat.cast_one, one_mul]
    exact simplexPeriodE_extDeriv_on hU η hη hs hsU
  · simp [periodE_zero]
  · intro x y _ _ hx hy
    rw [map_add, periodE_add, periodE_add, hx, hy]
  · intro q x _ hx
    rw [map_smul, periodE_smul, periodE_smul, hx]

theorem periodE_extDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (η : AmbientForm E m) (hη : ContDiff ℝ 2 η)
    {c : Chain (m + 1) E} (hc : IsSmoothChain c) :
    periodE (extDeriv η) c = periodE η (boundary m c) :=
  periodE_extDeriv_on isOpen_univ η hη.contDiffOn (fun _ _ _ => trivial) hc

end CWPart2


-- ==================== CW_Part3A_Topology ====================

namespace CWPart3A

open OMA.S_wp_hodge_conjecture CWPart2 Set Metric Filter
open scoped Classical BigOperators Topology ContDiff

lemma single_eq_smul_one {α : Type*} (x : α) (q : ℚ) :
    Finsupp.single x q = q • Finsupp.single x (1 : ℚ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma stdSimplex_map_val {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (t : BarySimplex a)
    (j : Fin (b + 1)) :
    (_root_.stdSimplex.map f t).val j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => f i = j), t.val i := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma stdSimplex_map_succAbove_self {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  rw [stdSimplex_map_val]
  have hempty : (Finset.univ.filter fun a : Fin (k + 1) => i.succAbove a = i) = ∅ := by
    ext a; simp [Fin.succAbove_ne]
  rw [hempty, Finset.sum_empty]

lemma stdSimplex_map_succAbove_hit {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k)
    (a : Fin (k + 1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  rw [stdSimplex_map_val]
  have hsing : (Finset.univ.filter fun b : Fin (k + 1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b; simp [(Fin.succAbove_right_injective (p := i)).eq_iff]
  rw [hsing, Finset.sum_singleton]

noncomputable def pushChain {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) :
    Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k E => f.comp s)

lemma pushChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (a : Chain k E) :
    pushChain g (pushChain f a) = pushChain (g.comp f) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

lemma pushChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain k E) :
    pushChain (ContinuousMap.id E) a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

lemma pushChain_congr_on_chainIn {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {A : Set E}
    {f g : C(E, F)} (hfg : EqOn f g A) {a : Chain k E} (ha : ChainIn A a) :
    pushChain f a = pushChain g a := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    ext t
    exact hfg (hs t)
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro q x _ hx; simp [map_smul, hx]

lemma boundary_pushChain {j : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) (a : Chain (j + 1) E) :
    boundary j (pushChain f a) = pushChain f (boundary j a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1

lemma chainIn_pushChain {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F))
    {A : Set E} {B : Set F} (hf : MapsTo f A B)
    {a : Chain k E} (ha : ChainIn A a) :
    ChainIn B (pushChain f a) := by
  intro s hs t
  have hsub := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs)
  rcases Finset.mem_image.mp hsub with ⟨s0, hs0, rfl⟩
  exact hf (ha s0 (Finsupp.mem_support_iff.mp hs0) t)

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (A : Set E) :
    ChainIn A (0 : Chain k E) := fun _ hs => absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a b : Chain k E} (ha : ChainIn A a) (hb : ChainIn A b) :
    ChainIn A (a + b) := by
  intro s hs t
  by_cases hsa : a s = 0
  · have hsb : b s ≠ 0 := by intro h0; apply hs; simp [hsa, h0]
    exact hb s hsb t
  · exact ha s hsa t

lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (-a) := by
  intro s hs t
  exact ha s (fun h0 => hs (by simp [h0])) t

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    (q : ℚ) {a : Chain k E} (ha : ChainIn A a) : ChainIn A (q • a) := by
  intro s hs t
  exact ha s (fun h0 => hs (by simp [h0])) t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {A : Set E}
    (I : Finset ι) (g : ι → Chain k E) (hg : ∀ i ∈ I, ChainIn A (g i)) :
    ChainIn A (∑ i ∈ I, g i) := by
  induction I using Finset.induction_on with
  | empty => simpa using chainIn_zero A
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact chainIn_add (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma predAbove_val_cases {k : ℕ} (p : Fin (k + 1)) (m : Fin (k + 2)) :
    (p.predAbove m).val = if m.val ≤ p.val then m.val else m.val - 1 := by
  by_cases h : p.castSucc < m
  · have hgt : ¬ m.val ≤ p.val := by
      have : p.val < m.val := h
      omega
    simp only [Fin.predAbove, h, ↓reduceDIte, hgt, ↓reduceIte, Fin.val_pred]
  · have hle : m.val ≤ p.val := by
      have : ¬ p.val < m.val := h
      omega
    simp only [Fin.predAbove, h, ↓reduceDIte, hle, ↓reduceIte]
    rfl

private lemma succAbove_val_cases {k : ℕ} (q : Fin (k + 2)) (i : Fin (k + 1)) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < q
  · have hlt : i.val < q.val := h
    simp only [Fin.succAbove, h, ↓reduceIte, hlt, Fin.val_castSucc]
  · have hge : ¬ i.val < q.val := fun hl => h hl
    simp only [Fin.succAbove, h, ↓reduceIte, hge, Fin.val_succ]

lemma fin_succAbove_comp_le {k : ℕ} {i : Fin (k + 2)} {j : Fin (k + 3)}
    (hij : i.castSucc < j) :
    j.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt hij)).succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, succAbove_val_cases, Fin.val_castSucc, Fin.val_pred]
  have hijv : i.val < j.val := hij
  split_ifs <;> omega

lemma sum_alt_fin_cancel {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin (k + 3) → Fin (k + 2) → M)
    (hswap : ∀ (i : Fin (k + 2)) (j : Fin (k + 3)) (hij : i.castSucc < j),
      f j i = f i.castSucc (j.pred (Fin.ne_zero_of_lt hij))) :
    ∑ j : Fin (k + 3), ∑ i : Fin (k + 2), ((-1 : ℚ) ^ (j.val + i.val)) • f j i = 0 := by
  let S1 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.castSucc < p.1)
  let S2 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => ¬ p.2.castSucc < p.1)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hsplit : ∑ j : Fin (k + 3), ∑ i : Fin (k + 2), ((-1 : ℚ) ^ (j.val + i.val)) • f j i =
      (∑ p ∈ S1, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2) +
      (∑ p ∈ S2, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2) := by
    rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hbij : ∑ p ∈ S1, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2 =
      - ∑ p ∈ S2, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S1) =>
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hlt2
      have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val < p.2.val := hlt2
      have h2 : p.2.val < p.1.val := hlt
      have h3 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
      omega
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1.2 = p2.2 := Fin.castSucc_injective _ (congr_arg Prod.fst heq)
      have h2 : p1.1 = p2.1 := by
        have hp := congr_arg Prod.snd heq
        have hs := congr_arg Fin.succ hp
        simpa [Fin.succ_pred] using hs
      exact Prod.ext h2 h1
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hq).2
      have hq1_lt : q.1.val < k + 2 := by
        have h1 : q.1.val ≤ q.2.val := hle
        omega
      let i : Fin (k + 2) := ⟨q.1.val, hq1_lt⟩
      let j : Fin (k + 3) := q.2.succ
      have hij : i.castSucc < j := by
        change q.1.val < q.2.val + 1
        have h1 : q.1.val ≤ q.2.val := hle
        omega
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      ext
      · rfl
      · simp [j]
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [hswap p.2 p.1 hlt]
      have hval : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (Fin.ne_zero_of_lt hlt)).val) + 1 := by
        have h1 : p.2.val < p.1.val := hlt
        simp only [Fin.val_castSucc, Fin.val_pred]
        omega
      rw [hval, pow_succ, mul_neg_one, neg_smul]
  rw [hbij, neg_add_cancel]

-- Part 3: Affine chains, cone operator, barycentric subdivision sd, and chain homotopy T

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def affBd (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private noncomputable def affCone {k m : ℕ} (b : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.lmapDomain ℚ ℚ fun v => Fin.cons b v

private lemma affBd_affBd (k m : ℕ) (c : AffChain (k + 2) m) :
    affBd k m (affBd (k + 1) m c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [single_eq_smul_one, map_smul, map_smul]
    suffices h : affBd k m (affBd (k + 1) m (Finsupp.single v 1)) = 0 by
      rw [h, smul_zero]
    simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
    have hrew : (∑ j : Fin (k + 3),
          ((-1 : ℚ) ^ j.val) • ∑ i : Fin (k + 2),
            Finsupp.single ((v ∘ j.succAbove) ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
        ∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
          ((-1 : ℚ) ^ (j.val + i.val)) • Finsupp.single (v ∘ (j.succAbove ∘ i.succAbove)) (1 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_smul_one, pow_add, mul_smul, Function.comp_assoc]
    rw [hrew]
    refine sum_alt_fin_cancel (fun j i => Finsupp.single (v ∘ (j.succAbove ∘ i.succAbove)) (1 : ℚ)) ?_
    intro i j hij
    rw [fin_succAbove_comp_le hij]

private lemma affBd_affCone_zero {m : ℕ} (b : BarySimplex m) (v : Fin 1 → BarySimplex m) :
    affBd 0 m (affCone b (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
  simp only [affCone, affBd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
    ext i; fin_cases i; rfl
  have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = fun _ => b := by
    ext i; fin_cases i; rfl
  rw [h0, h1]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, sub_eq_add_neg, ← Finsupp.single_neg]

private lemma affBd_affCone_succ {k m : ℕ} (b : BarySimplex m) (c : AffChain (k + 1) m) :
    affBd (k + 1) m (affCone b c) = c - affCone b (affBd k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hcone : affCone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
      simp [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hcone]
    simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
    rw [Fin.sum_univ_succ]
    have h0 : Fin.cons b v ∘ (0 : Fin (k + 3)).succAbove = v := by
      ext i; simp [Fin.succAbove_zero]
    rw [h0, Fin.val_zero, pow_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.cons b v ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · have h0' : i.succ.succAbove 0 = 0 := by
          apply Fin.ext; rw [succAbove_val_cases]; simp
        simp [h0']
      · intro r
        have hr' : i.succ.succAbove r.succ = (i.succAbove r).succ := by
          apply Fin.ext; simp only [Fin.val_succ, succAbove_val_cases]; split_ifs <;> omega
        simp [hr']
    rw [hi, Fin.val_succ, pow_succ, mul_neg_one, affCone, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, ← Finsupp.single_neg]

private noncomputable def barycenter {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    BarySimplex m :=
  ⟨fun r => ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨?_, ?_⟩
    · intro r
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun i _ => (v i).property.1 r)
    · rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r = (k + 1 : ℝ) := by
        have h1 : ∀ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r = 1 :=
          fun i => (v i).property.2
        simp [h1]
      rw [hsum, inv_mul_cancel₀ (by positivity)]⟩

noncomputable def sdAff (m : ℕ) : (k : ℕ) → AffChain k m →ₗ[ℚ] AffChain k m
  | 0 => LinearMap.id
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v =>
      affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1)))

lemma sdAff_zero_apply (m : ℕ) (c : AffChain 0 m) : sdAff m 0 c = c := rfl

lemma sdAff_succ_single (m k : ℕ) (v : Fin (k + 2) → BarySimplex m) :
    sdAff m (k + 1) (Finsupp.single v 1) =
      affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1))) := by
  simp [sdAff]

private lemma affBd_sdAff (m : ℕ) : ∀ (k : ℕ) (c : AffChain (k + 1) m),
    affBd k m (sdAff m (k + 1) c) = sdAff m k (affBd k m c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single, sdAff_zero_apply]
      have hbd : affBd 0 m (Finsupp.single v 1) =
          Finsupp.single (v ∘ (0 : Fin 2).succAbove) 1 -
          Finsupp.single (v ∘ (1 : Fin 2).succAbove) 1 := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two]
        simp [sub_eq_add_neg, ← Finsupp.single_neg]
      rw [hbd, map_sub, map_sub, affBd_affCone_zero, affBd_affCone_zero]
      abel
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single, affBd_affCone_succ, affBd_sdAff m k, affBd_affBd, map_zero, map_zero, sub_zero]

private noncomputable def TAff (m : ℕ) : (k : ℕ) → AffChain k m →ₗ[ℚ] AffChain (k + 1) m
  | 0 => 0
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v =>
      affCone (barycenter v)
        (sdAff m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
         TAff m k (affBd k m (Finsupp.single v 1)))

private lemma TAff_zero_apply (m : ℕ) (c : AffChain 0 m) : TAff m 0 c = 0 := rfl

private lemma TAff_succ_single (m k : ℕ) (v : Fin (k + 2) → BarySimplex m) :
    TAff m (k + 1) (Finsupp.single v 1) =
      affCone (barycenter v)
        (sdAff m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
         TAff m k (affBd k m (Finsupp.single v 1))) := by
  simp [TAff]

private lemma affBd_TAff_succ (m : ℕ) : ∀ (k : ℕ) (c : AffChain (k + 1) m),
    affBd (k + 1) m (TAff m (k + 1) c) + TAff m k (affBd k m c) =
      sdAff m (k + 1) c - c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (affBd 1 m (TAff m 1 x) + affBd 1 m (TAff m 1 y)) + (TAff m 0 (affBd 0 m x) + TAff m 0 (affBd 0 m y))
          = (affBd 1 m (TAff m 1 x) + TAff m 0 (affBd 0 m x)) +
            (affBd 1 m (TAff m 1 y) + TAff m 0 (affBd 0 m y)) := by abel
        _ = (sdAff m 1 x - x) + (sdAff m 1 y - y) := by rw [hx, hy]
        _ = (sdAff m 1 x + sdAff m 1 y) - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [TAff_succ_single, TAff_zero_apply, sub_zero, add_zero, affBd_affCone_succ, map_sub,
        affBd_sdAff m 0, sdAff_zero_apply, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (affBd (k + 2) m (TAff m (k + 2) x) + affBd (k + 2) m (TAff m (k + 2) y)) +
            (TAff m (k + 1) (affBd (k + 1) m x) + TAff m (k + 1) (affBd (k + 1) m y))
          = (affBd (k + 2) m (TAff m (k + 2) x) + TAff m (k + 1) (affBd (k + 1) m x)) +
            (affBd (k + 2) m (TAff m (k + 2) y) + TAff m (k + 1) (affBd (k + 1) m y)) := by abel
        _ = (sdAff m (k + 2) x - x) + (sdAff m (k + 2) y - y) := by rw [hx, hy]
        _ = (sdAff m (k + 2) x + sdAff m (k + 2) y) - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [TAff_succ_single, affBd_affCone_succ]
      have hvan : affBd (k + 1) m (sdAff m (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
          TAff m (k + 1) (affBd (k + 1) m (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBd_sdAff m (k + 1)]
        have hih := affBd_TAff_succ m k (affBd (k + 1) m (Finsupp.single v 1))
        rw [affBd_affBd, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hvan, map_zero, sub_zero]
      abel

-- Diameter contraction of barycentric subdivision on BarySimplex m
noncomputable def affDiam {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) =>
    dist (v p.1) (v p.2)

private lemma dist_le_affDiam {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma affDiam_nonneg {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

private lemma dist_barycenter_vertex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (j : Fin (k + 1)) :
    dist (barycenter v) (v j) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v := by
  change dist (barycenter v).val (v j).val ≤ _
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (affDiam_nonneg v))]
  intro r
  have h1 : (barycenter v).val r - (v j).val r =
      ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ((v i).val r - (v j).val r) := by
    simp only [barycenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne' : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hne']
    push_cast; ring
  rw [Pi.sub_apply, h1, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖ ≤ (k : ℝ) * affDiam v := by
    calc ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖
        = ‖∑ i ∈ Finset.univ.erase j, ((v i).val r - (v j).val r)‖ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_add]
      _ ≤ ∑ i ∈ Finset.univ.erase j, ‖(v i).val r - (v j).val r‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase j, affDiam v := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hd : dist ((v i).val r) ((v j).val r) ≤ dist (v i).val (v j).val :=
            dist_le_pi_dist (v i).val (v j).val r
          rw [← dist_eq_norm]
          exact hd.trans (dist_le_affDiam v i j)
      _ = (k : ℝ) * affDiam v := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc ((k : ℝ) + 1)⁻¹ * ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖
      ≤ ((k : ℝ) + 1)⁻¹ * ((k : ℝ) * affDiam v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity))
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v := by ring

private lemma dist_convex_comb_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (b x : BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hx : ∃ w : Fin (k + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ r, x.val r = ∑ i, w i * (v i).val r)
    (hb : ∀ i, dist b (v i) ≤ D) :
    dist b x ≤ D := by
  rcases hx with ⟨w, hw0, hw1, hxeq⟩
  change dist b.val x.val ≤ D
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hD]
  intro r
  have h1 : b.val r - x.val r = ∑ i : Fin (k + 1), w i * (b.val r - (v i).val r) := by
    rw [hxeq r, Finset.sum_congr rfl (fun i _ => mul_sub (w i) (b.val r) ((v i).val r)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [Pi.sub_apply, h1]
  calc ‖∑ i : Fin (k + 1), w i * (b.val r - (v i).val r)‖
      ≤ ∑ i : Fin (k + 1), ‖w i * (b.val r - (v i).val r)‖ := norm_sum_le _ _
    _ = ∑ i : Fin (k + 1), w i * ‖b.val r - (v i).val r‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Real.norm_of_nonneg (hw0 i)]
    _ ≤ ∑ i : Fin (k + 1), w i * D := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
        rw [← dist_eq_norm]
        exact (dist_le_pi_dist b.val (v i).val r).trans (hb i)
    _ = D := by rw [← Finset.sum_mul, hw1, one_mul]

lemma sdAff_support_props (m : ℕ) : ∀ (k : ℕ) (v : Fin (k + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex m), w ∈ (sdAff m k (Finsupp.single v 1)).support →
    (∀ j : Fin (k + 1), ∃ lam : Fin (k + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∀ r, (w j).val r = ∑ i, lam i * (v i).val r) ∧
    affDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v
  | 0, v, w, hw => by
    have hweq : w = v := by
      have h1 : w ∈ (Finsupp.single v (1 : ℚ)).support := by simpa [sdAff] using hw
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    subst hweq
    refine ⟨fun j => ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun r => by
      fin_cases j; simp⟩, ?_⟩
    have hd0 : affDiam w = 0 := by
      unfold affDiam
      have hle : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 1 × Fin 1 => dist (w p.1) (w p.2)) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro p _
        have : p.1 = p.2 := Subsingleton.elim p.1 p.2
        rw [this, dist_self]
      exact le_antisymm hle (affDiam_nonneg w)
    simp [hd0]
  | k + 1, v, w, hw => by
    have hw_cone : w ∈ (affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1)))).support := by
      simpa [sdAff] using hw
    have hsub := Finsupp.mapDomain_support hw_cone
    rcases Finset.mem_image.mp hsub with ⟨w0, hw0_supp, rfl⟩
    have hbd_eq : sdAff m k (affBd k m (Finsupp.single v 1)) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • sdAff m k (Finsupp.single (v ∘ i.succAbove) 1) := by
      simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_smul_one, map_smul]
    rw [hbd_eq] at hw0_supp
    have hex_i : ∃ i : Fin (k + 2), w0 ∈ (sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)).support := by
      by_contra hall
      have h0 : (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)) w0 = 0 := by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : w0 ∉ (sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)).support := fun h => hall ⟨i, h⟩
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
      exact (Finsupp.mem_support_iff.mp hw0_supp) h0
    rcases hex_i with ⟨i0, hi0⟩
    obtain ⟨hcvx0, hdiam0⟩ := sdAff_support_props m k (v ∘ i0.succAbove) w0 hi0
    have hcvx_w0 : ∀ j : Fin (k + 1), ∃ lam : Fin (k + 2) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
        ∀ r, (w0 j).val r = ∑ i, lam i * (v i).val r := by
      intro j
      rcases hcvx0 j with ⟨lam0, hlam0_nn, hlam0_sum, hlam0_eq⟩
      let lam : Fin (k + 2) → ℝ := Fin.insertNth (α := fun _ => ℝ) i0 (0 : ℝ) lam0
      refine ⟨lam, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i0
        · subst hi; simp [lam]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
          simpa [lam] using hlam0_nn a
      · rw [Fin.sum_univ_succAbove _ i0]
        simp [lam, hlam0_sum]
      · intro r
        rw [Fin.sum_univ_succAbove _ i0]
        simpa [lam] using hlam0_eq r
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · refine ⟨fun _ => ((k + 2 : ℝ)⁻¹), fun _ => inv_nonneg.mpr (by positivity), ?_, ?_⟩
        · have hne : (k : ℝ) + 2 ≠ 0 := by positivity
          have hcard : ∑ _i : Fin (k + 2), ((k : ℝ) + 2)⁻¹ = ((k + 2 : ℕ) : ℝ) * ((k : ℝ) + 2)⁻¹ := by
            simp
          rw [hcard]
          push_cast
          exact mul_inv_cancel₀ hne
        · intro r
          simp only [Fin.cons_zero, barycenter]
          rw [← Finset.mul_sum]
          congr 1
          push_cast
          ring
      · intro j'
        exact hcvx_w0 j'
    · have hdiam_eq : affDiam (Fin.cons (barycenter v) w0) =
          Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (k + 2) × Fin (k + 2) =>
            dist (Fin.cons (α := fun _ => BarySimplex m) (barycenter v) w0 p.1)
              (Fin.cons (α := fun _ => BarySimplex m) (barycenter v) w0 p.2)) := rfl
      rw [hdiam_eq, Finset.sup'_le_iff]
      intro p _
      have hface_diam : affDiam (v ∘ i0.succAbove) ≤ affDiam v := by
        unfold affDiam
        rw [Finset.sup'_le_iff]
        intro q _
        exact dist_le_affDiam v (i0.succAbove q.1) (i0.succAbove q.2)
      have hfrac_le : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hbary_w0 : ∀ j : Fin (k + 1),
          dist (barycenter v) (w0 j) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * affDiam v := by
        intro j
        refine dist_convex_comb_le v (barycenter v) (w0 j)
          (mul_nonneg (by positivity) (affDiam_nonneg v)) (hcvx_w0 j) fun i => ?_
        exact dist_barycenter_vertex v i
      rcases p with ⟨p1, p2⟩
      refine Fin.cases ?_ ?_ p1
      · refine Fin.cases ?_ ?_ p2
        · simp only [Fin.cons_zero, dist_self]
          exact mul_nonneg (by positivity) (affDiam_nonneg v)
        · intro j2
          simpa only [Fin.cons_zero, Fin.cons_succ] using hbary_w0 j2
      · intro j1
        refine Fin.cases ?_ ?_ p2
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [dist_comm]
          exact hbary_w0 j1
        · intro j2
          simp only [Fin.cons_succ]
          calc dist (w0 j1) (w0 j2)
              ≤ affDiam w0 := dist_le_affDiam w0 j1 j2
            _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam (v ∘ i0.succAbove) := hdiam0
            _ ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * affDiam v :=
                mul_le_mul hfrac_le hface_diam (affDiam_nonneg _) (by positivity)

-- Affine simplices inside BarySimplex m and bridge to singular chains

noncomputable def affSimp {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) :=
  { toFun := fun t =>
      ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
        refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r = t.val i := fun i => by
          rw [← Finset.mul_sum, (v i).property.2, mul_one]
        simp [h1, t.property.2]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun r => continuous_finsetSum _ fun i _ => ?_) _
      exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const }

lemma affSimp_val {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimp v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

lemma affSimp_vertex {k : ℕ} :
    affSimp (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      ContinuousMap.id (BarySimplex k) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext r
  rw [affSimp_val]
  change ∑ i : Fin (k + 1), t.val i * (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) r = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [Pi.single_eq_of_ne (Ne.symm hir)]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma affSimp_comp_vertex {k m : ℕ} (f : Fin (k + 1) → Fin (m + 1)) :
    affSimp (fun i => _root_.stdSimplex.vertex (S := ℝ) (f i)) =
      ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext j
  rw [affSimp_val]
  dsimp only [ContinuousMap.coe_mk]
  rw [stdSimplex_map_val, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  change t.val i * (Pi.single (f i) (1 : ℝ) : Fin (m + 1) → ℝ) j = if f i = j then t.val i else 0
  by_cases h : f i = j
  · subst h; simp
  · simp [h]

private lemma simplexFace_affSimp {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimp v) i = affSimp (v ∘ i.succAbove) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext r
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimp_val]
  rw [Fin.sum_univ_succAbove _ i]
  simp [stdSimplex_map_succAbove_self, stdSimplex_map_succAbove_hit]

lemma affSimp_dist_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t1 t2 : BarySimplex k) : dist (affSimp v t1) (affSimp v t2) ≤ affDiam v := by
  have h1 : ∀ t : BarySimplex k, ∀ j : Fin (k + 1), dist (v j) (affSimp v t) ≤ affDiam v := fun t j =>
    dist_convex_comb_le v (v j) (affSimp v t) (affDiam_nonneg v)
      ⟨t.val, t.property.1, t.property.2, fun _ => rfl⟩ (fun i => dist_le_affDiam v j i)
  refine dist_convex_comb_le v (affSimp v t1) (affSimp v t2) (affDiam_nonneg v)
    ⟨t2.val, t2.property.1, t2.property.2, fun _ => rfl⟩ (fun j => ?_)
  rw [dist_comm]
  exact h1 t1 j

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.lmapDomain ℚ ℚ affSimp

private lemma boundary_toChain {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBd k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [toChain, boundary, affBd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simplexFace_affSimp]

-- Singular barycentric subdivision sd and chain homotopy sdHom on any space E
noncomputable def sd (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    pushChain s (toChain (sdAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))

noncomputable def sdHom (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    pushChain s (toChain (TAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))

lemma pushChain_affSimp_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) (c : AffChain k m) :
    pushChain ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ (toChain c) =
      toChain (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [pushChain, toChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    apply ContinuousMap.ext; intro t
    apply Subtype.ext; funext j
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex_map_val, affSimp_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, stdSimplex_map_val]
    rw [Finset.mul_sum]

private lemma barycenter_comp_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (v : Fin (k + 1) → BarySimplex m) :
    barycenter (_root_.stdSimplex.map f ∘ v) = _root_.stdSimplex.map f (barycenter v) := by
  apply Subtype.ext
  funext j
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (_root_.stdSimplex.map f (v i)).val j =
    (_root_.stdSimplex.map f (barycenter v)).val j
  simp only [stdSimplex_map_val]
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ∑ a ∈ Finset.univ.filter (fun a => f a = j), (v i).val a =
    ∑ a ∈ Finset.univ.filter (fun a => f a = j), ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).val a
  rw [Finset.sum_comm, Finset.mul_sum]

lemma sdAff_natural {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) (sdAff m k c) =
        sdAff r k (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c)
  | 0, c => by simp [sdAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun w : Fin (k + 2) → BarySimplex m => _root_.stdSimplex.map f ∘ w)
          (Finsupp.single v 1) = Finsupp.single (_root_.stdSimplex.map f ∘ v) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, sdAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain k m),
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) (affCone b d) =
            affCone (_root_.stdSimplex.map f b)
              (Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w)
            (affBd k m (Finsupp.single v 1)) =
          affBd k r (Finsupp.single (_root_.stdSimplex.map f ∘ v) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, barycenter_comp_map, sdAff_natural f k, hbd_nat]

private lemma TAff_natural {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) (TAff m k c) =
        TAff r k (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c)
  | 0, c => by simp [TAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [TAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun w : Fin (k + 2) → BarySimplex m => _root_.stdSimplex.map f ∘ w)
          (Finsupp.single v 1) = Finsupp.single (_root_.stdSimplex.map f ∘ v) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, TAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain (k + 1) m),
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) (affCone b d) =
            affCone (_root_.stdSimplex.map f b)
              (Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w)
            (affBd k m (Finsupp.single v 1)) =
          affBd k r (Finsupp.single (_root_.stdSimplex.map f ∘ v) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, barycenter_comp_map]
      congr 1
      rw [map_sub, map_sub, sdAff_natural f (k + 1), TAff_natural f k, hlmap, hbd_nat]

lemma sd_single_push {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (f : Fin (k + 1) → Fin (m + 1)) :
    sd k (Finsupp.single (s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) 1) =
      pushChain s (toChain (sdAff m k (Finsupp.single (fun i => _root_.stdSimplex.vertex (f i)) 1))) := by
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  rw [← pushChain_comp, pushChain_affSimp_map, sdAff_natural f k]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcomp : _root_.stdSimplex.map f ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      fun i => _root_.stdSimplex.vertex (f i) := by
    ext i r; simp [_root_.stdSimplex.map_vertex]
  rw [hcomp]

lemma sdHom_single_push {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (f : Fin (k + 1) → Fin (m + 1)) :
    sdHom k (Finsupp.single (s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) 1) =
      pushChain s (toChain (TAff m k (Finsupp.single (fun i => _root_.stdSimplex.vertex (f i)) 1))) := by
  simp only [sdHom, Finsupp.linearCombination_single, one_smul]
  rw [← pushChain_comp, pushChain_affSimp_map, TAff_natural f k]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcomp : _root_.stdSimplex.map f ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      fun i => _root_.stdSimplex.vertex (f i) := by
    ext i r; simp [_root_.stdSimplex.map_vertex]
  rw [hcomp]

lemma boundary_sd {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain (k + 1) E) :
    boundary k (sd (k + 1) a) = sd k (boundary k a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [sd, Finsupp.linearCombination_single, one_smul]
    rw [boundary_pushChain, boundary_toChain, affBd_sdAff]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, affBd]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul]
    conv_rhs =>
      rw [single_eq_smul_one, map_smul]
    congr 1
    rw [one_smul]
    simpa only [Function.comp_def, sd, simplexFace, Finsupp.linearCombination_single, one_smul] using
      (sd_single_push s i.succAbove).symm

lemma boundary_sdHom_zero {E : Type*} [TopologicalSpace E] (a : Chain 0 E) :
    boundary 0 (sdHom 0 a) = sd 0 a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [sdHom, sd, TAff, sdAff, Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply,
      LinearMap.id_apply, map_zero, toChain, pushChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, affSimp_vertex]
    simp

lemma boundary_sdHom_succ {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain (k + 1) E) :
    boundary (k + 1) (sdHom (k + 1) a) + sdHom k (boundary k a) = sd (k + 1) a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc (boundary (k + 1) (sdHom (k + 1) x) + boundary (k + 1) (sdHom (k + 1) y)) +
          (sdHom k (boundary k x) + sdHom k (boundary k y))
        = (boundary (k + 1) (sdHom (k + 1) x) + sdHom k (boundary k x)) +
          (boundary (k + 1) (sdHom (k + 1) y) + sdHom k (boundary k y)) := by abel
      _ = (sd (k + 1) x - x) + (sd (k + 1) y - y) := by rw [hx, hy]
      _ = (sd (k + 1) x + sd (k + 1) y) - (x + y) := by abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have h1 : boundary (k + 1) (sdHom (k + 1) (Finsupp.single s 1)) =
        pushChain s (toChain (affBd (k + 1) (k + 1) (TAff (k + 1) (k + 1)
          (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))) := by
      simp only [sdHom, Finsupp.linearCombination_single, one_smul]
      rw [boundary_pushChain, boundary_toChain]
    have h2 : sdHom k (boundary k (Finsupp.single s 1)) =
        pushChain s (toChain (TAff (k + 1) k (affBd k (k + 1)
          (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))) := by
      simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, affBd]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [single_eq_smul_one, map_smul]
      conv_rhs => rw [single_eq_smul_one, map_smul, map_smul, map_smul]
      congr 1
      exact sdHom_single_push s i.succAbove
    rw [h1, h2, ← map_add, ← map_add, affBd_TAff_succ, map_sub, map_sub]
    have hs_eq : pushChain s (toChain (Finsupp.single (fun i => _root_.stdSimplex.vertex i) (1 : ℚ))) =
        Finsupp.single s 1 := by
      simp only [toChain, pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, affSimp_vertex]
      rfl
    have hsd_eq : pushChain s (toChain (sdAff (k + 1) (k + 1)
        (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1))) =
        sd (k + 1) (Finsupp.single s 1) := by
      simp [sd]
    rw [hs_eq, hsd_eq]

lemma chainIn_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (sd k a) := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [sd, Finsupp.linearCombination_single, one_smul]
    exact chainIn_pushChain s (A := Set.univ) (fun t _ => hs t) (fun _ _ _ => Set.mem_univ _)
  · simpa using chainIn_zero A
  · intro x y _ _ hx hy; rw [map_add]; exact chainIn_add hx hy
  · intro q x _ hx; rw [map_smul]; exact chainIn_smul q hx

lemma chainIn_sdHom {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (sdHom k a) := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [sdHom, Finsupp.linearCombination_single, one_smul]
    exact chainIn_pushChain s (A := Set.univ) (fun t _ => hs t) (fun _ _ _ => Set.mem_univ _)
  · simpa using chainIn_zero A
  · intro x y _ _ hx hy; rw [map_add]; exact chainIn_add hx hy
  · intro q x _ hx; rw [map_smul]; exact chainIn_smul q hx

private lemma barycenter_comp_affSimp {k m r : ℕ} (v0 : Fin (m + 1) → BarySimplex r)
    (w : Fin (k + 1) → BarySimplex m) :
    barycenter (fun i => affSimp v0 (w i)) = affSimp v0 (barycenter w) := by
  ext j
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ∑ a : Fin (m + 1), (w i).val a * (v0 a).val j =
    ∑ a : Fin (m + 1), (((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (w i).val a) * (v0 a).val j
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, mul_assoc]

lemma sdAff_natural_affSimp {m r : ℕ} (v0 : Fin (m + 1) → BarySimplex r) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) (sdAff m k c) =
        sdAff r k (Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) c)
  | 0, c => by simp [sdAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun u : Fin (k + 2) → BarySimplex m => affSimp v0 ∘ u)
          (Finsupp.single w 1) = Finsupp.single (affSimp v0 ∘ w) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, sdAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain k m),
          Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u) (affCone b d) =
            affCone (affSimp v0 b)
              (Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single u q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u)
            (affBd k m (Finsupp.single w 1)) =
          affBd k r (Finsupp.single (affSimp v0 ∘ w) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, ← barycenter_comp_affSimp v0 w, sdAff_natural_affSimp v0 k, hbd_nat]
      rfl

lemma sd_iter_single_support {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) : ∀ (N : ℕ) (σ : Simplex k E),
      σ ∈ ((sd k)^[N] (Finsupp.single s 1)).support →
      ∃ v : Fin (k + 1) → BarySimplex k,
        σ = s.comp (affSimp v) ∧
        affDiam v ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ N *
          affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i)
  | 0, σ, hσ => by
    have heq : σ = s := by simpa using hσ
    subst heq
    refine ⟨fun i => _root_.stdSimplex.vertex i, ?_, by simp⟩
    rw [affSimp_vertex]
    rfl
  | N + 1, σ, hσ => by
    rw [Function.iterate_succ_apply'] at hσ
    let prev := (sd k)^[N] (Finsupp.single s 1)
    have hsum_eq : sd k prev = ∑ τ ∈ prev.support, (prev τ) • sd k (Finsupp.single τ 1) := by
      conv_lhs => rw [← Finsupp.sum_single prev, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [single_eq_smul_one, map_smul]
    rw [hsum_eq] at hσ
    have hex_τ : ∃ τ ∈ prev.support, σ ∈ (sd k (Finsupp.single τ 1)).support := by
      by_contra hall
      have h0 : (∑ τ ∈ prev.support, (prev τ) • sd k (Finsupp.single τ 1)) σ = 0 := by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hnot : σ ∉ (sd k (Finsupp.single τ 1)).support := fun h => hall ⟨τ, hτ, h⟩
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
      exact (Finsupp.mem_support_iff.mp hσ) h0
    rcases hex_τ with ⟨τ, hτ, hσ_in⟩
    obtain ⟨v0, rfl, hv0_diam⟩ := sd_iter_single_support s N τ hτ
    have hpush_aff : pushChain (affSimp v0) (toChain (sdAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1))) =
        toChain (sdAff k k (Finsupp.single v0 1)) := by
      have h1 : ∀ c : AffChain k k,
          pushChain (affSimp v0) (toChain c) =
            toChain (Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) c) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q =>
          simp only [pushChain, toChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext t r
          change ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v0 i).val r =
            ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (k + 1), (w j).val i * (v0 i).val r
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      rw [h1, sdAff_natural_affSimp v0 k]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hv0_comp : affSimp v0 ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i) = v0 := by
        ext i r
        change ∑ j : Fin (k + 1), (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j * (v0 j).val r = (v0 i).val r
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hv0_comp]
    have hstep : sd k (Finsupp.single (s.comp (affSimp v0)) 1) =
        pushChain s (toChain (sdAff k k (Finsupp.single v0 1))) := by
      simp only [sd, Finsupp.linearCombination_single, one_smul]
      rw [← pushChain_comp, hpush_aff]
    rw [hstep] at hσ_in
    have hsub1 := Finsupp.mapDomain_support hσ_in
    rcases Finset.mem_image.mp hsub1 with ⟨α, hα, rfl⟩
    have hsub2 := Finsupp.mapDomain_support hα
    rcases Finset.mem_image.mp hsub2 with ⟨v1, hv1, rfl⟩
    refine ⟨v1, rfl, ?_⟩
    have hv1_diam := (sdAff_support_props k k v0 v1 hv1).2
    calc affDiam v1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v0 := hv1_diam
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) *
            (((k : ℝ) / ((k : ℝ) + 1)) ^ N *
              affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i)) :=
          mul_le_mul_of_nonneg_left hv0_diam (by positivity)
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (N + 1) *
            affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i) := by
          rw [pow_succ', mul_assoc]

lemma isCycle_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {a : Chain k E}
    (ha : IsCycle a) : IsCycle (sd k a) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (sd (j + 1) a) = 0
    rw [boundary_sd, ha, map_zero]

lemma sd_iter_homologous {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} :
    ∀ (N : ℕ) (a : Chain k E), ChainIn X a → IsCycle a →
      ChainIn X ((sd k)^[N] a) ∧ IsCycle ((sd k)^[N] a) ∧
      ∃ b : Chain (k + 1) E, ChainIn X b ∧ boundary k b = (sd k)^[N] a - a
  | 0, a, ha, hcyc => ⟨ha, hcyc, 0, chainIn_zero X, by simp⟩
  | N + 1, a, ha, hcyc => by
    obtain ⟨hX_N, hcyc_N, bN, hbN_X, hbN_eq⟩ := sd_iter_homologous N a ha hcyc
    rw [Function.iterate_succ_apply']
    refine ⟨chainIn_sd hX_N, isCycle_sd hcyc_N, bN + sdHom k ((sd k)^[N] a),
      chainIn_add hbN_X (chainIn_sdHom hX_N), ?_⟩
    rw [map_add, hbN_eq]
    cases k with
    | zero =>
      rw [boundary_sdHom_zero]
      abel
    | succ j =>
      have h1 := boundary_sdHom_succ ((sd (j + 1))^[N] a)
      have hbd0 : boundary j ((sd (j + 1))^[N] a) = 0 := hcyc_N
      rw [hbd0, map_zero, add_zero] at h1
      rw [h1]
      abel


-- Boundary squared equals zero

lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain (k + 2) E) :
    boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul]
    suffices h : boundary k (boundary (k + 1) (Finsupp.single s 1)) = 0 by rw [h, smul_zero]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
    have hrew : ∑ x : Fin (k + 3),
        ((-1 : ℚ) ^ x.val) • ∑ i : Fin (k + 2), Finsupp.single (simplexFace (simplexFace s x) i) ((-1 : ℚ) ^ i.val) =
        ∑ x : Fin (k + 3), ∑ i : Fin (k + 2),
          ((-1 : ℚ) ^ (x.val + i.val)) • Finsupp.single (simplexFace (simplexFace s x) i) (1 : ℚ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_smul_one, pow_add, mul_smul]
    rw [hrew]
    refine sum_alt_fin_cancel (fun i j => Finsupp.single (simplexFace (simplexFace s i) j) (1 : ℚ)) ?_
    intro i j hij
    congr 1
    apply ContinuousMap.ext; intro t
    simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 1
    rw [fin_succAbove_comp_le hij]

-- Smoothness of barycentric subdivision and its chain homotopy

private lemma isSmoothSimplex_comp_affSimp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} {s : Simplex m E} (hs : IsSmoothSimplex s) (v : Fin (k + 1) → BarySimplex m) :
    IsSmoothSimplex (s.comp (affSimp v)) := by
  obtain ⟨hg_cd, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
  let affParam : Param k → Param m := fun u r =>
    (1 - ∑ i : Fin k, u i) * (v 0).val r.succ + ∑ i : Fin k, u i * (v i.succ).val r.succ
  have haff_cd : ContDiff ℝ ∞ affParam := by
    refine contDiff_pi.mpr fun r => ?_
    refine ((contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).mul contDiff_const).add ?_
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  refine ⟨simplexExtension s ∘ affParam,
    fun d => (hg_cd d).comp (haff_cd.of_le (WithTop.coe_le_coe.mpr le_top)), fun t => ?_⟩
  simp only [Function.comp_apply, ContinuousMap.comp_apply]
  have harg : affParam (fun i : Fin k => t.val i.succ) =
      fun r : Fin m => (affSimp v t).val r.succ := by
    ext r
    simp only [affParam, affSimp_val]
    have hsum := t.property.2
    rw [Fin.sum_univ_succ] at hsum
    have ht0 : 1 - ∑ i : Fin k, t.val i.succ = t.val 0 := by linarith
    rw [ht0, Fin.sum_univ_succ]
  rw [harg]
  exact hg_eq (affSimp v t)

private lemma isSmoothChain_push_toChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} {s : Simplex m E} (hs : IsSmoothSimplex s) (c : AffChain k m) :
    IsSmoothChain (pushChain s (toChain c)) := by
  induction c using Finsupp.induction_linear with
  | zero => intro σ hσ; simp at hσ
  | add x y hx hy =>
    intro σ hσ
    rw [map_add, map_add, Finsupp.add_apply] at hσ
    by_cases h1 : pushChain s (toChain x) σ ≠ 0
    · exact hx σ h1
    · have h1' : pushChain s (toChain x) σ = 0 := Classical.not_not.mp h1
      have h2 : pushChain s (toChain y) σ ≠ 0 := by intro h; apply hσ; rw [h1', h, add_zero]
      exact hy σ h2
  | single v q =>
    intro σ hσ
    simp only [toChain, pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hσ
    have heq : σ = s.comp (affSimp v) := by
      by_contra h
      exact hσ (Finsupp.single_eq_of_ne h)
    rw [heq]
    exact isSmoothSimplex_comp_affSimp hs v

lemma isSmoothChain_sd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Chain k E} (ha : IsSmoothChain a) :
    IsSmoothChain (sd k a) := by
  intro σ hσ
  have hsum : sd k a = ∑ s ∈ a.support, (a s) • sd k (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul_one s (a s), map_smul]
  rw [hsum] at hσ
  have hex : ∃ s ∈ a.support, sd k (Finsupp.single s 1) σ ≠ 0 := by
    by_contra hall
    apply hσ
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h0 : sd k (Finsupp.single s 1) σ = 0 := by by_contra hne; exact hall ⟨s, hs, hne⟩
    rw [Finsupp.smul_apply, h0, smul_zero]
  rcases hex with ⟨s, hs, hsd⟩
  simp only [sd, Finsupp.linearCombination_single, one_smul] at hsd
  exact isSmoothChain_push_toChain (ha s (Finsupp.mem_support_iff.mp hs)) _ σ hsd

lemma isSmoothChain_sdHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Chain k E} (ha : IsSmoothChain a) :
    IsSmoothChain (sdHom k a) := by
  intro σ hσ
  have hsum : sdHom k a = ∑ s ∈ a.support, (a s) • sdHom k (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul_one s (a s), map_smul]
  rw [hsum] at hσ
  have hex : ∃ s ∈ a.support, sdHom k (Finsupp.single s 1) σ ≠ 0 := by
    by_contra hall
    apply hσ
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h0 : sdHom k (Finsupp.single s 1) σ = 0 := by by_contra hne; exact hall ⟨s, hs, hne⟩
    rw [Finsupp.smul_apply, h0, smul_zero]
  rcases hex with ⟨s, hs, hsd⟩
  simp only [sdHom, Finsupp.linearCombination_single, one_smul] at hsd
  exact isSmoothChain_push_toChain (ha s (Finsupp.mem_support_iff.mp hs)) _ σ hsd

lemma isSmoothChain_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a b : Chain k E} (ha : IsSmoothChain a) (hb : IsSmoothChain b) :
    IsSmoothChain (a + b) := by
  intro σ hσ
  rw [Finsupp.add_apply] at hσ
  by_cases h1 : a σ ≠ 0
  · exact ha σ h1
  · have h1' : a σ = 0 := Classical.not_not.mp h1
    have h2 : b σ ≠ 0 := by intro h; apply hσ; rw [h1', h, add_zero]
    exact hb σ h2

lemma isSmoothChain_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} :
    IsSmoothChain (0 : Chain k E) := fun _ h => absurd rfl h

lemma sd_iter_homologous_smooth {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} :
    ∀ (N : ℕ) (a : Chain k E), ChainIn X a → IsSmoothChain a → IsCycle a →
      ChainIn X ((sd k)^[N] a) ∧ IsSmoothChain ((sd k)^[N] a) ∧ IsCycle ((sd k)^[N] a) ∧
      ∃ b : Chain (k + 1) E, ChainIn X b ∧ IsSmoothChain b ∧ boundary k b = (sd k)^[N] a - a
  | 0, a, ha, hsm, hcyc => ⟨ha, hsm, hcyc, 0, chainIn_zero X, isSmoothChain_zero, by simp⟩
  | N + 1, a, ha, hsm, hcyc => by
    obtain ⟨hX_N, hsm_N, hcyc_N, bN, hbN_X, hbN_sm, hbN_eq⟩ :=
      sd_iter_homologous_smooth N a ha hsm hcyc
    rw [Function.iterate_succ_apply']
    refine ⟨chainIn_sd hX_N, isSmoothChain_sd hsm_N, isCycle_sd hcyc_N,
      bN + sdHom k ((sd k)^[N] a), chainIn_add hbN_X (chainIn_sdHom hX_N),
      isSmoothChain_add hbN_sm (isSmoothChain_sdHom hsm_N), ?_⟩
    rw [map_add, hbN_eq]
    cases k with
    | zero =>
      rw [boundary_sdHom_zero]
      abel
    | succ j =>
      have h1 := boundary_sdHom_succ ((sd (j + 1))^[N] a)
      have hbd0 : boundary j ((sd (j + 1))^[N] a) = 0 := hcyc_N
      rw [hbd0, map_zero, add_zero] at h1
      rw [h1]
      abel

theorem exists_small_homologous_smooth_cycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {X : Set E} {r : ℝ} (hr : 0 < r)
    (a : Chain j E) (ha : ChainIn X a) (hsm : IsSmoothChain a) (hcyc : IsCycle a) :
    ∃ a' : Chain j E, ChainIn X a' ∧ IsSmoothChain a' ∧ IsCycle a' ∧
      (∀ s ∈ a'.support, ∀ t1 t2 : BarySimplex j, dist (s t1) (s t2) < r) ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ IsSmoothChain b ∧ boundary j b = a' - a := by
  have hcomp : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (j + 1)))
  let _ : CompactSpace (BarySimplex j) := hcomp
  have hmod : ∀ s : Simplex j E, ∃ η : ℝ, 0 < η ∧
      ∀ x y : BarySimplex j, dist x y < η → dist (s x) (s y) < r := by
    intro s
    have huc : UniformContinuous s := CompactSpace.uniformContinuous_of_continuous s.continuous
    rcases Metric.uniformContinuous_iff.mp huc r hr with ⟨η, hη, hbd⟩
    exact ⟨η, hη, fun x y hxy => hbd hxy⟩
  choose ηs hηs_pos hηs_bd using hmod
  obtain ⟨η0, hη0_pos, hη0_le⟩ : ∃ η0 : ℝ, 0 < η0 ∧ ∀ s ∈ a.support, η0 ≤ ηs s := by
    by_cases hempty : a.support.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image a.support ηs hempty
      exact ⟨ηs s0, hηs_pos s0, fun s hs => hmin s hs⟩
    · refine ⟨1, zero_lt_one, fun s hs => absurd ⟨s, hs⟩ hempty⟩
  let D0 : ℝ := affDiam (fun i : Fin (j + 1) => _root_.stdSimplex.vertex i)
  have hq_lt : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlim : Tendsto (fun N : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).mul_const D0
  rcases (Metric.tendsto_atTop.mp hlim) η0 hη0_pos with ⟨N, hN⟩
  have hN_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0 < η0 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (affDiam_nonneg _))] at h1
    exact h1
  obtain ⟨hX', hsm', hcyc', b, hbX, hbsm, hbeq⟩ := sd_iter_homologous_smooth N a ha hsm hcyc
  refine ⟨(sd j)^[N] a, hX', hsm', hcyc', ?_, b, hbX, hbsm, hbeq⟩
  intro σ hσ t1 t2
  have hiter_lin : ∀ m : ℕ, (sd j)^[m] a = ∑ s ∈ a.support, (a s) • (sd j)^[m] (Finsupp.single s 1) := by
    intro m
    induction m with
    | zero =>
      conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Finsupp.smul_single]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, ← Function.iterate_succ_apply' (sd j) m]
  rw [hiter_lin N] at hσ
  have hex_s : ∃ s ∈ a.support, σ ∈ ((sd j)^[N] (Finsupp.single s 1)).support := by
    by_contra hall
    have h0 : (∑ s ∈ a.support, (a s) • (sd j)^[N] (Finsupp.single s 1)) σ = 0 := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hnot : σ ∉ ((sd j)^[N] (Finsupp.single s 1)).support := fun h => hall ⟨s, hs, h⟩
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
    exact (Finsupp.mem_support_iff.mp hσ) h0
  rcases hex_s with ⟨s, hs, hσs⟩
  obtain ⟨v, rfl, hv_diam⟩ := sd_iter_single_support s N σ hσs
  refine hηs_bd s (affSimp v t1) (affSimp v t2) ?_
  have h1 : dist (affSimp v t1) (affSimp v t2) ≤ ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0 :=
    (affSimp_dist_le v t1 t2).trans hv_diam
  have h2 := hη0_le s hs
  linarith

-- Generic homotopy prism operator for H : C(E × ℝ, F)

private def prismMap (k : ℕ) (p : Fin (k + 1)) :
    C(BarySimplex (k + 1), BarySimplex k × ℝ) :=
  ⟨fun t => (_root_.stdSimplex.map p.predAbove t,
      ∑ m : Fin (k + 2), if p.val < m.val then t.val m else 0), by
    refine (_root_.stdSimplex.continuous_map p.predAbove).prodMk
      (continuous_finsetSum _ fun m _ => ?_)
    by_cases h : p.val < m.val
    · simp only [h, ↓reduceIte]
      exact (continuous_apply m).comp continuous_subtype_val
    · simp only [h, ↓reduceIte]
      exact continuous_const⟩

private lemma sum_stdSimplex_map {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (t : BarySimplex a)
    (P : Fin (b + 1) → Prop) [DecidablePred P] :
    (∑ m : Fin (b + 1), if P m then (_root_.stdSimplex.map f t).val m else 0) =
      ∑ i : Fin (a + 1), if P (f i) then t.val i else 0 := by
  have h1 : ∀ m : Fin (b + 1),
      (if P m then (_root_.stdSimplex.map f t).val m else 0) =
        ∑ i : Fin (a + 1), if P m ∧ f i = m then t.val i else 0 := by
    intro m
    by_cases hm : P m
    · simp only [hm, true_and, ↓reduceIte, stdSimplex_map_val, Finset.sum_filter]
    · simp [hm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P (f i)
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (f i)]
    · simp [hi]
    · intro m _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ (f i)) hm
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hfm : f i = m
    · subst hfm; simp [hi]
    · simp [hfm]

private lemma prismMap_face_zero {k : ℕ} (t : BarySimplex k) :
    prismMap k 0 (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove t) = (t, 1) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    have hid : ((0 : Fin (k + 1)).predAbove ∘ (0 : Fin (k + 2)).succAbove) = id := by
      funext i; apply Fin.ext
      simp only [Function.comp_apply, id_eq, predAbove_val_cases, succAbove_val_cases, Fin.val_zero,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    have hall : ∀ i : Fin (k + 1), (0 : Fin (k + 1)).val < ((0 : Fin (k + 2)).succAbove i).val := by
      intro i; rw [succAbove_val_cases]; simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]; omega
    simp only [hall, ↓reduceIte, t.property.2]

private lemma prismMap_face_last {k : ℕ} (t : BarySimplex k) :
    prismMap k (Fin.last k) (_root_.stdSimplex.map (Fin.last (k + 1)).succAbove t) = (t, 0) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    have hid : ((Fin.last k).predAbove ∘ (Fin.last (k + 1)).succAbove) = id := by
      funext i; apply Fin.ext
      simp only [Function.comp_apply, id_eq, predAbove_val_cases, succAbove_val_cases, Fin.val_last]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rw [succAbove_val_cases]
    simp only [Fin.val_last]
    split_ifs <;> omega

private lemma prismMap_face_diag {k : ℕ} (p : Fin k) (t : BarySimplex k) :
    prismMap k p.castSucc (_root_.stdSimplex.map p.succ.castSucc.succAbove t) =
      prismMap k p.succ (_root_.stdSimplex.map p.succ.castSucc.succAbove t) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.castSucc.val < (p.succ.castSucc.succAbove i).val ↔
        p.succ.val < (p.succ.castSucc.succAbove i).val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]

private lemma prismMap_face_lt {k : ℕ} (p : Fin (k + 1)) (q : Fin (k + 2)) (hq : q.val ≤ p.val)
    (t : BarySimplex (k + 1)) :
    prismMap (k + 1) p.succ (_root_.stdSimplex.map q.castSucc.succAbove t) =
      (_root_.stdSimplex.map q.succAbove (prismMap k p t).1, (prismMap k p t).2) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.succ.val < (q.castSucc.succAbove i).val ↔ p.val < i.val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]

private lemma prismMap_face_gt {k : ℕ} (p : Fin (k + 1)) (q : Fin (k + 2)) (hq : p.val < q.val)
    (t : BarySimplex (k + 1)) :
    prismMap (k + 1) p.castSucc (_root_.stdSimplex.map q.succ.succAbove t) =
      (_root_.stdSimplex.map q.succAbove (prismMap k p t).1, (prismMap k p t).2) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.castSucc.val < (q.succ.succAbove i).val ↔ p.val < i.val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]


private def homSlice {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(E × ℝ, F)) (τ : ℝ) : C(E, F) :=
  ⟨fun x => H (x, τ), H.continuous.comp (continuous_id.prodMk continuous_const)⟩

private def homSimp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {k : ℕ} (H : C(E × ℝ, F)) (s : Simplex k E) : C(BarySimplex k × ℝ, F) :=
  ⟨fun q => H (s q.1, q.2), H.continuous.comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)⟩

def homotopyPrism {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(E × ℝ, F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain (k + 1) F :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ p : Fin (k + 1),
      ((-1 : ℚ) ^ p.val) • Finsupp.single ((homSimp H s).comp (prismMap k p)) 1

private lemma homSimp_face {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {k : ℕ} (H : C(E × ℝ, F)) (s : Simplex (k + 1) E) (q : Fin (k + 2))
    (u : BarySimplex k) (τ : ℝ) :
    homSimp H (simplexFace s q) (u, τ) =
      homSimp H s (_root_.stdSimplex.map q.succAbove u, τ) := rfl

lemma boundary_homotopyPrism_zero {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(E × ℝ, F)) (a : Chain 0 E) :
    boundary 0 (homotopyPrism H 0 a) =
      pushChain (homSlice H 1) a - pushChain (homSlice H 0) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [homotopyPrism, boundary, pushChain, Finsupp.linearCombination_single, one_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Finsupp.linearCombination_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    have h0 : simplexFace ((homSimp H s).comp (prismMap 0 0)) 0 = (homSlice H 1).comp s := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [prismMap_face_zero t]
      rfl
    have h1 : simplexFace ((homSimp H s).comp (prismMap 0 0)) 1 = (homSlice H 0).comp s := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      have hl : (0 : Fin 1) = Fin.last 0 := rfl
      have h1l : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hl, h1l, prismMap_face_last t]
      rfl
    rw [h0, h1, sub_eq_add_neg, ← Finsupp.single_neg]

private lemma boundary_homotopyPrism_succ_single {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {k : ℕ} (H : C(E × ℝ, F)) (s : Simplex (k + 1) E) :
    boundary (k + 1) (homotopyPrism H (k + 1) (Finsupp.single s 1)) +
      homotopyPrism H k (boundary k (Finsupp.single s 1)) =
      pushChain (homSlice H 1) (Finsupp.single s 1) - pushChain (homSlice H 0) (Finsupp.single s 1) := by
  let term : Fin (k + 2) → Fin (k + 3) → Chain (k + 1) F :=
    fun p r => ((-1 : ℚ) ^ (p.val + r.val)) •
      Finsupp.single (simplexFace ((homSimp H s).comp (prismMap (k + 1) p)) r) 1
  have hL : boundary (k + 1) (homotopyPrism H (k + 1) (Finsupp.single s 1)) =
      ∑ p : Fin (k + 2), ∑ r : Fin (k + 3), term p r := by
    simp only [homotopyPrism, boundary, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [term]
    rw [single_eq_smul_one, pow_add, mul_smul]
  let D : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.2.val = pr.1.val ∨ pr.2.val = pr.1.val + 1
  let O_lt : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.2.val < pr.1.val
  let O_gt : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.1.val + 1 < pr.2.val
  have hdisj1 : Disjoint D O_lt := Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega
  have hdisj2 : Disjoint (D ∪ O_lt) O_gt := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega,
           Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega⟩
  have hunion : (D ∪ O_lt) ∪ O_gt = Finset.univ := by
    ext pr
    simp only [D, O_lt, O_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsplit : ∑ p : Fin (k + 2), ∑ r : Fin (k + 3), term p r =
      (∑ pr ∈ D, term pr.1 pr.2) +
      ((∑ pr ∈ O_lt, term pr.1 pr.2) + (∑ pr ∈ O_gt, term pr.1 pr.2)) := by
    rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, add_assoc]
  have hD_sum : ∑ pr ∈ D, term pr.1 pr.2 =
      Finsupp.single ((homSlice H 1).comp s) 1 - Finsupp.single ((homSlice H 0).comp s) 1 := by
    let D0 : Finset (Fin (k + 2) × Fin (k + 3)) := Finset.univ.filter fun pr => pr.2.val = pr.1.val
    let D1 : Finset (Fin (k + 2) × Fin (k + 3)) := Finset.univ.filter fun pr => pr.2.val = pr.1.val + 1
    have hD_eq : D = D0 ∪ D1 := by ext pr; simp [D, D0, D1]
    have hD_disj : Disjoint D0 D1 := Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega
    rw [hD_eq, Finset.sum_union hD_disj]
    have hD0 : ∑ pr ∈ D0, term pr.1 pr.2 = ∑ p : Fin (k + 2), term p p.castSucc := by
      refine Finset.sum_bij (fun pr _ => pr.1) (fun _ _ => Finset.mem_univ _)
        (fun pr1 h1 pr2 h2 heq => by
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega)))
        (fun p _ => ⟨(p, p.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun pr h => by
          have e1 := (Finset.mem_filter.mp h).2
          have hpr : pr.2 = pr.1.castSucc := Fin.ext e1
          rw [hpr])
    have hD1 : ∑ pr ∈ D1, term pr.1 pr.2 = ∑ p : Fin (k + 2), term p p.succ := by
      refine Finset.sum_bij (fun pr _ => pr.1) (fun _ _ => Finset.mem_univ _)
        (fun pr1 h1 pr2 h2 heq => by
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega)))
        (fun p _ => ⟨(p, p.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun pr h => by
          have e1 := (Finset.mem_filter.mp h).2
          have hpr : pr.2 = pr.1.succ := Fin.ext e1
          rw [hpr])
    rw [hD0, hD1]
    rw [Fin.sum_univ_succ (f := fun p : Fin (k + 2) => term p p.castSucc)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (k + 2) => term p p.succ)]
    have hcancel : ∀ p : Fin (k + 1), term p.succ p.succ.castSucc + term p.castSucc p.castSucc.succ = 0 := by
      intro p
      have hface : simplexFace ((homSimp H s).comp (prismMap (k + 1) p.castSucc)) p.castSucc.succ =
          simplexFace ((homSimp H s).comp (prismMap (k + 1) p.succ)) p.succ.castSucc := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have heq_idx : p.castSucc.succ = p.succ.castSucc := Fin.ext (by simp)
        rw [heq_idx, prismMap_face_diag p t]
      simp only [term, hface, Fin.val_succ, Fin.val_castSucc]
      have hs1 : (-1 : ℚ) ^ (p.val + 1 + (p.val + 1)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hs2 : (-1 : ℚ) ^ (p.val + (p.val + 1)) = -1 := by
        rw [show p.val + (p.val + 1) = 2 * p.val + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hs1, hs2, one_smul, neg_one_smul, add_neg_cancel]
    have hsum_cancel : (∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
        (∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ => hcancel p
    have ht0 : term 0 (0 : Fin (k + 2)).castSucc = Finsupp.single ((homSlice H 1).comp s) 1 := by
      have hface : simplexFace ((homSimp H s).comp (prismMap (k + 1) 0)) (0 : Fin (k + 2)).castSucc =
          (homSlice H 1).comp s := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have h0c : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
        rw [h0c, prismMap_face_zero t]
        rfl
      simp only [term, hface, Fin.val_zero, Fin.val_castSucc, add_zero, pow_zero, one_smul]
    have htlast : term (Fin.last (k + 1)) (Fin.last (k + 1)).succ =
        -Finsupp.single ((homSlice H 0).comp s) 1 := by
      have hface : simplexFace ((homSimp H s).comp (prismMap (k + 1) (Fin.last (k + 1))))
          (Fin.last (k + 1)).succ = (homSlice H 0).comp s := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have hfl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.ext (by simp)
        rw [hfl, prismMap_face_last t]
        rfl
      simp only [term, hface, Fin.val_last, Fin.val_succ]
      have hs : (-1 : ℚ) ^ (k + 1 + (k + 1 + 1)) = -1 := by
        rw [show k + 1 + (k + 1 + 1) = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hs, neg_one_smul]
    have hrearr : (term 0 (0 : Fin (k + 2)).castSucc + ∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
        ((∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ) + term (Fin.last (k + 1)) (Fin.last (k + 1)).succ) =
        term 0 (0 : Fin (k + 2)).castSucc + term (Fin.last (k + 1)) (Fin.last (k + 1)).succ +
        ((∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
         (∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ)) := by abel
    rw [hrearr, ht0, htlast, hsum_cancel, add_zero, sub_eq_add_neg]
  have hO_sum : (∑ pr ∈ O_lt, term pr.1 pr.2) + (∑ pr ∈ O_gt, term pr.1 pr.2) =
      - homotopyPrism H k (boundary k (Finsupp.single s 1)) := by
    let bterm : Fin (k + 2) → Fin (k + 1) → Chain (k + 1) F :=
      fun q p => ((-1 : ℚ) ^ (q.val + p.val)) •
        Finsupp.single ((homSimp H (simplexFace s q)).comp (prismMap k p)) 1
    have hR : homotopyPrism H k (boundary k (Finsupp.single s 1)) =
        ∑ q : Fin (k + 2), ∑ p : Fin (k + 1), bterm q p := by
      simp only [boundary, homotopyPrism, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [bterm, pow_add, mul_smul]
    let B_le : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter fun qp => qp.1.val ≤ qp.2.val
    let B_gt : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter fun qp => qp.2.val < qp.1.val
    have hB_disj : Disjoint B_le B_gt := Finset.disjoint_filter.mpr fun qp _ h1 h2 => by omega
    have hB_union : B_le ∪ B_gt = Finset.univ := by
      ext qp; simp only [B_le, B_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hR_split : - homotopyPrism H k (boundary k (Finsupp.single s 1)) =
        (- ∑ qp ∈ B_le, bterm qp.1 qp.2) + (- ∑ qp ∈ B_gt, bterm qp.1 qp.2) := by
      rw [hR, ← Fintype.sum_prod_type', ← hB_union, Finset.sum_union hB_disj, neg_add]
    rw [hR_split]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun pr h =>
        (⟨pr.2.val, by have := (Finset.mem_filter.mp h).2; omega⟩,
         pr.1.pred (by have := (Finset.mem_filter.mp h).2; intro h0; rw [h0] at this; exact Nat.not_lt_zero _ this)))
        ?_ ?_ ?_ ?_
      · intro pr h
        have hlt := (Finset.mem_filter.mp h).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_pred]
        omega
      · intro pr1 h1 pr2 h2 heq
        have hr : pr1.2 = pr2.2 := Fin.ext (congr_arg (fun x => x.1.val) heq)
        have hp : pr1.1 = pr2.1 := by
          have hpred := congr_arg Prod.snd heq
          have hsucc := congr_arg Fin.succ hpred
          simpa [Fin.succ_pred] using hsucc
        exact Prod.ext hp hr
      · intro qp hqp
        have hle := (Finset.mem_filter.mp hqp).2
        refine ⟨(qp.2.succ, qp.1.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
        ext <;> simp
      · intro pr h
        have hlt := (Finset.mem_filter.mp h).2
        let q : Fin (k + 2) := ⟨pr.2.val, by omega⟩
        let p : Fin (k + 1) := pr.1.pred (by intro h0; rw [h0] at hlt; exact Nat.not_lt_zero _ hlt)
        have hp_eq : pr.1 = p.succ := (Fin.succ_pred pr.1 _).symm
        have hr_eq : pr.2 = q.castSucc := Fin.ext rfl
        have hqp : q.val ≤ p.val := by simp only [q, p, Fin.val_pred]; omega
        have hface : simplexFace ((homSimp H s).comp (prismMap (k + 1) pr.1)) pr.2 =
            (homSimp H (simplexFace s q)).comp (prismMap k p) := by
          apply ContinuousMap.ext; intro t
          simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hp_eq, hr_eq]
          rw [prismMap_face_lt p q hqp t]
          exact (homSimp_face H s q (prismMap k p t).1 (prismMap k p t).2).symm
        have hterm_eq : term pr.1 pr.2 = ((-1 : ℚ) ^ (p.val + 1 + q.val)) •
            Finsupp.single ((homSimp H (simplexFace s q)).comp (prismMap k p)) 1 := by
          dsimp only [term]
          rw [hface, hp_eq, hr_eq]
          simp only [Fin.val_succ, Fin.val_castSucc]
        rw [hterm_eq, show p.val + 1 + q.val = (q.val + p.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun pr h =>
        (pr.2.pred (by have := (Finset.mem_filter.mp h).2; intro h0; rw [h0] at this; exact Nat.not_lt_zero _ this),
         ⟨pr.1.val, by have := (Finset.mem_filter.mp h).2; omega⟩))
        ?_ ?_ ?_ ?_
      · intro pr h
        have hgt := (Finset.mem_filter.mp h).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_pred]
        omega
      · intro pr1 h1 pr2 h2 heq
        have hp : pr1.1 = pr2.1 := Fin.ext (congr_arg (fun x => x.2.val) heq)
        have hr : pr1.2 = pr2.2 := by
          have hpred := congr_arg Prod.fst heq
          have hsucc := congr_arg Fin.succ hpred
          simpa [Fin.succ_pred] using hsucc
        exact Prod.ext hp hr
      · intro qp hqp
        have hgt := (Finset.mem_filter.mp hqp).2
        refine ⟨(qp.2.castSucc, qp.1.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
        ext <;> simp
      · intro pr h
        have hgt := (Finset.mem_filter.mp h).2
        let q : Fin (k + 2) := pr.2.pred (by intro h0; rw [h0] at hgt; exact Nat.not_lt_zero _ hgt)
        let p : Fin (k + 1) := ⟨pr.1.val, by omega⟩
        have hp_eq : pr.1 = p.castSucc := Fin.ext rfl
        have hr_eq : pr.2 = q.succ := (Fin.succ_pred pr.2 _).symm
        have hqp : p.val < q.val := by simp only [q, p, Fin.val_pred]; omega
        have hface : simplexFace ((homSimp H s).comp (prismMap (k + 1) pr.1)) pr.2 =
            (homSimp H (simplexFace s q)).comp (prismMap k p) := by
          apply ContinuousMap.ext; intro t
          simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hp_eq, hr_eq]
          rw [prismMap_face_gt p q hqp t]
          exact (homSimp_face H s q (prismMap k p t).1 (prismMap k p t).2).symm
        have hterm_eq : term pr.1 pr.2 = ((-1 : ℚ) ^ (p.val + (q.val + 1))) •
            Finsupp.single ((homSimp H (simplexFace s q)).comp (prismMap k p)) 1 := by
          dsimp only [term]
          rw [hface, hp_eq, hr_eq]
          simp only [Fin.val_succ, Fin.val_castSucc]
        rw [hterm_eq, show p.val + (q.val + 1) = (q.val + p.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  rw [hL, hsplit, hD_sum, hO_sum]
  simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  abel

lemma boundary_homotopyPrism_succ {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {k : ℕ} (H : C(E × ℝ, F)) (a : Chain (k + 1) E) :
    boundary (k + 1) (homotopyPrism H (k + 1) a) + homotopyPrism H k (boundary k a) =
      pushChain (homSlice H 1) a - pushChain (homSlice H 0) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc (boundary (k + 1) (homotopyPrism H (k + 1) x) + boundary (k + 1) (homotopyPrism H (k + 1) y)) +
          (homotopyPrism H k (boundary k x) + homotopyPrism H k (boundary k y))
        = (boundary (k + 1) (homotopyPrism H (k + 1) x) + homotopyPrism H k (boundary k x)) +
          (boundary (k + 1) (homotopyPrism H (k + 1) y) + homotopyPrism H k (boundary k y)) := by abel
      _ = (pushChain (homSlice H 1) x - pushChain (homSlice H 0) x) +
          (pushChain (homSlice H 1) y - pushChain (homSlice H 0) y) := by rw [hx, hy]
      _ = (pushChain (homSlice H 1) x + pushChain (homSlice H 1) y) -
          (pushChain (homSlice H 0) x + pushChain (homSlice H 0) y) := by abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    exact boundary_homotopyPrism_succ_single H s

lemma chainIn_homotopyPrism {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {A : Set E} {B : Set F} {k : ℕ} (H : C(E × ℝ, F))
    (hH : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (x, t) ∈ B)
    {a : Chain k E} (ha : ChainIn A a) :
    ChainIn B (homotopyPrism H k a) := by
  have hsum : homotopyPrism H k a = ∑ s ∈ a.support, (a s) • homotopyPrism H k (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul_one s (a s), map_smul]
  rw [hsum]
  refine chainIn_sum a.support _ (fun s hs => chainIn_smul (a s) ?_)
  simp only [homotopyPrism, Finsupp.linearCombination_single, one_smul]
  refine chainIn_sum Finset.univ _ (fun p _ => chainIn_smul ((-1 : ℚ) ^ p.val) ?_)
  intro σ hσ t
  have heq : σ = (homSimp H s).comp (prismMap k p) := by
    by_contra h; exact hσ (Finsupp.single_eq_of_ne h)
  rw [heq]
  refine hH (s (prismMap k p t).1) (ha s (Finsupp.mem_support_iff.mp hs) _) (prismMap k p t).2 ?_
  simp only [prismMap, ContinuousMap.coe_mk]
  refine ⟨Finset.sum_nonneg fun m _ => by split_ifs; exact t.property.1 m; exact le_rfl, ?_⟩
  calc ∑ m : Fin (k + 2), (if p.val < m.val then t.val m else 0)
      ≤ ∑ m : Fin (k + 2), t.val m := Finset.sum_le_sum fun m _ => by
          split_ifs; exact le_rfl; exact t.property.1 m
    _ = 1 := t.property.2

theorem homotopy_invariance_cocycle {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {A : Set E} {B : Set F} {m : ℕ}
    (h : Chain m F →ₗ[ℚ] ℚ)
    (hbd : ∀ z : Chain (m + 1) F, ChainIn B z → h (boundary m z) = 0)
    (H : C(E × ℝ, F)) (hH : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (x, t) ∈ B)
    (f0 f1 : C(E, F))
    (hf0 : ∀ x ∈ A, f0 x = H (x, 0)) (hf1 : ∀ x ∈ A, f1 x = H (x, 1))
    {y : Chain m E} (hyA : ChainIn A y) (hcyc : IsCycle y) :
    h (pushChain f1 y) = h (pushChain f0 y) := by
  have heq0 : pushChain f0 y = pushChain (homSlice H 0) y :=
    pushChain_congr_on_chainIn (fun x hx => hf0 x hx) hyA
  have heq1 : pushChain f1 y = pushChain (homSlice H 1) y :=
    pushChain_congr_on_chainIn (fun x hx => hf1 x hx) hyA
  rw [heq0, heq1]
  have hsub : pushChain (homSlice H 1) y - pushChain (homSlice H 0) y =
      boundary m (homotopyPrism H m y) := by
    cases m with
    | zero => exact (boundary_homotopyPrism_zero H y).symm
    | succ k =>
      have h1 := boundary_homotopyPrism_succ H y
      have h0 : boundary k y = 0 := hcyc
      rw [h0, map_zero, add_zero] at h1
      exact h1.symm
  have hdiff : h (pushChain (homSlice H 1) y) - h (pushChain (homSlice H 0) y) = 0 := by
    rw [← map_sub, hsub]
    exact hbd _ (chainIn_homotopyPrism H hH hyA)
  linarith

-- Continuous straight-line cone operator on convex subsets of a normed space

def constSimp {E : Type*} [TopologicalSpace E] (k : ℕ) (x₀ : E) : Simplex k E :=
  ContinuousMap.const _ x₀

def augChain {E : Type*} [TopologicalSpace E] : Chain 0 E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : Simplex 0 E => (1 : ℚ))

private def coneTailBary {q : ℕ} (t : BarySimplex (q + 1)) (ht : t.val 0 ≠ 1) : BarySimplex q :=
  ⟨fun i : Fin (q + 1) => t.val i.succ / (1 - t.val 0), by
    have hle : t.val 0 ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun k => t.val k) (fun k _ => t.property.1 k) (Finset.mem_univ 0)
      linarith [t.property.2]
    have hpos : 0 < 1 - t.val 0 := sub_pos.mpr (lt_of_le_of_ne hle ht)
    refine ⟨fun i => div_nonneg (t.property.1 i.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div]
    have hsum := t.property.2
    rw [Fin.sum_univ_succ] at hsum
    have hnum : ∑ i : Fin (q + 1), t.val i.succ = 1 - t.val 0 := by linarith
    rw [hnum, div_self hpos.ne']⟩

private def coneFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) (t : BarySimplex (q + 1)) : E :=
  if h : t.val 0 = 1 then x₀
  else t.val 0 • x₀ + (1 - t.val 0) • s (coneTailBary t h)

private lemma continuous_coneFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) : Continuous (coneFun x₀ s) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t.val 0 = 1
  · have hcomp : IsCompact (Set.univ : Set (BarySimplex q)) := by
      have : CompactSpace (BarySimplex q) :=
        isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (q + 1)))
      exact isCompact_univ
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ w : BarySimplex q, ‖s w - x₀‖ ≤ M := by
      obtain ⟨C, hC⟩ := (hcomp.image (s.continuous.sub continuous_const)).isBounded.subset_closedBall 0
      refine ⟨max C 0, fun w => ?_⟩
      have hw : s w - x₀ ∈ closedBall (0 : E) C := hC ⟨w, Set.mem_univ w, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact hw.trans (le_max_left _ _)
    have hM0 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 : ContinuousAt (fun u : BarySimplex (q + 1) => u.val 0) t :=
      ((continuous_apply 0).comp continuous_subtype_val).continuousAt
    rcases Metric.continuousAt_iff.mp hcont0 (ε / (max M 1)) (div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right M 1))) with
      ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun u hu => ?_⟩
    simp only [coneFun, ht, ↓reduceDIte]
    by_cases hu1 : u.val 0 = 1
    · simp [hu1, hε]
    · simp only [hu1, ↓reduceDIte, dist_eq_norm]
      have hdiff : u.val 0 • x₀ + (1 - u.val 0) • s (coneTailBary u hu1) - x₀ =
          (1 - u.val 0) • (s (coneTailBary u hu1) - x₀) := by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      have h1 : |1 - u.val 0| < ε / max M 1 := by
        have hb := hball hu
        rw [ht, Real.dist_eq, abs_sub_comm] at hb
        exact hb
      have h2 : ‖s (coneTailBary u hu1) - x₀‖ ≤ max M 1 := (hM _).trans (le_max_left M 1)
      have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      calc |1 - u.val 0| * ‖s (coneTailBary u hu1) - x₀‖
          ≤ |1 - u.val 0| * max M 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < (ε / max M 1) * max M 1 := mul_lt_mul_of_pos_right h1 hpos
        _ = ε := div_mul_cancel₀ ε hpos.ne'
  · let U : Set (BarySimplex (q + 1)) := {u | u.val 0 ≠ 1}
    have hopen : IsOpen U := isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
    have htail : Continuous (fun u : U => coneTailBary u.val u.property) := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      refine ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (continuous_const.sub ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)))
        fun u => sub_ne_zero.mpr (Ne.symm u.property)
    have hcont_restr : Continuous (U.domRestrict (coneFun x₀ s)) := by
      have heq : U.domRestrict (coneFun x₀ s) =
          fun u : U => u.val.val 0 • x₀ + (1 - u.val.val 0) • s (coneTailBary u.val u.property) := by
        ext u
        exact dif_neg u.property
      rw [heq]
      have h0c : Continuous (fun u : U => u.val.val 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact (h0c.smul continuous_const).add ((continuous_const.sub h0c).smul (s.continuous.comp htail))
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont_restr).continuousAt (hopen.mem_nhds ht)

def coneSimp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) : Simplex (q + 1) E :=
  ⟨coneFun x₀ s, continuous_coneFun x₀ s⟩

def conePt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q + 1) E :=
  Finsupp.lmapDomain ℚ ℚ (coneSimp x₀)

lemma chainIn_conePt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {x₀ : E} (hx₀ : x₀ ∈ U) {q : ℕ}
    {c : Chain q E} (hc : ChainIn U c) :
    ChainIn U (conePt x₀ q c) := by
  intro σ hσ t
  have hsub := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hσ)
  rcases Finset.mem_image.mp hsub with ⟨s, hs, rfl⟩
  simp only [coneSimp, ContinuousMap.coe_mk, coneFun]
  split_ifs with h1
  · exact hx₀
  · have hle : t.val 0 ≤ 1 := by
      have := Finset.single_le_sum (f := fun k => t.val k) (fun k _ => t.property.1 k) (Finset.mem_univ 0)
      linarith [t.property.2]
    exact hU hx₀ (hc s (Finsupp.mem_support_iff.mp hs) (coneTailBary t h1))
      (t.property.1 0) (sub_nonneg.mpr hle) (by ring)

private lemma simplexFace_coneSimp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) :
    simplexFace (coneSimp x₀ s) 0 = s := by
  apply ContinuousMap.ext; intro w
  simp only [simplexFace, coneSimp, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coneFun]
  have h0 : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove w).val 0 = 0 :=
    stdSimplex_map_succAbove_self 0 w
  have hne : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove w).val 0 ≠ 1 := by
    rw [h0]; norm_num
  rw [dif_neg hne]
  simp only [h0, zero_smul, sub_zero, zero_add, one_smul]
  congr 1
  apply Subtype.ext; ext i
  simp only [coneTailBary, h0, sub_zero, div_one]
  have hsuc : i.succ = (0 : Fin (q + 2)).succAbove i := (congrFun Fin.succAbove_zero i).symm
  rw [hsuc, stdSimplex_map_succAbove_hit]

private lemma simplexFace_coneSimp_one_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : Simplex 0 E) :
    simplexFace (coneSimp x₀ s) 1 = constSimp 0 x₀ := by
  apply ContinuousMap.ext; intro w
  simp only [simplexFace, coneSimp, constSimp, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, coneFun]
  have h0 : (_root_.stdSimplex.map (1 : Fin 2).succAbove w).val 0 = 1 := by
    have h0eq : (0 : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
    rw [h0eq, stdSimplex_map_succAbove_hit]
    have hsum := w.property.2
    simpa using hsum
  simp [h0]

private lemma simplexFace_coneSimp_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex (q + 1) E) (r : Fin (q + 2)) :
    simplexFace (coneSimp x₀ s) r.succ = coneSimp x₀ (simplexFace s r) := by
  apply ContinuousMap.ext; intro w
  simp only [simplexFace, coneSimp, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coneFun]
  have h0 : (_root_.stdSimplex.map r.succ.succAbove w).val 0 = w.val 0 := by
    have h0eq : (0 : Fin (q + 3)) = r.succ.succAbove 0 := by
      apply Fin.ext; simp [Fin.succAbove]
    rw [h0eq, stdSimplex_map_succAbove_hit]
  by_cases hw1 : w.val 0 = 1
  · have h1 : (_root_.stdSimplex.map r.succ.succAbove w).val 0 = 1 := h0.trans hw1
    simp [h1, hw1]
  · have h1 : (_root_.stdSimplex.map r.succ.succAbove w).val 0 ≠ 1 := by rwa [h0]
    rw [dif_neg h1, dif_neg hw1]
    simp only [h0]
    congr 3
    apply Subtype.ext; ext i
    simp only [coneTailBary, h0, stdSimplex_map_val]
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun a _ => a.pred (by
      intro h0a
      have hmem := (Finset.mem_filter.mp (by assumption : a ∈ _)).2
      rw [h0a] at hmem
      have : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
      rw [this] at hmem
      exact Fin.succ_ne_zero i hmem.symm)) ?_ ?_ ?_ ?_
    · intro a ha
      have hmem := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have ha0 : a ≠ 0 := by
        intro h0a; rw [h0a] at hmem
        have : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [this] at hmem; exact Fin.succ_ne_zero i hmem.symm
      have hsucc_eq : (r.succAbove (a.pred ha0)).succ = r.succ.succAbove a := by
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
        apply Fin.ext
        rw [Fin.val_succ, succAbove_val_cases, succAbove_val_cases]
        simp only [Fin.val_pred, Fin.val_succ]
        split_ifs <;> omega
      exact Fin.succ_injective _ (hsucc_eq.trans hmem)
    · intro a1 h1 a2 h2 heq
      have h1' : a1 ≠ 0 := by
        intro h0a; have hmem := (Finset.mem_filter.mp h1).2; rw [h0a] at hmem
        have : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [this] at hmem; exact Fin.succ_ne_zero i hmem.symm
      have h2' : a2 ≠ 0 := by
        intro h0a; have hmem := (Finset.mem_filter.mp h2).2; rw [h0a] at hmem
        have : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [this] at hmem; exact Fin.succ_ne_zero i hmem.symm
      rw [← Fin.succ_pred a1 h1', ← Fin.succ_pred a2 h2', heq]
    · intro b hb
      have hmem := (Finset.mem_filter.mp hb).2
      refine ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hsucc_eq : r.succ.succAbove b.succ = (r.succAbove b).succ := by
        apply Fin.ext
        by_cases hlt : b.castSucc < r
        · simp [Fin.succAbove, hlt]
        · simp [Fin.succAbove, hlt]
      rw [hsucc_eq, hmem]
    · intro a ha
      have ha0 : a ≠ 0 := by
        intro h0a; have hmem := (Finset.mem_filter.mp ha).2; rw [h0a] at hmem
        have : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [this] at hmem; exact Fin.succ_ne_zero i hmem.symm
      rw [Fin.succ_pred a ha0]

lemma boundary_conePt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (c : Chain 0 E) :
    boundary 0 (conePt x₀ 0 c) = c - augChain c • Finsupp.single (constSimp 0 x₀) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_smul, hx, hy]; abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, smul_assoc, ← smul_sub]
    congr 1
    simp only [conePt, boundary, augChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, one_smul]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, simplexFace_coneSimp_zero,
      simplexFace_coneSimp_one_zero, sub_eq_add_neg, ← Finsupp.single_neg]

lemma boundary_conePt_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (c : Chain (q + 1) E) :
    boundary (q + 1) (conePt x₀ (q + 1) c) = c - conePt x₀ q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s r =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [conePt, boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, one_smul, map_sum]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, simplexFace_coneSimp_zero, Fin.val_succ,
      simplexFace_coneSimp_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_neg_one, Finsupp.single_neg]

end CWPart3A


-- ==================== CW_Part3B_Weil ====================

namespace CWPart3B

open OMA.S_wp_hodge_conjecture CWPart1 CWPart2 CWPart3A Set Metric Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

-- Section 1: Frobenius norm equivalence, smoothness, and finite ball cover of Gr r

def frobBall {r : ℕ} (c : ESpace r) (ρ : ℝ) : Set (ESpace r) :=
  {a : ESpace r | frobNormE (a - c) < ρ}

lemma contDiff_frobSqE (r : ℕ) : ContDiff ℝ ∞ (frobSqE (r := r)) := by
  unfold frobSqE
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hent : ContDiff ℝ ∞ (fun a : ESpace r => matEntry a i j) := by
    let eL : ESpace r →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun a => matEntry a i j
            map_add' := fun a b => by simp [matEntry]
            map_smul' := fun c a => by simp [matEntry, Complex.real_smul] }
        cont := by
          have h1 : Continuous (fun a : ESpace r => a (Pi.single j (1 : ℂ))) :=
            (ContinuousLinearMap.apply ℂ (LSpace r) (Pi.single j (1 : ℂ) : LSpace r)).continuous
          exact (continuous_apply i).comp h1 }
    exact eL.contDiff
  have hre : ContDiff ℝ ∞ (fun a : ESpace r => (matEntry a i j).re) :=
    Complex.reCLM.contDiff.comp hent
  have him : ContDiff ℝ ∞ (fun a : ESpace r => (matEntry a i j).im) :=
    Complex.imCLM.contDiff.comp hent
  have hns : (fun a : ESpace r => Complex.normSq (matEntry a i j)) =
      fun a => (matEntry a i j).re * (matEntry a i j).re + (matEntry a i j).im * (matEntry a i j).im := by
    ext a; simp [Complex.normSq_apply]
  rw [hns]
  exact (hre.mul hre).add (him.mul him)

lemma continuous_frobNormE (r : ℕ) : Continuous (frobNormE (r := r)) :=
  Real.continuous_sqrt.comp (contDiff_frobSqE r).continuous

lemma isOpen_frobBall {r : ℕ} (c : ESpace r) (ρ : ℝ) : IsOpen (frobBall c ρ) :=
  isOpen_lt ((continuous_frobNormE r).comp (continuous_id.sub continuous_const)) continuous_const

lemma convex_frobBall {r : ℕ} (c : ESpace r) (ρ : ℝ) : Convex ℝ (frobBall c ρ) := by
  intro x hx y hy a b ha hb hab
  change frobNormE (a • x + b • y - c) < ρ
  have hsplit : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    ext v i
    simp only [sub_apply, add_apply, smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul]
    have habC : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
    linear_combination (c v i) * habC
  rw [hsplit]
  have h1 : frobNormE (a • (x - c) + b • (y - c)) ≤
      frobNormE (a • (x - c)) + frobNormE (b • (y - c)) := frobNormE_add_le _ _
  rw [frobNormE_smul_real, frobNormE_smul_real, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  have hx' : frobNormE (x - c) < ρ := hx
  have hy' : frobNormE (y - c) < ρ := hy
  have h2 : a * frobNormE (x - c) + b * frobNormE (y - c) < a * ρ + b * ρ := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have h3 : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  linarith

lemma norm_le_mul_frobNormE {r : ℕ} (a : ESpace r) :
    ‖a‖ ≤ (r + 1 : ℝ) * frobNormE a := by
  have hnn : 0 ≤ (r + 1 : ℝ) * frobNormE a := mul_nonneg (by positivity) (frobNormE_nonneg a)
  refine ContinuousLinearMap.opNorm_le_bound a hnn fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hnn (norm_nonneg v))]
  intro i
  have hval : a v i = ∑ j : Fin (r + 1), matEntry a i j * v j := by
    have hv : v = ∑ j : Fin (r + 1), v j • (Pi.single j (1 : ℂ) : LSpace r) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, matEntry]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hval]
  have hent_le : ∀ j : Fin (r + 1), ‖matEntry a i j‖ ≤ frobNormE a := by
    intro j
    have hsq : ‖matEntry a i j‖ ^ 2 ≤ frobSqE a := by
      rw [← Complex.normSq_eq_norm_sq]
      unfold frobSqE
      have h1 : Complex.normSq (matEntry a i j) ≤ ∑ k : Fin (r + 1), Complex.normSq (matEntry a i k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ k : Fin (r + 1), Complex.normSq (matEntry a i k)) ≤
          ∑ l : Fin (r + 1), ∑ k : Fin (r + 1), Complex.normSq (matEntry a l k) :=
        Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      exact h1.trans h2
    calc ‖matEntry a i j‖ = Real.sqrt (‖matEntry a i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (frobSqE a) := Real.sqrt_le_sqrt hsq
  calc ‖∑ j : Fin (r + 1), matEntry a i j * v j‖
      ≤ ∑ j : Fin (r + 1), ‖matEntry a i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (r + 1), (frobNormE a * ‖v‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hent_le j) (norm_le_pi_norm v j) (norm_nonneg _) (frobNormE_nonneg a)
    _ = (r + 1 : ℝ) * frobNormE a * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

lemma frobNormE_zero {r : ℕ} : frobNormE (0 : ESpace r) = 0 := by
  simp [frobNormE, frobSqE, matEntry]

lemma mem_frobBall_self {r : ℕ} (c : ESpace r) {ρ : ℝ} (hρ : 0 < ρ) : c ∈ frobBall c ρ := by
  simp [frobBall, frobNormE_zero, hρ]

lemma frobBall_subset_frobBall_of_mem {r : ℕ} {a b : ESpace r} {ρ1 ρ2 : ℝ}
    (hab : frobNormE (a - b) < ρ1) :
    frobBall a ρ2 ⊆ frobBall b (ρ1 + ρ2) := by
  intro x hx
  change frobNormE (x - b) < ρ1 + ρ2
  have h : x - b = (x - a) + (a - b) := by abel
  rw [h]
  have htri := frobNormE_add_le (x - a) (a - b)
  have hx' : frobNormE (x - a) < ρ2 := hx
  linarith

-- Cover data for Gr r inside O_tub r

structure CoverData (r : ℕ) where
  K : ℕ
  hK : 0 < K
  ctr : Fin K → ESpace r
  hctr : ∀ α, ctr α ∈ Gr r
  δ : ℝ
  hδ : 0 < δ
  hball_O : ∀ a ∈ Gr r, frobBall a (2 * δ) ⊆ O_tub r
  hcover : Gr r ⊆ ⋃ α : Fin K, frobBall (ctr α) (δ / 2)

lemma exists_coverData (r : ℕ) : Nonempty (CoverData r) := by
  have hloc : ∀ x ∈ Gr r, ∃ ρ : ℝ, 0 < ρ ∧ frobBall x (2 * ρ) ⊆ O_tub r := by
    intro x hx
    rcases Metric.isOpen_iff.mp (isOpen_O_tub r) x (gr_subset_O_tub r hx) with ⟨ε, hε, hball⟩
    refine ⟨ε / (2 * (r + 1 : ℝ)), by positivity, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_le_mul_frobNormE (y - x)
    have h2 : frobNormE (y - x) < 2 * (ε / (2 * (r + 1 : ℝ))) := hy
    have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    calc ‖y - x‖ ≤ (r + 1 : ℝ) * frobNormE (y - x) := h1
      _ < (r + 1 : ℝ) * (2 * (ε / (2 * (r + 1 : ℝ)))) := mul_lt_mul_of_pos_left h2 hrpos
      _ = ε := by field_simp [hrpos.ne']
  choose ρ hρ_pos hρ_sub using fun x : Gr r => hloc x.1 x.2
  have hcov1 : Gr r ⊆ ⋃ x : Gr r, frobBall x.1 (ρ x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_frobBall_self x (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨S1, hS1⟩ := (isCompact_gr r).elim_finite_subcover
    (fun x : Gr r => frobBall x.1 (ρ x)) (fun x => isOpen_frobBall x.1 (ρ x)) hcov1
  have h0gr : (0 : ESpace r) ∈ Gr r := ⟨by simp, by ext v i; simp [adj, ofMat, matEntry]⟩
  have hS1_ne : S1.Nonempty := by
    have hmem := hS1 h0gr
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨x, hxS, _⟩
    exact ⟨x, hxS⟩
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := Finset.exists_min_image S1 (fun x => ρ x) hS1_ne
  let δ : ℝ := ρ x_min / 2
  have hδ : 0 < δ := half_pos (hρ_pos x_min)
  have hball_O : ∀ a ∈ Gr r, frobBall a (2 * δ) ⊆ O_tub r := by
    intro a ha
    have hmem := hS1 ha
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨x, hxS, hax⟩
    have hle : 2 * δ ≤ ρ x := by
      have := hx_min_le x hxS
      dsimp only [δ]; linarith
    refine (frobBall_subset_frobBall_of_mem hax).trans ?_
    intro y hy
    refine hρ_sub x ?_
    change frobNormE (y - x.1) < 2 * ρ x
    have hy' : frobNormE (y - x.1) < ρ x + 2 * δ := hy
    linarith
  have hcov2 : Gr r ⊆ ⋃ x : Gr r, frobBall x.1 (δ / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_frobBall_self x (half_pos hδ)⟩
  obtain ⟨S2, hS2⟩ := (isCompact_gr r).elim_finite_subcover
    (fun x : Gr r => frobBall x.1 (δ / 2)) (fun x => isOpen_frobBall x.1 (δ / 2)) hcov2
  have hS2_ne : S2.Nonempty := by
    have hmem := hS2 h0gr
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨x, hxS, _⟩
    exact ⟨x, hxS⟩
  let e : Fin S2.card ≃ S2 := (Fintype.equivFinOfCardEq (Fintype.card_coe S2)).symm
  refine ⟨⟨S2.card, Finset.card_pos.mpr hS2_ne, fun α => (e α).1.1, fun α => (e α).1.2,
    δ, hδ, hball_O, fun a ha => ?_⟩⟩
  have hmem := hS2 ha
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨x, hxS, hax⟩
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxS⟩, ?_⟩
  simpa using hax

-- Derived open sets and smooth partition of unity from CoverData

def UBall {r : ℕ} (C : CoverData r) (α : Fin C.K) : Set (ESpace r) :=
  frobBall (C.ctr α) C.δ

def UInter {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K) : Set (ESpace r) :=
  ⋂ k : Fin (p + 1), UBall C (I k)

lemma isOpen_UBall {r : ℕ} (C : CoverData r) (α : Fin C.K) : IsOpen (UBall C α) :=
  isOpen_frobBall _ _

lemma convex_UBall {r : ℕ} (C : CoverData r) (α : Fin C.K) : Convex ℝ (UBall C α) :=
  convex_frobBall _ _

lemma UBall_subset_O_tub {r : ℕ} (C : CoverData r) (α : Fin C.K) : UBall C α ⊆ O_tub r := by
  intro a ha
  refine C.hball_O (C.ctr α) (C.hctr α) ?_
  change frobNormE (a - C.ctr α) < 2 * C.δ
  have ha' : frobNormE (a - C.ctr α) < C.δ := ha
  linarith [C.hδ]

lemma isOpen_UInter {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K) :
    IsOpen (UInter C I) :=
  isOpen_iInter_of_finite fun k => isOpen_UBall C (I k)

lemma convex_UInter {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K) :
    Convex ℝ (UInter C I) :=
  convex_iInter fun k => convex_UBall C (I k)

lemma UInter_subset_O_tub {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K) :
    UInter C I ⊆ O_tub r :=
  fun _ ha => UBall_subset_O_tub C (I 0) (Set.mem_iInter.mp ha 0)

def O2Set {r : ℕ} (C : CoverData r) : Set (ESpace r) :=
  {a : ESpace r | ∃ x ∈ Gr r, frobNormE (a - x) < C.δ / 4}

lemma isOpen_O2Set {r : ℕ} (C : CoverData r) : IsOpen (O2Set C) := by
  have heq : O2Set C = ⋃ x : Gr r, frobBall x.1 (C.δ / 4) := by
    ext a; simp [O2Set, frobBall]
  rw [heq]
  exact isOpen_iUnion fun x => isOpen_frobBall x.1 (C.δ / 4)

lemma gr_subset_O2Set {r : ℕ} (C : CoverData r) : Gr r ⊆ O2Set C :=
  fun a ha => ⟨a, ha, by simp [frobNormE_zero, C.hδ]⟩

lemma conjE_mapsTo_O2Set {r : ℕ} (C : CoverData r) (g : UGroup r) :
    MapsTo (conjE g) (O2Set C) (O2Set C) := by
  rintro a ⟨x, hx, hax⟩
  refine ⟨conjE g x, conjE_mem_gr g hx, ?_⟩
  rw [← conjE_sub, frobNormE_conjE]
  exact hax

lemma O2Set_covered_34 {r : ℕ} (C : CoverData r) {a : ESpace r} (ha : a ∈ O2Set C) :
    ∃ α : Fin C.K, frobNormE (a - C.ctr α) < 3 * C.δ / 4 := by
  rcases ha with ⟨x, hx, hax⟩
  have hcov := C.hcover hx
  simp only [Set.mem_iUnion] at hcov
  rcases hcov with ⟨α, hxα⟩
  refine ⟨α, ?_⟩
  have hsplit : a - C.ctr α = (a - x) + (x - C.ctr α) := by abel
  rw [hsplit]
  have htri := frobNormE_add_le (a - x) (x - C.ctr α)
  have hxα' : frobNormE (x - C.ctr α) < C.δ / 2 := hxα
  linarith

def bumpPhi {r : ℕ} (C : CoverData r) (α : Fin C.K) (a : ESpace r) : ℝ :=
  Real.smoothTransition (((7 * C.δ / 8) ^ 2 - frobSqE (a - C.ctr α)) / C.δ ^ 2)

lemma contDiff_bumpPhi {r : ℕ} (C : CoverData r) (α : Fin C.K) :
    ContDiff ℝ ∞ (bumpPhi C α) := by
  unfold bumpPhi
  refine (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ?_
  have h1 : ContDiff ℝ ∞ (fun a : ESpace r => (7 * C.δ / 8) ^ 2 - frobSqE (a - C.ctr α)) :=
    contDiff_const.sub ((contDiff_frobSqE r).comp (contDiff_id.sub contDiff_const))
  exact h1.div_const (C.δ ^ 2)

lemma bumpPhi_nonneg {r : ℕ} (C : CoverData r) (α : Fin C.K) (a : ESpace r) :
    0 ≤ bumpPhi C α a := by
  unfold bumpPhi
  by_cases h : 0 < ((7 * C.δ / 8) ^ 2 - frobSqE (a - C.ctr α)) / C.δ ^ 2
  · exact (Real.smoothTransition.pos_of_pos h).le
  · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)]

lemma bumpPhi_pos_of_lt {r : ℕ} (C : CoverData r) (α : Fin C.K) {a : ESpace r}
    (ha : frobNormE (a - C.ctr α) < 7 * C.δ / 8) :
    0 < bumpPhi C α a := by
  unfold bumpPhi
  refine Real.smoothTransition.pos_of_pos (div_pos ?_ (sq_pos_of_pos C.hδ))
  rw [← frobNormE_sq]
  have hnn := frobNormE_nonneg (a - C.ctr α)
  nlinarith

lemma bumpPhi_zero_of_ge {r : ℕ} (C : CoverData r) (α : Fin C.K) {a : ESpace r}
    (ha : 7 * C.δ / 8 ≤ frobNormE (a - C.ctr α)) :
    bumpPhi C α a = 0 := by
  unfold bumpPhi
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg C.δ))
  rw [← frobNormE_sq]
  have hnn : 0 ≤ 7 * C.δ / 8 := by linarith [C.hδ]
  nlinarith

def W0Set {r : ℕ} (C : CoverData r) : Set (ESpace r) :=
  {a : ESpace r | 0 < ∑ α : Fin C.K, bumpPhi C α a}

lemma isOpen_W0Set {r : ℕ} (C : CoverData r) : IsOpen (W0Set C) :=
  isOpen_lt continuous_const (continuous_finsetSum _ fun α _ => (contDiff_bumpPhi C α).continuous)

lemma O2Set_subset_W0Set {r : ℕ} (C : CoverData r) : O2Set C ⊆ W0Set C := by
  intro a ha
  rcases O2Set_covered_34 C ha with ⟨α, hα⟩
  have hpos : 0 < bumpPhi C α a := bumpPhi_pos_of_lt C α (by linarith [C.hδ])
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun β _ => bumpPhi_nonneg C β a) (Finset.mem_univ α))

def pouRho {r : ℕ} (C : CoverData r) (α : Fin C.K) (a : ESpace r) : ℝ :=
  bumpPhi C α a / ∑ β : Fin C.K, bumpPhi C β a

lemma contDiffOn_pouRho {r : ℕ} (C : CoverData r) (α : Fin C.K) :
    ContDiffOn ℝ ∞ (pouRho C α) (W0Set C) := by
  unfold pouRho
  refine (contDiff_bumpPhi C α).contDiffOn.div ?_ (fun a ha => ne_of_gt ha)
  exact (ContDiff.sum fun β _ => contDiff_bumpPhi C β).contDiffOn

lemma sum_pouRho {r : ℕ} (C : CoverData r) {a : ESpace r} (ha : a ∈ W0Set C) :
    ∑ α : Fin C.K, pouRho C α a = 1 := by
  unfold pouRho
  rw [← Finset.sum_div, div_self (ne_of_gt ha)]

lemma pouRho_eventuallyEq_zero {r : ℕ} (C : CoverData r) (α : Fin C.K) {a : ESpace r}
    (ha : 7 * C.δ / 8 < frobNormE (a - C.ctr α)) :
    pouRho C α =ᶠ[𝓝 a] 0 := by
  have hopen : IsOpen {b : ESpace r | 7 * C.δ / 8 < frobNormE (b - C.ctr α)} :=
    isOpen_lt continuous_const ((continuous_frobNormE r).comp (continuous_id.sub continuous_const))
  filter_upwards [hopen.mem_nhds ha] with b hb
  simp [pouRho, bumpPhi_zero_of_ge C α (le_of_lt hb)]

lemma pouRho_eventuallyEq_zero_of_notMem {r : ℕ} (C : CoverData r) (α : Fin C.K) {a : ESpace r}
    (ha : a ∉ UBall C α) :
    pouRho C α =ᶠ[𝓝 a] 0 := by
  refine pouRho_eventuallyEq_zero C α ?_
  have hge : C.δ ≤ frobNormE (a - C.ctr α) := le_of_not_gt ha
  linarith [C.hδ]

-- Section 2: Differential form algebra helpers

lemma extDeriv_zero_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} (x : E) :
    extDeriv (fun _ : E => (0 : E [⋀^Fin q]→L[ℝ] ℂ)) x = 0 := by
  ext v
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

lemma extDeriv_const_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (c : E [⋀^Fin q]→L[ℝ] ℂ) (x : E) :
    extDeriv (fun _ : E => c) x = 0 := by
  ext v
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

lemma extDeriv_finsetSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    {ι : Type*} (I : Finset ι) (f : ι → AmbientForm E q) (x : E)
    (hf : ∀ i ∈ I, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun a => ∑ i ∈ I, f i a) x = ∑ i ∈ I, extDeriv (f i) x := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact extDeriv_zero_at x
  | @insert a t hat ih =>
    have heq : (fun b => ∑ i ∈ insert a t, f i b) = f a + (fun b => ∑ i ∈ t, f i b) := by
      ext b; simp [Finset.sum_insert hat]
    rw [heq, Finset.sum_insert hat]
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : DifferentiableAt ℝ (fun b => ∑ i ∈ t, f i b) x :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [extDeriv_add hfa hft, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma contDiffOn_extDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    {V : Set E} (hV : IsOpen V) {η : AmbientForm E q} (hη : ContDiffOn ℝ ∞ η V) :
    ContDiffOn ℝ ∞ (extDeriv η) V :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn
    (hη.fderiv_of_isOpen hV (by simp))

lemma contDiffOn_pouRho_smul {r q : ℕ} (C : CoverData r) (γ : Fin C.K)
    {S : Set (ESpace r)} (hS : IsOpen S)
    {η : AmbientForm (ESpace r) q} (hη : ContDiffOn ℝ ∞ η (S ∩ UBall C γ)) :
    ContDiffOn ℝ ∞ (fun a => pouRho C γ a • η a) (S ∩ W0Set C) := by
  intro a ⟨haS, haW⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases haU : a ∈ UBall C γ
  · have hρ : ContDiffAt ℝ ∞ (pouRho C γ) a :=
      (contDiffOn_pouRho C γ).contDiffAt ((isOpen_W0Set C).mem_nhds haW)
    have hη' : ContDiffAt ℝ ∞ η a :=
      hη.contDiffAt ((hS.inter (isOpen_UBall C γ)).mem_nhds ⟨haS, haU⟩)
    exact hρ.smul hη'
  · have hzero : (fun b => pouRho C γ b • η b) =ᶠ[𝓝 a] (fun _ => 0) := by
      filter_upwards [pouRho_eventuallyEq_zero_of_notMem C γ haU] with b hb
      ext v; simp [hb]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

-- Section 3: Retraction pullback cocycle hO on O_tub r

private def retSimp {r k : ℕ} (s : Simplex k (ESpace r)) : Simplex k (ESpace r) :=
  if h : Set.range s ⊆ O_tub r then
    ⟨fun t => R_tub r (s t), (continuousOn_R_tub r).comp_continuous s.continuous (fun t => h ⟨t, rfl⟩)⟩
  else s

private def retChain (r k : ℕ) : Chain k (ESpace r) →ₗ[ℚ] Chain k (ESpace r) :=
  Finsupp.lmapDomain ℚ ℚ (retSimp (r := r))

private lemma retSimp_face {r k : ℕ} {s : Simplex (k + 1) (ESpace r)} (hs : Set.range s ⊆ O_tub r)
    (i : Fin (k + 2)) :
    retSimp (simplexFace s i) = simplexFace (retSimp s) i := by
  have hfi : Set.range (simplexFace s i) ⊆ O_tub r := by
    rintro _ ⟨t, rfl⟩
    exact hs ⟨_root_.stdSimplex.map i.succAbove t, rfl⟩
  apply ContinuousMap.ext; intro t
  change retSimp (simplexFace s i) t = (retSimp s) (_root_.stdSimplex.map i.succAbove t)
  unfold retSimp
  rw [dif_pos hfi, dif_pos hs]
  rfl

private lemma retChain_boundary {r k : ℕ} {z : Chain (k + 1) (ESpace r)} (hz : ChainIn (O_tub r) z) :
    retChain r k (boundary k z) = boundary k (retChain r (k + 1) z) := by
  have hsub : z ∈ Submodule.span ℚ
      {a : Chain (k + 1) (ESpace r) | ∃ s : Simplex (k + 1) (ESpace r),
        Set.range s ⊆ O_tub r ∧ a = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single z, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one s (z s)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨s, fun _ ⟨t, ht⟩ => ht ▸ hz s (Finsupp.mem_support_iff.mp hs) t, rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [retChain, boundary, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single,
      one_smul, map_sum, Finsupp.mapDomain_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [retSimp_face hs i]
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro q x _ hx; simp [map_smul, hx]

private lemma chainIn_retChain {r k : ℕ} {z : Chain k (ESpace r)} (hz : ChainIn (O_tub r) z) :
    ChainIn (Gr r) (retChain r k z) := by
  intro σ hσ t
  have hsub := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hσ)
  rcases Finset.mem_image.mp hsub with ⟨s, hs, rfl⟩
  have hsO : Set.range s ⊆ O_tub r := fun _ ⟨u, hu⟩ => hu ▸ hz s (Finsupp.mem_support_iff.mp hs) u
  simp only [retSimp, hsO, ↓reduceDIte, ContinuousMap.coe_mk]
  exact R_tub_mapsTo_gr r (hsO ⟨t, rfl⟩)

private lemma retChain_eq_self_of_gr {r k : ℕ} {y : Chain k (ESpace r)} (hy : ChainIn (Gr r) y) :
    retChain r k y = y := by
  have hsub : y ∈ Submodule.span ℚ
      {a : Chain k (ESpace r) | ∃ s : Simplex k (ESpace r),
        Set.range s ⊆ Gr r ∧ a = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single y, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one s (y s)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨s, fun _ ⟨t, ht⟩ => ht ▸ hy s (Finsupp.mem_support_iff.mp hs) t, rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [retChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    have hsO : Set.range s ⊆ O_tub r := hs.trans (gr_subset_O_tub r)
    apply ContinuousMap.ext; intro t
    simp only [retSimp, hsO, ↓reduceDIte, ContinuousMap.coe_mk]
    exact R_tub_eq_self_of_gr (hs ⟨t, rfl⟩)
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro q x _ hx; simp [map_smul, hx]

-- Section 4: Čech operators (coboundary δ, boundary ∂_Čech, adjointness, and Čech-cone)

def cechDiff {K p : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin (p + 1) → Fin K) → M) (J : Fin (p + 2) → Fin K) : M :=
  ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • F (J ∘ i.succAbove)

def cechDiffQ {K p : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : (Fin (p + 1) → Fin K) → M) (J : Fin (p + 2) → Fin K) : M :=
  ∑ i : Fin (p + 2), ((-1 : ℚ) ^ i.val) • F (J ∘ i.succAbove)

lemma cechDiff_cechDiff {K p : ℕ}
    (F : (Fin (p + 1) → Fin K) → ℂ) (J : Fin (p + 3) → Fin K) :
    cechDiff (cechDiff F) J = 0 := by
  unfold cechDiff
  have hrew : ∑ i : Fin (p + 3), ((-1 : ℂ) ^ i.val) •
        ∑ j : Fin (p + 2), ((-1 : ℂ) ^ j.val) • F ((J ∘ i.succAbove) ∘ j.succAbove) =
      ∑ i : Fin (p + 3), ∑ j : Fin (p + 2),
        ((-1 : ℚ) ^ (i.val + j.val)) • F ((J ∘ i.succAbove) ∘ j.succAbove) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← pow_add, ← Rat.cast_smul_eq_qsmul ℂ]
    congr 1; push_cast; rfl
  rw [hrew]
  refine sum_alt_fin_cancel (fun i j => F ((J ∘ i.succAbove) ∘ j.succAbove)) ?_
  intro i j hij
  congr 1
  funext t
  change J ((j.succAbove ∘ i.succAbove) t) = J ((i.castSucc.succAbove ∘ (j.pred _).succAbove) t)
  rw [fin_succAbove_comp_le hij]

def cechBd {K p q : ℕ} {E : Type*} [TopologicalSpace E]
    (Z : (Fin (p + 2) → Fin K) → Chain q E) (I : Fin (p + 1) → Fin K) : Chain q E :=
  ∑ i : Fin (p + 2), ((-1 : ℚ) ^ i.val) • ∑ γ : Fin K, Z (i.insertNth γ I)

def cechAug {K q : ℕ} {E : Type*} [TopologicalSpace E]
    (Z : (Fin 1 → Fin K) → Chain q E) : Chain q E :=
  ∑ α : Fin K, Z (fun _ => α)

lemma cechBd_boundary_comm {K p q : ℕ} {E : Type*} [TopologicalSpace E]
    (Z : (Fin (p + 2) → Fin K) → Chain (q + 1) E) (I : Fin (p + 1) → Fin K) :
    cechBd (fun J => boundary q (Z J)) I = boundary q (cechBd Z I) := by
  unfold cechBd
  simp only [map_sum, map_smul]

lemma cechAug_boundary_comm {K q : ℕ} {E : Type*} [TopologicalSpace E]
    (Z : (Fin 1 → Fin K) → Chain (q + 1) E) :
    cechAug (fun I => boundary q (Z I)) = boundary q (cechAug Z) := by
  unfold cechAug
  simp only [map_sum]

lemma cech_adjoint {K p q : ℕ} {E : Type*} [TopologicalSpace E]
    (F : (Fin (p + 1) → Fin K) → Chain q E →ₗ[ℚ] ℂ)
    (Z : (Fin (p + 2) → Fin K) → Chain q E) :
    (∑ J : Fin (p + 2) → Fin K,
      ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * F (J ∘ i.succAbove) (Z J)) =
    ∑ I : Fin (p + 1) → Fin K, F I (cechBd Z I) := by
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (p + 2),
      (∑ J : Fin (p + 2) → Fin K, ((-1 : ℂ) ^ i.val) * F (J ∘ i.succAbove) (Z J)) =
      ∑ I : Fin (p + 1) → Fin K, F I (((-1 : ℚ) ^ i.val) • ∑ γ : Fin K, Z (i.insertNth γ I)) := by
    intro i
    let e : (Fin K × (Fin (p + 1) → Fin K)) ≃ (Fin (p + 2) → Fin K) :=
      { toFun := fun p => i.insertNth p.1 p.2
        invFun := fun J => (J i, J ∘ i.succAbove)
        left_inv := fun ⟨γ, I⟩ => Prod.ext (by simp) (funext fun k => by simp)
        right_inv := fun J => by
          ext k
          by_cases hk : k = i
          · subst hk; simp
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
            simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hcomp : ∀ γ : Fin K, (e (γ, I)) ∘ i.succAbove = I := fun γ => by
      ext k; simp [e]
    simp_rw [hcomp, ← Finset.mul_sum]
    rw [map_smul, map_sum]
    change ((-1 : ℂ) ^ i.val) * _ = (((-1 : ℚ) ^ i.val : ℚ) : ℂ) * _
    congr 1; push_cast; rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← map_sum]
  rfl

-- Section 5: Downward Singular → Čech descent (h^{p, q}, k^{p, q}, c_I)

private def basePt {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K) : ESpace r :=
  if h : (UInter C I).Nonempty then Classical.choose h else 0

private lemma basePt_mem {r : ℕ} (C : CoverData r) {p : ℕ} (I : Fin (p + 1) → Fin C.K)
    (h : (UInter C I).Nonempty) :
    basePt C I ∈ UInter C I := by
  simp only [basePt, h, ↓reduceDIte]
  exact Classical.choose_spec h

structure DownLevel {r : ℕ} (C : CoverData r) (p q : ℕ) where
  hmap : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r) →ₗ[ℚ] ℂ
  hbd : ∀ (I : Fin (p + 1) → Fin C.K) (z : Chain (q + 1) (ESpace r)),
    ChainIn (UInter C I) z → hmap I (boundary q z) = 0
  hcech : ∀ (J : Fin (p + 2) → Fin C.K) (c : Chain q (ESpace r)),
    ChainIn (UInter C J) c →
      ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * hmap (J ∘ i.succAbove) c = 0

private def downBase {r m : ℕ} (C : CoverData r)
    (h : Chain m (ESpace r) →ₗ[ℚ] ℚ)
    (hbd : ∀ z : Chain (m + 1) (ESpace r), ChainIn (Idem r) z → h (boundary m z) = 0) :
    DownLevel C 0 m where
  hmap := fun _ =>
    { toFun := fun c => (h (retChain r m c) : ℂ)
      map_add' := fun a b => by simp
      map_smul' := fun q a => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, Rat.cast_mul] }
  hbd := fun I z hz => by
    have hzO : ChainIn (O_tub r) z := fun s hs t => UInter_subset_O_tub C I (hz s hs t)
    change (h (retChain r m (boundary m z)) : ℂ) = 0
    rw [retChain_boundary hzO]
    have hgr : ChainIn (Idem r) (retChain r (m + 1) z) :=
      fun s hs t => (chainIn_retChain hzO s hs t).1
    rw [hbd _ hgr, Rat.cast_zero]
  hcech := fun J c _ => by
    rw [Fin.sum_univ_two]
    simp

private def kMap {r p q : ℕ} (C : CoverData r) (D : DownLevel C p (q + 1))
    (I : Fin (p + 1) → Fin C.K) : Chain q (ESpace r) →ₗ[ℚ] ℂ :=
  (D.hmap I).comp (conePt (basePt C I) q)

private lemma kMap_boundary {r p q : ℕ} (C : CoverData r) (D : DownLevel C p (q + 1))
    (I : Fin (p + 1) → Fin C.K) {z : Chain (q + 1) (ESpace r)} (hz : ChainIn (UInter C I) z) :
    kMap C D I (boundary q z) = D.hmap I z := by
  by_cases hne : (UInter C I).Nonempty
  · have hcone : ChainIn (UInter C I) (conePt (basePt C I) (q + 1) z) :=
      chainIn_conePt (convex_UInter C I) (basePt_mem C I hne) hz
    have h0 := D.hbd I _ hcone
    rw [boundary_conePt_succ, map_sub] at h0
    change D.hmap I (conePt (basePt C I) q (boundary q z)) = D.hmap I z
    linear_combination -h0
  · have hz0 : z = 0 := by
      ext s
      by_contra hne_s
      have hmem := hz s hne_s (_root_.stdSimplex.vertex 0)
      exact hne ⟨s (_root_.stdSimplex.vertex 0), hmem⟩
    subst hz0; simp

private def downStep {r p q : ℕ} (C : CoverData r) (D : DownLevel C p (q + 1)) :
    DownLevel C (p + 1) q where
  hmap := fun J =>
    { toFun := fun c => ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * kMap C D (J ∘ i.succAbove) c
      map_add' := fun a b => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r_s a => by
        simp only [map_smul, RingHom.id_apply]
        have hcast : ∀ i : Fin (p + 2),
            ((-1 : ℂ) ^ i.val) * (r_s • kMap C D (J ∘ i.succAbove) a) =
            r_s • (((-1 : ℂ) ^ i.val) * kMap C D (J ∘ i.succAbove) a) := fun i => by
          rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, smul_eq_mul]
          ring
        simp_rw [hcast, ← Finset.smul_sum] }
  hbd := fun J z hz => by
    change ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * kMap C D (J ∘ i.succAbove) (boundary q z) = 0
    have hsub : ∀ i : Fin (p + 2), ChainIn (UInter C (J ∘ i.succAbove)) z := fun i s hs t =>
      Set.mem_iInter.mpr fun k => Set.mem_iInter.mp (hz s hs t) (i.succAbove k)
    have heq : ∀ i : Fin (p + 2), kMap C D (J ∘ i.succAbove) (boundary q z) = D.hmap (J ∘ i.succAbove) z :=
      fun i => kMap_boundary C D (J ∘ i.succAbove) (hsub i)
    simp_rw [heq]
    exact D.hcech J z hz
  hcech := fun J c _ => by
    exact cechDiff_cechDiff (fun I => kMap C D I c) J

-- At (p, q = 0), h^{p, 0}_I is constant on U_I

private def cechConst {r p : ℕ} (C : CoverData r) (D0 : DownLevel C p 0)
    (I : Fin (p + 1) → Fin C.K) : ℂ :=
  if (UInter C I).Nonempty then
    D0.hmap I (Finsupp.single (constSimp 0 (basePt C I)) 1)
  else 0

private lemma downLevel_zero_eq_const {r p : ℕ} (C : CoverData r) (D0 : DownLevel C p 0)
    (I : Fin (p + 1) → Fin C.K) {c : Chain 0 (ESpace r)} (hc : ChainIn (UInter C I) c) :
    D0.hmap I c = (augChain c : ℂ) * cechConst C D0 I := by
  by_cases hne : (UInter C I).Nonempty
  · have hcone : ChainIn (UInter C I) (conePt (basePt C I) 0 c) :=
      chainIn_conePt (convex_UInter C I) (basePt_mem C I hne) hc
    have h0 := D0.hbd I _ hcone
    rw [boundary_conePt_zero, map_sub, map_smul] at h0
    have hsm : augChain c • D0.hmap I (Finsupp.single (constSimp 0 (basePt C I)) 1) =
        (augChain c : ℂ) * cechConst C D0 I := by
      simp only [cechConst, hne, ↓reduceIte]
      rw [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    linear_combination h0 + hsm
  · have hc0 : c = 0 := by
      ext s
      by_contra hne_s
      exact hne ⟨s (_root_.stdSimplex.vertex 0), hc s hne_s (_root_.stdSimplex.vertex 0)⟩
    subst hc0; simp

-- Section 6: Upward Čech → de Rham ascent (η^{p, q}, θ^{p, q}, η_0)

structure UpLevel {r : ℕ} (C : CoverData r) (p q : ℕ) where
  form : (Fin (p + 1) → Fin C.K) → AmbientForm (ESpace r) q
  hsmooth : ∀ I : Fin (p + 1) → Fin C.K, ContDiffOn ℝ ∞ (form I) (UInter C I ∩ W0Set C)
  hclosed : ∀ (I : Fin (p + 1) → Fin C.K) (a : ESpace r),
    a ∈ UInter C I ∩ W0Set C → extDeriv (form I) a = 0
  hcech : ∀ (J : Fin (p + 2) → Fin C.K) (a : ESpace r),
    a ∈ UInter C J ∩ W0Set C →
      ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • form (J ∘ i.succAbove) a = 0

private def upBase {r p : ℕ} (C : CoverData r) (D0 : DownLevel C p 0) : UpLevel C p 0 where
  form := fun I _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (ESpace r) (Fin 0) (cechConst C D0 I)
  hsmooth := fun _ => contDiffOn_const
  hclosed := fun I a _ => extDeriv_const_at _ a
  hcech := fun J a ⟨haJ, _⟩ => by
    ext v
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul]
    change ∑ i : Fin (p + 2), (-1 : ℂ) ^ i.val * cechConst C D0 (J ∘ i.succAbove) = 0
    have hpt_in : ∀ i : Fin (p + 2), ChainIn (UInter C (J ∘ i.succAbove)) (Finsupp.single (constSimp 0 a) 1) := by
      intro i s hs t
      have heq : s = constSimp 0 a := by by_contra h; exact hs (Finsupp.single_eq_of_ne h)
      rw [heq]
      exact Set.mem_iInter.mpr fun k => Set.mem_iInter.mp haJ (i.succAbove k)
    have hpt_J : ChainIn (UInter C J) (Finsupp.single (constSimp 0 a) 1) := by
      intro s hs t
      have heq : s = constSimp 0 a := by by_contra h; exact hs (Finsupp.single_eq_of_ne h)
      rw [heq]; exact haJ
    have hconst_eq : ∀ i : Fin (p + 2),
        cechConst C D0 (J ∘ i.succAbove) = D0.hmap (J ∘ i.succAbove) (Finsupp.single (constSimp 0 a) 1) := by
      intro i
      have h1 := downLevel_zero_eq_const C D0 (J ∘ i.succAbove) (hpt_in i)
      simp only [augChain, Finsupp.linearCombination_single, one_smul, Rat.cast_one, one_mul] at h1
      exact h1.symm
    simp_rw [hconst_eq]
    exact D0.hcech J _ hpt_J

private def thetaForm {r p q : ℕ} (C : CoverData r) (U : UpLevel C (p + 1) q)
    (I : Fin (p + 1) → Fin C.K) : AmbientForm (ESpace r) q :=
  fun a => ∑ γ : Fin C.K, pouRho C γ a • U.form (Fin.cons γ I) a

private lemma contDiffOn_thetaForm {r p q : ℕ} (C : CoverData r) (U : UpLevel C (p + 1) q)
    (I : Fin (p + 1) → Fin C.K) :
    ContDiffOn ℝ ∞ (thetaForm C U I) (UInter C I ∩ W0Set C) := by
  unfold thetaForm
  refine ContDiffOn.sum fun γ _ => ?_
  have hsub : UInter C I ∩ W0Set C ∩ UBall C γ ⊆ UInter C (Fin.cons γ I) ∩ W0Set C := by
    rintro a ⟨⟨haI, haW⟩, haγ⟩
    refine ⟨Set.mem_iInter.mpr fun k => ?_, haW⟩
    refine Fin.cases ?_ ?_ k
    · simpa using haγ
    · intro i; simpa using Set.mem_iInter.mp haI i
  have hsm : ContDiffOn ℝ ∞ (U.form (Fin.cons γ I)) ((UInter C I ∩ W0Set C) ∩ UBall C γ) :=
    (U.hsmooth (Fin.cons γ I)).mono hsub
  have h2 := contDiffOn_pouRho_smul C γ ((isOpen_UInter C I).inter (isOpen_W0Set C)) hsm
  refine h2.mono ?_
  rintro a ⟨haI, haW⟩
  exact ⟨⟨haI, haW⟩, haW⟩

private lemma cechDiff_thetaForm {r p q : ℕ} (C : CoverData r) (U : UpLevel C (p + 1) q)
    (J : Fin (p + 2) → Fin C.K) {a : ESpace r} (ha : a ∈ UInter C J ∩ W0Set C) :
    ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) a = U.form J a := by
  rcases ha with ⟨haJ, haW⟩
  unfold thetaForm
  have hswap : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) •
        ∑ γ : Fin C.K, pouRho C γ a • U.form (Fin.cons γ (J ∘ i.succAbove)) a =
      ∑ γ : Fin C.K, pouRho C γ a •
        ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • U.form (Fin.cons γ (J ∘ i.succAbove)) a := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  rw [hswap]
  have hterm : ∀ γ : Fin C.K,
      pouRho C γ a • ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • U.form (Fin.cons γ (J ∘ i.succAbove)) a =
      pouRho C γ a • U.form J a := by
    intro γ
    by_cases haγ : a ∈ UBall C γ
    · have haCons : a ∈ UInter C (Fin.cons γ J) ∩ W0Set C := by
        refine ⟨Set.mem_iInter.mpr fun k => ?_, haW⟩
        refine Fin.cases ?_ ?_ k
        · simpa using haγ
        · intro i; simpa using Set.mem_iInter.mp haJ i
      have h0 := U.hcech (Fin.cons γ J) a haCons
      rw [Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at h0
      have h0head : Fin.cons γ J ∘ (0 : Fin (p + 3)).succAbove = J := by
        ext k; simp
      have h0tail : ∀ i : Fin (p + 2),
          Fin.cons γ J ∘ i.succ.succAbove = Fin.cons γ (J ∘ i.succAbove) := by
        intro i; ext k
        refine Fin.cases ?_ ?_ k
        · have h0eq : i.succ.succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
          simp [h0eq]
        · intro b
          have hseq : i.succ.succAbove b.succ = (i.succAbove b).succ := by
            apply Fin.ext
            by_cases hlt : b.castSucc < i
            · simp [Fin.succAbove, hlt]
            · simp [Fin.succAbove, hlt]
          simp [hseq]
      rw [h0head] at h0
      simp_rw [h0tail] at h0
      have hneg : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ (i.val + 1)) • U.form (Fin.cons γ (J ∘ i.succAbove)) a =
          -(∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • U.form (Fin.cons γ (J ∘ i.succAbove)) a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext v; simp [pow_succ]
      rw [hneg] at h0
      have heq : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • U.form (Fin.cons γ (J ∘ i.succAbove)) a = U.form J a :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0) |>.symm
      rw [heq]
    · have hρ0 : pouRho C γ a = 0 := (pouRho_eventuallyEq_zero_of_notMem C γ haγ).eq_of_nhds
      ext v; simp [hρ0]
  simp_rw [hterm, ← Finset.sum_smul, sum_pouRho C haW, one_smul]

private def upStep {r p q : ℕ} (C : CoverData r) (U : UpLevel C (p + 1) q) :
    UpLevel C p (q + 1) where
  form := fun I => extDeriv (thetaForm C U I)
  hsmooth := fun I =>
    contDiffOn_extDeriv ((isOpen_UInter C I).inter (isOpen_W0Set C)) (contDiffOn_thetaForm C U I)
  hclosed := fun I a ha => by
    have hcd : ContDiffAt ℝ ∞ (thetaForm C U I) a :=
      (contDiffOn_thetaForm C U I).contDiffAt (((isOpen_UInter C I).inter (isOpen_W0Set C)).mem_nhds ha)
    exact extDeriv_extDeriv_apply hcd (by simp; exact WithTop.coe_le_coe.mpr le_top)
  hcech := fun J a ha => by
    have hopen : IsOpen (UInter C J ∩ W0Set C) := (isOpen_UInter C J).inter (isOpen_W0Set C)
    have hsub : ∀ i : Fin (p + 2), UInter C J ∩ W0Set C ⊆ UInter C (J ∘ i.succAbove) ∩ W0Set C :=
      fun i x ⟨hxJ, hxW⟩ => ⟨Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hxJ (i.succAbove k), hxW⟩
    have hdiff : ∀ i : Fin (p + 2),
        DifferentiableAt ℝ (fun b => ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) b) a := by
      intro i
      have hcd := (contDiffOn_thetaForm C U (J ∘ i.succAbove)).contDiffAt
        (((isOpen_UInter C (J ∘ i.succAbove)).inter (isOpen_W0Set C)).mem_nhds (hsub i ha))
      have hda : DifferentiableAt ℝ (thetaForm C U (J ∘ i.succAbove)) a :=
        hcd.differentiableAt (by simp)
      rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs : (-1 : ℂ) ^ i.val = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
        have heq : (fun b => ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) b) =
            thetaForm C U (J ∘ i.succAbove) := by ext b v; simp [hs]
        rw [heq]; exact hda
      · have hs : (-1 : ℂ) ^ i.val = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
        have heq : (fun b => ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) b) =
            fun b => -(thetaForm C U (J ∘ i.succAbove) b) := by
          ext b v; simp [hs]
        rw [heq]; exact hda.neg
    have hlin : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • extDeriv (thetaForm C U (J ∘ i.succAbove)) a =
        extDeriv (fun b => ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) b) a := by
      rw [extDeriv_finsetSum Finset.univ _ a (fun i _ => hdiff i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs : (-1 : ℂ) ^ i.val = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
        simp [hs]
      · have hs : (-1 : ℂ) ^ i.val = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
        have hneg : (fun b => (-1 : ℂ) • thetaForm C U (J ∘ i.succAbove) b) =
            (-1 : ℝ) • thetaForm C U (J ∘ i.succAbove) := by
          ext b v; simp
        rw [hs, hneg, extDeriv_smul]
        ext v; simp
    rw [hlin]
    have hev : (fun b => ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) • thetaForm C U (J ∘ i.succAbove) b) =ᶠ[𝓝 a]
        U.form J := by
      filter_upwards [hopen.mem_nhds ha] with b hb
      exact cechDiff_thetaForm C U J hb
    rw [hev.extDeriv_eq]
    exact U.hclosed J a ha

private def upFromDown {r : ℕ} (C : CoverData r) :
    ∀ {p q : ℕ}, DownLevel C p q → UpLevel C p q
  | _, 0, D => upBase C D
  | _, _ + 1, D => upStep C (upFromDown C (downStep C D))

-- Global smooth closed m-form η_0 on W0Set C glued from UpLevel C 0 m

private def gluedForm {r m : ℕ} (C : CoverData r) (U0 : UpLevel C 0 m) :
    AmbientForm (ESpace r) m :=
  fun a => ∑ α : Fin C.K, pouRho C α a • U0.form (fun _ => α) a

private lemma gluedForm_eq_on_UBall {r m : ℕ} (C : CoverData r) (U0 : UpLevel C 0 m)
    (β : Fin C.K) {a : ESpace r} (ha : a ∈ UBall C β ∩ W0Set C) :
    gluedForm C U0 a = U0.form (fun _ => β) a := by
  rcases ha with ⟨haβ, haW⟩
  unfold gluedForm
  have hterm : ∀ α : Fin C.K,
      pouRho C α a • U0.form (fun _ => α) a = pouRho C α a • U0.form (fun _ => β) a := by
    intro α
    by_cases haα : a ∈ UBall C α
    · let J : Fin 2 → Fin C.K := Fin.cons β (fun _ => α)
      have haJ : a ∈ UInter C J ∩ W0Set C := by
        refine ⟨Set.mem_iInter.mpr fun k => ?_, haW⟩
        refine Fin.cases ?_ ?_ k
        · simpa [J] using haβ
        · intro i; simpa [J] using haα
      have h0 := U0.hcech J a haJ
      rw [Fin.sum_univ_two] at h0
      have hJ0 : J ∘ (0 : Fin 2).succAbove = fun _ => α := by ext k; fin_cases k; rfl
      have hJ1 : J ∘ (1 : Fin 2).succAbove = fun _ => β := by ext k; fin_cases k; rfl
      rw [hJ0, hJ1] at h0
      have heq : U0.form (fun _ => α) a = U0.form (fun _ => β) a := by
        ext v
        have hv := congrArg (fun f : ESpace r [⋀^Fin m]→L[ℝ] ℂ => f v) h0
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, smul_eq_mul, neg_one_mul] at hv
        change (U0.form (fun _ => α) a) v + -(U0.form (fun _ => β) a) v = 0 at hv
        linear_combination hv
      rw [heq]
    · have hρ0 : pouRho C α a = 0 := (pouRho_eventuallyEq_zero_of_notMem C α haα).eq_of_nhds
      ext v; simp [hρ0]
  simp_rw [hterm, ← Finset.sum_smul, sum_pouRho C haW, one_smul]

private lemma contDiffOn_gluedForm {r m : ℕ} (C : CoverData r) (U0 : UpLevel C 0 m) :
    ContDiffOn ℝ ∞ (gluedForm C U0) (W0Set C) := by
  unfold gluedForm
  refine ContDiffOn.sum fun α _ => ?_
  have hsub : W0Set C ∩ UBall C α ⊆ UInter C (fun _ : Fin 1 => α) ∩ W0Set C := by
    rintro a ⟨haW, haα⟩
    exact ⟨Set.mem_iInter.mpr fun _ => haα, haW⟩
  have hsm : ContDiffOn ℝ ∞ (U0.form (fun _ => α)) (W0Set C ∩ UBall C α) :=
    (U0.hsmooth (fun _ => α)).mono hsub
  have h2 := contDiffOn_pouRho_smul C α (isOpen_W0Set C) hsm
  refine h2.mono fun a ha => ⟨ha, ha⟩

private lemma extDeriv_gluedForm {r m : ℕ} (C : CoverData r) (U0 : UpLevel C 0 m)
    {a : ESpace r} (ha : a ∈ W0Set C) :
    extDeriv (gluedForm C U0) a = 0 := by
  have hex : ∃ β : Fin C.K, a ∈ UBall C β := by
    by_contra hall
    have hsum0 : ∑ β : Fin C.K, bumpPhi C β a = 0 := by
      refine Finset.sum_eq_zero fun β _ => ?_
      have hnot : a ∉ UBall C β := fun h => hall ⟨β, h⟩
      have hge : C.δ ≤ frobNormE (a - C.ctr β) := le_of_not_gt hnot
      exact bumpPhi_zero_of_ge C β (by linarith [C.hδ])
    have ha_pos : 0 < ∑ β : Fin C.K, bumpPhi C β a := ha
    linarith
  rcases hex with ⟨β, haβ⟩
  have hopen : IsOpen (UBall C β ∩ W0Set C) := (isOpen_UBall C β).inter (isOpen_W0Set C)
  have hev : gluedForm C U0 =ᶠ[𝓝 a] U0.form (fun _ => β) := by
    filter_upwards [hopen.mem_nhds ⟨haβ, ha⟩] with b hb
    exact gluedForm_eq_on_UBall C U0 β hb
  rw [hev.extDeriv_eq]
  exact U0.hclosed (fun _ => β) a ⟨Set.mem_iInter.mpr fun _ => haβ, ha⟩

-- Section 7: Combinatorial Čech-cone telescoping comparison

private def cechConeChain {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r))
    (γ0 : Simplex q (ESpace r) → Fin C.K)
    (J : Fin (p + 2) → Fin C.K) : Chain q (ESpace r) :=
  (W (J ∘ Fin.succ)).filter fun s => J 0 = γ0 s

private lemma cechConeChain_apply {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r))
    (γ0 : Simplex q (ESpace r) → Fin C.K)
    (J : Fin (p + 2) → Fin C.K) (s : Simplex q (ESpace r)) :
    cechConeChain C W γ0 J s = if J 0 = γ0 s then W (J ∘ Fin.succ) s else 0 := by
  simp [cechConeChain, Finsupp.filter_apply]

private lemma cechConeChain_isSmooth {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r))
    (hsm : ∀ I, IsSmoothChain (W I))
    (γ0 : Simplex q (ESpace r) → Fin C.K) (J : Fin (p + 2) → Fin C.K) :
    IsSmoothChain (cechConeChain C W γ0 J) := by
  intro s hs
  rw [cechConeChain_apply] at hs
  split_ifs at hs with h0
  · exact hsm (J ∘ Fin.succ) s hs
  · exact absurd rfl hs

private lemma cechConeChain_chainIn {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r))
    (hW : ∀ I, ChainIn (UInter C I ∩ W0Set C) (W I))
    (γ0 : Simplex q (ESpace r) → Fin C.K)
    (hγ0 : ∀ I s, W I s ≠ 0 → Set.range s ⊆ UBall C (γ0 s))
    (J : Fin (p + 2) → Fin C.K) :
    ChainIn (UInter C J ∩ W0Set C) (cechConeChain C W γ0 J) := by
  intro s hs t
  rw [cechConeChain_apply] at hs
  split_ifs at hs with h0
  · have htail := hW (J ∘ Fin.succ) s hs t
    refine ⟨Set.mem_iInter.mpr fun k => ?_, htail.2⟩
    refine Fin.cases ?_ ?_ k
    · rw [h0]
      exact hγ0 (J ∘ Fin.succ) s hs ⟨t, rfl⟩
    · intro i
      exact Set.mem_iInter.mp htail.1 i
  · exact absurd rfl hs

private lemma cechBd_cechConeChain_zero {r q : ℕ} (C : CoverData r)
    (W : (Fin 1 → Fin C.K) → Chain q (ESpace r))
    (hcyc : cechAug W = 0)
    (γ0 : Simplex q (ESpace r) → Fin C.K) :
    cechBd (cechConeChain C W γ0) = W := by
  funext I
  ext s
  change (cechBd (cechConeChain C W γ0) I) s = W I s
  unfold cechBd
  rw [Finsupp.finsetSum_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_one_smul, Finsupp.neg_apply, Finsupp.finsetSum_apply, cechConeChain_apply]
  have h1 : (∑ γ : Fin C.K, if ((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
      W (((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) = W I s := by
    have hrew : ∀ γ : Fin C.K,
        (if ((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
          W (((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) =
        if γ = γ0 s then W I s else 0 := by
      intro γ
      have h0 : ((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ := by simp
      have ht : ((0 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ = I := by
        funext k; fin_cases k; simp
      rw [h0, ht]
    simp_rw [hrew]
    simp
  have h2 : (∑ γ : Fin C.K, if ((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
      W (((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) = 0 := by
    have hrew : ∀ γ : Fin C.K,
        (if ((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
          W (((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) =
        if I 0 = γ0 s then W (fun _ => γ) s else 0 := by
      intro γ
      have h0 : ((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) 0 = I 0 := by rfl
      have ht : ((1 : Fin 2).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ = fun _ => γ := by
        funext k; fin_cases k; rfl
      rw [h0, ht]
    simp_rw [hrew]
    split_ifs
    · have := congrArg (fun c : Chain q (ESpace r) => c s) hcyc
      simpa [cechAug, Finsupp.finsetSum_apply] using this
    · simp
  rw [h1, h2, neg_zero, add_zero]

private lemma cechBd_cechConeChain_succ {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 2) → Fin C.K) → Chain q (ESpace r))
    (hcyc : cechBd W = 0)
    (γ0 : Simplex q (ESpace r) → Fin C.K) :
    cechBd (cechConeChain C W γ0) = W := by
  funext I
  ext s
  change (cechBd (cechConeChain C W γ0) I) s = W I s
  unfold cechBd
  rw [Finsupp.finsetSum_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, cechConeChain_apply]
  have h1 : (∑ γ : Fin C.K, if ((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
      W (((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) = W I s := by
    have hrew : ∀ γ : Fin C.K,
        (if ((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
          W (((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) =
        if γ = γ0 s then W I s else 0 := by
      intro γ
      have h0 : ((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) 0 = γ := by simp
      have ht : ((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ = I := by
        funext k
        change ((0 : Fin (p + 3)).insertNth (α := fun _ => Fin C.K) γ I) ((0 : Fin (p + 3)).succAbove k) = I k
        simp
      rw [h0, ht]
    simp_rw [hrew]; simp
  have h2 : (∑ i : Fin (p + 2), (-1 : ℚ) ^ (i.val + 1) •
      ∑ γ : Fin C.K, if (i.succ.insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
        W ((i.succ.insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) = 0 := by
    have hrew : ∀ (i : Fin (p + 2)) (γ : Fin C.K),
        (if (i.succ.insertNth (α := fun _ => Fin C.K) γ I) 0 = γ0 s then
          W ((i.succ.insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ) s else 0) =
        if I 0 = γ0 s then W (i.insertNth (α := fun _ => Fin C.K) γ (I ∘ Fin.succ)) s else 0 := by
      intro i γ
      have h0 : (i.succ.insertNth (α := fun _ => Fin C.K) γ I) 0 = I 0 := by
        have hz : (0 : Fin (p + 3)) = i.succ.succAbove 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [hz, Fin.insertNth_apply_succAbove]
      have ht : (i.succ.insertNth (α := fun _ => Fin C.K) γ I) ∘ Fin.succ =
          i.insertNth (α := fun _ => Fin C.K) γ (I ∘ Fin.succ) := by
        funext k
        change (i.succ.insertNth (α := fun _ => Fin C.K) γ I) k.succ =
          i.insertNth (α := fun _ => Fin C.K) γ (I ∘ Fin.succ) k
        by_cases hk : k = i
        · subst hk; simp
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hk
          have hseq : (i.succAbove b).succ = i.succ.succAbove b.succ := by
            apply Fin.ext
            by_cases hlt : b.castSucc < i
            · simp [Fin.succAbove, hlt]
            · simp [Fin.succAbove, hlt]
          rw [hseq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          rfl
      rw [h0, ht]
    simp_rw [hrew]
    by_cases hI0 : I 0 = γ0 s
    · simp only [hI0, ↓reduceIte]
      have hneg : ∑ i : Fin (p + 2), (-1 : ℚ) ^ (i.val + 1) • ∑ γ : Fin C.K, W (i.insertNth γ (I ∘ Fin.succ)) s =
          -(∑ i : Fin (p + 2), (-1 : ℚ) ^ i.val • ∑ γ : Fin C.K, W (i.insertNth γ (I ∘ Fin.succ)) s) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ, mul_neg_one, neg_smul]
      rw [hneg]
      have hc0 := congrArg (fun f : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r) => f (I ∘ Fin.succ) s) hcyc
      have hc0' : ∑ i : Fin (p + 2), (-1 : ℚ) ^ i.val • ∑ γ : Fin C.K, W (i.insertNth γ (I ∘ Fin.succ)) s = 0 := by
        simpa [cechBd, Finsupp.finsetSum_apply, Finsupp.smul_apply] using hc0
      rw [hc0', neg_zero]
    · simp [hI0]
  rw [h1, h2, add_zero]

-- Telescoping comparison theorem: ∑_I (periodE η^{p, q}_I - h^{p, q}_I) (Z_I) = 0

private def diffFunc {r p q : ℕ} (C : CoverData r) (D : DownLevel C p q) (U : UpLevel C p q)
    (I : Fin (p + 1) → Fin C.K) : Chain q (ESpace r) →ₗ[ℚ] ℂ where
  toFun c := periodE (U.form I) c - D.hmap I c
  map_add' a b := by rw [periodE_add, map_add]; ring
  map_smul' s a := by
    rw [periodE_smul, map_smul, RingHom.id_apply, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul,
      ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    ring

private def errFunc {r p q : ℕ} (C : CoverData r) (D : DownLevel C p (q + 1)) (U : UpLevel C (p + 1) q)
    (I : Fin (p + 1) → Fin C.K) : Chain q (ESpace r) →ₗ[ℚ] ℂ where
  toFun c := periodE (thetaForm C U I) c - kMap C D I c
  map_add' a b := by rw [periodE_add, map_add]; ring
  map_smul' s a := by
    rw [periodE_smul, map_smul, RingHom.id_apply, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul,
      ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    ring

private lemma diffFunc_eq_errFunc_bd {r p q : ℕ} (C : CoverData r)
    (D : DownLevel C p (q + 1)) (U : UpLevel C (p + 1) q)
    (I : Fin (p + 1) → Fin C.K) {c : Chain (q + 1) (ESpace r)}
    (hcU : ChainIn (UInter C I ∩ W0Set C) c) (hcsm : IsSmoothChain c) :
    diffFunc C D (upStep C U) I c = errFunc C D U I (boundary q c) := by
  change periodE (extDeriv (thetaForm C U I)) c - D.hmap I c =
    periodE (thetaForm C U I) (boundary q c) - kMap C D I (boundary q c)
  have hstokes := periodE_extDeriv_on ((isOpen_UInter C I).inter (isOpen_W0Set C))
    (thetaForm C U I) ((contDiffOn_thetaForm C U I).of_le (WithTop.coe_le_coe.mpr le_top)) hcU hcsm
  have hcone := kMap_boundary C D I (fun s hs t => (hcU s hs t).1)
  rw [hstokes, hcone]

private lemma cechDiff_errFunc {r p q : ℕ} (C : CoverData r)
    (D : DownLevel C p (q + 1)) (U : UpLevel C (p + 1) q)
    (J : Fin (p + 2) → Fin C.K) {c : Chain q (ESpace r)}
    (hcU : ChainIn (UInter C J ∩ W0Set C) c) (hcsm : IsSmoothChain c) :
    ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * errFunc C D U (J ∘ i.succAbove) c =
      diffFunc C (downStep C D) U J c := by
  have hper : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * periodE (thetaForm C U (J ∘ i.succAbove)) c =
      periodE (U.form J) c := by
    have hsub : c ∈ Submodule.span ℚ
        {a : Chain q (ESpace r) | ∃ s : Simplex q (ESpace r),
          IsSmoothSimplex s ∧ Set.range s ⊆ UInter C J ∩ W0Set C ∧ a = Finsupp.single s 1} := by
      rw [← Finsupp.sum_single c, Finsupp.sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      rw [single_eq_smul_one s (c s)]
      have hne := Finsupp.mem_support_iff.mp hs
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨s, hcsm s hne, fun _ ⟨t, ht⟩ => ht ▸ hcU s hne t, rfl⟩)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
    · rintro _ ⟨s, hs, hsU, rfl⟩
      simp only [periodE_single, Rat.cast_one, one_mul]
      unfold simplexPeriodE
      have hint : ∀ i : Fin (p + 2),
          IntegrableOn (fun t : Param q => ((-1 : ℂ) ^ i.val) *
            thetaForm C U (J ∘ i.succAbove) (simplexExtension s t)
              (fun k => fderiv ℝ (simplexExtension s) t (Pi.single k (1 : ℝ))))
            (OMA.S_wp_hodge_conjecture.stdSimplex q) volume := by
        intro i
        obtain ⟨hg_cd, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
        have hg_mem : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex q,
            simplexExtension s t ∈ UInter C (J ∘ i.succAbove) ∩ W0Set C := fun t ht => by
          have h1 := hg_eq (paramToBary t ht)
          have harg : (fun k : Fin q => (paramToBary t ht).val k.succ) = t := by ext k; simp [paramToBary]
          rw [harg] at h1
          have hmemJ := hsU ⟨paramToBary t ht, h1.symm⟩
          exact ⟨Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hmemJ.1 (i.succAbove k), hmemJ.2⟩
        have hcd_th : ContDiffOn ℝ 2 (fun t => thetaForm C U (J ∘ i.succAbove) (simplexExtension s t))
            (OMA.S_wp_hodge_conjecture.stdSimplex q) :=
          ((contDiffOn_thetaForm C U (J ∘ i.succAbove)).of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (hg_cd 2).contDiffOn hg_mem
        have hcd_pb : ContDiffOn ℝ 2
            (fun t => (thetaForm C U (J ∘ i.succAbove) (simplexExtension s t)).compContinuousLinearMap
              (fderiv ℝ (simplexExtension s) t))
            (OMA.S_wp_hodge_conjecture.stdSimplex q) :=
          contDiffOn_compContinuousLinearMap_alt hcd_th
            ((hg_cd 3).fderiv_right (by norm_num)).contDiffOn
        have hcont_eval : ContinuousOn
            (fun t : Param q => ((-1 : ℂ) ^ i.val) *
              thetaForm C U (J ∘ i.succAbove) (simplexExtension s t)
                (fun k => fderiv ℝ (simplexExtension s) t (Pi.single k (1 : ℝ))))
            (OMA.S_wp_hodge_conjecture.stdSimplex q) :=
          continuousOn_const.mul
            ((ContinuousAlternatingMap.apply ℝ (Param q) ℂ (fun k => Pi.single k (1 : ℝ))).continuous.comp_continuousOn
              hcd_pb.continuousOn)
        exact hcont_eval.integrableOn_compact (isCompact_stdSimplex' q)
      have hpull : ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) *
            ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex q,
              thetaForm C U (J ∘ i.succAbove) (simplexExtension s t)
                (fun k => fderiv ℝ (simplexExtension s) t (Pi.single k (1 : ℝ))) =
          ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex q,
            ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) *
              thetaForm C U (J ∘ i.succAbove) (simplexExtension s t)
                (fun k => fderiv ℝ (simplexExtension s) t (Pi.single k (1 : ℝ))) := by
        rw [integral_finsetSum _ fun i _ => hint i]
        refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      rw [hpull]
      refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun t ht => ?_
      obtain ⟨_, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
      have h1 := hg_eq (paramToBary t ht)
      have harg : (fun k : Fin q => (paramToBary t ht).val k.succ) = t := by ext k; simp [paramToBary]
      rw [harg] at h1
      have hmemJ : simplexExtension s t ∈ UInter C J ∩ W0Set C := hsU ⟨paramToBary t ht, h1.symm⟩
      have hcech := cechDiff_thetaForm C U J hmemJ
      have heval := congrArg (fun α : ESpace r [⋀^Fin q]→L[ℝ] ℂ =>
        α (fun k => fderiv ℝ (simplexExtension s) t (Pi.single k (1 : ℝ)))) hcech
      simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] using heval
    · simp [periodE_zero]
    · intro x y _ _ hx hy
      simp only [periodE_add, mul_add, Finset.sum_add_distrib, hx, hy]
    · intro r_s x _ hx
      simp only [periodE_smul]
      calc ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * ((r_s : ℂ) * periodE (thetaForm C U (J ∘ i.succAbove)) x)
          = (r_s : ℂ) * ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) * periodE (thetaForm C U (J ∘ i.succAbove)) x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (r_s : ℂ) * periodE (U.form J) x := by rw [hx]
  simp only [errFunc, diffFunc, downStep, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
    Finset.sum_sub_distrib]
  rw [hper]

private lemma diffFunc_zero_eq_zero {r p : ℕ} (C : CoverData r) (D : DownLevel C p 0)
    (I : Fin (p + 1) → Fin C.K) {c : Chain 0 (ESpace r)}
    (hcU : ChainIn (UInter C I ∩ W0Set C) c) (hcsm : IsSmoothChain c) :
    diffFunc C D (upFromDown C D) I c = 0 := by
  change periodE ((upBase C D).form I) c - D.hmap I c = 0
  rw [downLevel_zero_eq_const C D I (fun s hs t => (hcU s hs t).1)]
  have hper : periodE ((upBase C D).form I) c = (augChain c : ℂ) * cechConst C D I := by
    have hsub : c ∈ Submodule.span ℚ
        {a : Chain 0 (ESpace r) | ∃ s : Simplex 0 (ESpace r), IsSmoothSimplex s ∧ a = Finsupp.single s 1} := by
      rw [← Finsupp.sum_single c, Finsupp.sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      rw [single_eq_smul_one s (c s)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hcsm s (Finsupp.mem_support_iff.mp hs), rfl⟩)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
    · rintro _ ⟨s, hs, rfl⟩
      rw [periodE_single, Rat.cast_one, one_mul, simplexPeriodE_zero _ s hs]
      simp [upBase, augChain]
    · simp [periodE_zero]
    · intro x y _ _ hx hy; rw [periodE_add, map_add, Rat.cast_add, add_mul, hx, hy]
    · intro q x _ hx
      rw [periodE_smul, map_smul, smul_eq_mul, Rat.cast_mul, mul_assoc, hx]
  rw [hper, sub_self]

private lemma chainIn_boundary {E : Type*} [TopologicalSpace E] {A : Set E} {q : ℕ}
    {c : Chain (q + 1) E} (hc : ChainIn A c) : ChainIn A (boundary q c) := by
  have hsum : boundary q c = ∑ s ∈ c.support, (c s) • boundary q (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul_one s (c s), map_smul]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => chainIn_smul (c s) ?_
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  refine chainIn_sum Finset.univ _ fun i _ => ?_
  intro σ hσ t
  have heq : σ = simplexFace s i := by by_contra h; exact hσ (Finsupp.single_eq_of_ne h)
  rw [heq]
  exact hc s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.map i.succAbove t)

private def isCechCycle {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r)) : Prop :=
  match p with
  | 0 => cechAug W = 0
  | _ + 1 => cechBd W = 0

private lemma cechBd_cechConeChain {r p q : ℕ} (C : CoverData r)
    (W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r))
    (hcyc : isCechCycle C W) (γ0 : Simplex q (ESpace r) → Fin C.K) :
    cechBd (cechConeChain C W γ0) = W := by
  cases p with
  | zero => exact cechBd_cechConeChain_zero C W hcyc γ0
  | succ p' => exact cechBd_cechConeChain_succ C W hcyc γ0

private lemma telescoping_zero {r : ℕ} (C : CoverData r) :
    ∀ (q p : ℕ) (D : DownLevel C p q)
      (Z : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r)),
      (∀ I, ChainIn (UInter C I ∩ W0Set C) (Z I)) →
      (∀ I, IsSmoothChain (Z I)) →
      (∀ q' (hqq : q = q' + 1), isCechCycle C (fun I => boundary q' (hqq ▸ Z I))) →
      ∑ I : Fin (p + 1) → Fin C.K, diffFunc C D (upFromDown C D) I (Z I) = 0
  | 0, p, D, Z, hZU, hZsm, _ =>
    Finset.sum_eq_zero fun I _ => diffFunc_zero_eq_zero C D I (hZU I) (hZsm I)
  | q + 1, p, D, Z, hZU, hZsm, hcyc => by
    let W : (Fin (p + 1) → Fin C.K) → Chain q (ESpace r) := fun I => boundary q (Z I)
    have hWU : ∀ I, ChainIn (UInter C I ∩ W0Set C) (W I) := fun I => chainIn_boundary (hZU I)
    have hWsm : ∀ I, IsSmoothChain (W I) := fun I => isSmoothChain_boundary (hZsm I)
    have hWcyc : isCechCycle C W := hcyc q rfl
    let γ0 : Simplex q (ESpace r) → Fin C.K := fun s =>
      if h : ∃ I : Fin (p + 1) → Fin C.K, W I s ≠ 0 then (Classical.choose h) 0 else ⟨0, C.hK⟩
    have hγ0 : ∀ I s, W I s ≠ 0 → Set.range s ⊆ UBall C (γ0 s) := by
      intro I s hs
      have hex : ∃ I' : Fin (p + 1) → Fin C.K, W I' s ≠ 0 := ⟨I, hs⟩
      simp only [γ0, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      rintro _ ⟨t, rfl⟩
      exact Set.mem_iInter.mp (hWU (Classical.choose hex) s hspec t).1 0
    let Z' : (Fin (p + 2) → Fin C.K) → Chain q (ESpace r) := cechConeChain C W γ0
    have hZ'U : ∀ J, ChainIn (UInter C J ∩ W0Set C) (Z' J) :=
      cechConeChain_chainIn C W hWU γ0 hγ0
    have hZ'sm : ∀ J, IsSmoothChain (Z' J) := cechConeChain_isSmooth C W hWsm γ0
    have hbd_Z' : cechBd Z' = W := cechBd_cechConeChain C W hWcyc γ0
    have hstep1 : ∑ I : Fin (p + 1) → Fin C.K, diffFunc C D (upFromDown C D) I (Z I) =
        ∑ I : Fin (p + 1) → Fin C.K, errFunc C D (upFromDown C (downStep C D)) I (W I) :=
      Finset.sum_congr rfl fun I _ => diffFunc_eq_errFunc_bd C D (upFromDown C (downStep C D)) I (hZU I) (hZsm I)
    have hstep2 : ∑ I : Fin (p + 1) → Fin C.K, errFunc C D (upFromDown C (downStep C D)) I (W I) =
        ∑ J : Fin (p + 2) → Fin C.K,
          ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) *
            errFunc C D (upFromDown C (downStep C D)) (J ∘ i.succAbove) (Z' J) := by
      rw [← hbd_Z']
      exact (cech_adjoint (errFunc C D (upFromDown C (downStep C D))) Z').symm
    have hstep3 : ∑ J : Fin (p + 2) → Fin C.K,
          ∑ i : Fin (p + 2), ((-1 : ℂ) ^ i.val) *
            errFunc C D (upFromDown C (downStep C D)) (J ∘ i.succAbove) (Z' J) =
        ∑ J : Fin (p + 2) → Fin C.K,
          diffFunc C (downStep C D) (upFromDown C (downStep C D)) J (Z' J) :=
      Finset.sum_congr rfl fun J _ =>
        cechDiff_errFunc C D (upFromDown C (downStep C D)) J (hZ'U J) (hZ'sm J)
    rw [hstep1, hstep2, hstep3]
    refine telescoping_zero C q (p + 1) (downStep C D) Z' hZ'U hZ'sm ?_
    intro q' hqq
    subst hqq
    change cechBd (fun J => boundary q' (Z' J)) = 0
    funext I
    rw [cechBd_boundary_comm, hbd_Z']
    exact boundary_boundary (Z I)

-- Section 8: Main theorem of Part 3 (Weil Čech–de Rham–Singular representation on O_2 ⊇ Gr r)

private lemma periodE_eq_of_eqOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {U : Set E} {η1 η2 : AmbientForm E m} (heq : EqOn η1 η2 U)
    {c : Chain m E} (hcU : ChainIn U c) (hcsm : IsSmoothChain c) :
    periodE η1 c = periodE η2 c := by
  have hsub : c ∈ Submodule.span ℚ
      {a : Chain m E | ∃ s : Simplex m E, IsSmoothSimplex s ∧ Set.range s ⊆ U ∧ a = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one s (c s)]
    have hne := Finsupp.mem_support_iff.mp hs
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨s, hcsm s hne, fun _ ⟨t, ht⟩ => ht ▸ hcU s hne t, rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, hsU, rfl⟩
    simp only [periodE_single, Rat.cast_one, one_mul]
    unfold simplexPeriodE
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun t ht => ?_
    obtain ⟨_, hg_eq⟩ := simplexExtension_eq_of_isSmooth hs
    have h1 := hg_eq (paramToBary t ht)
    have harg : (fun k : Fin m => (paramToBary t ht).val k.succ) = t := by ext k; simp [paramToBary]
    rw [harg] at h1
    have hmem : simplexExtension s t ∈ U := hsU ⟨paramToBary t ht, h1.symm⟩
    rw [heq hmem]
  · simp [periodE_zero]
  · intro x y _ _ hx hy; rw [periodE_add, periodE_add, hx, hy]
  · intro q x _ hx; rw [periodE_smul, periodE_smul, hx]

theorem exists_closed_form_representing_cocycle (r m : ℕ)
    (h : Chain m (ESpace r) →ₗ[ℚ] ℚ)
    (hbd : ∀ z : Chain (m + 1) (ESpace r), ChainIn (Idem r) z → h (boundary m z) = 0) :
    ∃ (O_2 : Set (ESpace r)) (η_0 : AmbientForm (ESpace r) m),
      IsOpen O_2 ∧ Gr r ⊆ O_2 ∧
      (∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2) ∧
      ContDiffOn ℝ ∞ η_0 O_2 ∧
      (∀ a ∈ O_2, extDeriv η_0 a = 0) ∧
      (∀ y : Chain m (ESpace r), ChainIn (Gr r) y → IsSmoothChain y → IsCycle y →
        periodE η_0 y = (h y : ℂ)) := by
  obtain ⟨C⟩ := exists_coverData r
  let D0 : DownLevel C 0 m := downBase C h hbd
  let U0 : UpLevel C 0 m := upFromDown C D0
  let η_0 : AmbientForm (ESpace r) m := gluedForm C U0
  refine ⟨O2Set C, η_0, isOpen_O2Set C, gr_subset_O2Set C, conjE_mapsTo_O2Set C,
    (contDiffOn_gluedForm C U0).mono (O2Set_subset_W0Set C),
    fun a ha => extDeriv_gluedForm C U0 (O2Set_subset_W0Set C ha), ?_⟩
  intro y hy_gr hy_sm hy_cyc
  have hε_pos : 0 < C.δ / (4 * (r + 1 : ℝ)) := div_pos C.hδ (by positivity)
  obtain ⟨y', hy'_gr, hy'_sm, hy'_cyc, hy'_small, b, hb_gr, hb_sm, hb_eq⟩ :=
    exists_small_homologous_smooth_cycle hε_pos y hy_gr hy_sm hy_cyc
  have hy_W0 : ∀ c : Chain (m + 1) (ESpace r), ChainIn (Gr r) c → ChainIn (W0Set C) c :=
    fun c hc s hs t => O2Set_subset_W0Set C (gr_subset_O2Set C (hc s hs t))
  have hper_eq : periodE η_0 y' = periodE η_0 y := by
    have hdiff : periodE η_0 (y' - y) = 0 := by
      rw [← hb_eq, ← periodE_extDeriv_on (isOpen_W0Set C) η_0
        ((contDiffOn_gluedForm C U0).of_le (WithTop.coe_le_coe.mpr le_top)) (hy_W0 b hb_gr) hb_sm]
      have hzero : periodE (extDeriv η_0) b = periodE (fun _ => 0) b :=
        periodE_eq_of_eqOn (fun a ha => extDeriv_gluedForm C U0 ha)
          (hy_W0 b hb_gr) hb_sm
      rw [hzero]
      have h0 : ∀ c : Chain (m + 1) (ESpace r),
          periodE (fun _ : ESpace r => (0 : ESpace r [⋀^Fin (m + 1)]→L[ℝ] ℂ)) c = 0 := by
        intro c
        unfold periodE simplexPeriodE
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        simp
      exact h0 b
    rw [periodE_sub] at hdiff
    linear_combination hdiff
  have hh_eq : h y' = h y := by
    have hdiff : h (y' - y) = 0 := by
      rw [← hb_eq]
      exact hbd b (fun s hs t => (hb_gr s hs t).1)
    rw [map_sub] at hdiff
    linarith
  rw [← hper_eq, ← hh_eq]
  -- Assign each simplex s of y' to a ball UBall C (α s) containing its entire range
  have hball_ex : ∀ s : Simplex m (ESpace r), s ∈ y'.support → ∃ α : Fin C.K, Set.range s ⊆ UBall C α := by
    intro s hs
    have hv0 : s (_root_.stdSimplex.vertex 0) ∈ Gr r := hy'_gr s (Finsupp.mem_support_iff.mp hs) _
    have hcov := C.hcover hv0
    simp only [Set.mem_iUnion] at hcov
    rcases hcov with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    rintro _ ⟨t, rfl⟩
    change frobNormE (s t - C.ctr α) < C.δ
    have hsplit : s t - C.ctr α = (s t - s (_root_.stdSimplex.vertex 0)) + (s (_root_.stdSimplex.vertex 0) - C.ctr α) := by abel
    rw [hsplit]
    have htri := frobNormE_add_le (s t - s (_root_.stdSimplex.vertex 0)) (s (_root_.stdSimplex.vertex 0) - C.ctr α)
    have hsm1 : dist (s t) (s (_root_.stdSimplex.vertex 0)) < C.δ / (4 * (r + 1 : ℝ)) :=
      hy'_small s hs t (_root_.stdSimplex.vertex 0)
    rw [dist_eq_norm] at hsm1
    have hfrob_le : frobNormE (s t - s (_root_.stdSimplex.vertex 0)) ≤
        (r + 1 : ℝ) * ‖s t - s (_root_.stdSimplex.vertex 0)‖ := by
      simpa [Nat.cast_add, Nat.cast_one] using frobNormE_le_norm (s t - s (_root_.stdSimplex.vertex 0))
    have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    have hfrob_lt : frobNormE (s t - s (_root_.stdSimplex.vertex 0)) < C.δ / 4 := by
      calc frobNormE (s t - s (_root_.stdSimplex.vertex 0))
          ≤ (r + 1 : ℝ) * ‖s t - s (_root_.stdSimplex.vertex 0)‖ := hfrob_le
        _ < (r + 1 : ℝ) * (C.δ / (4 * (r + 1 : ℝ))) := mul_lt_mul_of_pos_left hsm1 hrpos
        _ = C.δ / 4 := by field_simp [hrpos.ne']
    have hα' : frobNormE (s (_root_.stdSimplex.vertex 0) - C.ctr α) < C.δ / 2 := hα
    linarith [C.hδ]
  let αOf : Simplex m (ESpace r) → Fin C.K := fun s =>
    if hs : s ∈ y'.support then Classical.choose (hball_ex s hs) else ⟨0, C.hK⟩
  let Z : (Fin 1 → Fin C.K) → Chain m (ESpace r) := fun I =>
    y'.filter fun s => αOf s = I 0
  have hZ_aug : cechAug Z = y' := by
    ext s
    simp only [cechAug, Z, Finsupp.finsetSum_apply, Finsupp.filter_apply]
    simp
  have hZ_U : ∀ I : Fin 1 → Fin C.K, ChainIn (UInter C I ∩ W0Set C) (Z I) := by
    intro I s hs t
    simp only [Z, Finsupp.filter_apply] at hs
    split_ifs at hs with hαs
    · have hsupp : s ∈ y'.support := Finsupp.mem_support_iff.mpr hs
      have hspec := Classical.choose_spec (hball_ex s hsupp)
      have hα_eq : αOf s = Classical.choose (hball_ex s hsupp) := dif_pos hsupp
      refine ⟨Set.mem_iInter.mpr fun k => ?_, O2Set_subset_W0Set C (gr_subset_O2Set C (hy'_gr s hs t))⟩
      have hk0 : k = 0 := Fin.eq_zero k
      rw [hk0, ← hαs, hα_eq]
      exact hspec ⟨t, rfl⟩
    · exact absurd rfl hs
  have hZ_sm : ∀ I : Fin 1 → Fin C.K, IsSmoothChain (Z I) := by
    intro I s hs
    simp only [Z, Finsupp.filter_apply] at hs
    split_ifs at hs with hαs
    · exact hy'_sm s hs
    · exact absurd rfl hs
  have htel : ∑ I : Fin 1 → Fin C.K, diffFunc C D0 U0 I (Z I) = 0 := by
    refine telescoping_zero C m 0 D0 Z hZ_U hZ_sm ?_
    intro q' hqq
    subst hqq
    change cechAug (fun I => boundary q' (Z I)) = 0
    rw [cechAug_boundary_comm, hZ_aug]
    exact hy'_cyc
  have hsum_eq : ∑ I : Fin 1 → Fin C.K, diffFunc C D0 U0 I (Z I) = periodE η_0 y' - (h y' : ℂ) := by
    have hterm : ∀ I : Fin 1 → Fin C.K,
        diffFunc C D0 U0 I (Z I) = periodE η_0 (Z I) - (h (retChain r m (Z I)) : ℂ) := by
      intro I
      change periodE (U0.form I) (Z I) - (h (retChain r m (Z I)) : ℂ) = _
      congr 1
      have hI : I = fun _ => I 0 := by ext k; rw [Subsingleton.elim k 0]
      have hZ_ball : ChainIn (UBall C (I 0) ∩ W0Set C) (Z I) := fun s hs t =>
        ⟨Set.mem_iInter.mp (hZ_U I s hs t).1 0, (hZ_U I s hs t).2⟩
      refine (periodE_eq_of_eqOn (U := UBall C (I 0) ∩ W0Set C)
        (fun a ha => by
          have h1 := gluedForm_eq_on_UBall C U0 (I 0) ha
          rw [← hI] at h1
          exact h1)
        hZ_ball (hZ_sm I)).symm
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hbi : ∑ I : Fin 1 → Fin C.K, periodE η_0 (Z I) = periodE η_0 (cechAug Z) := by
      let e1 : Fin C.K ≃ (Fin 1 → Fin C.K) :=
        { toFun := fun α _ => α
          invFun := fun I => I 0
          left_inv := fun _ => rfl
          right_inv := fun I => by ext k; rw [Subsingleton.elim k 0] }
      rw [← Equiv.sum_comp e1, ← periodE_sum]
      rfl
    have hbi2 : ∑ I : Fin 1 → Fin C.K, (h (retChain r m (Z I)) : ℂ) = (h (retChain r m (cechAug Z)) : ℂ) := by
      let e1 : Fin C.K ≃ (Fin 1 → Fin C.K) :=
        { toFun := fun α _ => α
          invFun := fun I => I 0
          left_inv := fun _ => rfl
          right_inv := fun I => by ext k; rw [Subsingleton.elim k 0] }
      rw [← Equiv.sum_comp e1]
      simp only [cechAug, map_sum, Rat.cast_sum]
      rfl
    rw [hbi, hbi2, hZ_aug, retChain_eq_self_of_gr hy'_gr]
  rw [hsum_eq] at htel
  linear_combination htel

end CWPart3B


-- ==================== CW_Part4_HaarAvg ====================

namespace CWPart4

open OMA.S_wp_hodge_conjecture CWPart1 CWPart2 CWPart3A CWPart3B Set Metric Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

-- Section 1: Normalized Haar probability measure on compact path-connected UGroup r

instance instMeasurableSpaceUGroup (r : ℕ) : MeasurableSpace (UGroup r) := borel (UGroup r)

instance instBorelSpaceUGroup (r : ℕ) : BorelSpace (UGroup r) := ⟨rfl⟩

def ugroupPositiveCompacts (r : ℕ) : TopologicalSpace.PositiveCompacts (UGroup r) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

def haarProb (r : ℕ) : Measure (UGroup r) :=
  Measure.haarMeasure (ugroupPositiveCompacts r)

instance instIsMulLeftInvariantHaarProb (r : ℕ) : (haarProb r).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure (ugroupPositiveCompacts r)

instance instIsProbabilityMeasureHaarProb (r : ℕ) : IsProbabilityMeasure (haarProb r) :=
  ⟨Measure.haarMeasure_self (K₀ := ugroupPositiveCompacts r)⟩

instance instIsFiniteMeasureHaarProb (r : ℕ) : IsFiniteMeasure (haarProb r) :=
  inferInstance

lemma continuous_integrable_haar {r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : UGroup r → W} (hf : Continuous f) : Integrable f (haarProb r) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.subset_closedBall 0
  refine Integrable.of_bound hf.aestronglyMeasurable (max C 0) (ae_of_all _ fun g => ?_)
  have hm : f g ∈ closedBall (0 : W) C := hC ⟨g, Set.mem_univ g, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  exact hm.trans (le_max_left C 0)

private def evalAltCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : Fin m → E) : (E [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun η => η v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i : Fin m, ‖v i‖)
    (fun η => by
      change ‖η v‖ ≤ (∏ i : Fin m, ‖v i‖) * ‖η‖
      have h1 := η.le_opNorm v
      linarith [mul_comm ‖η‖ (∏ i : Fin m, ‖v i‖)])

-- Section 2: Parametric differentiation under the integral (abstract normed E, W — zero topology diamonds)

private lemma integrable_slice_of_contDiffOn {r : ℕ} {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set (E × E)} {Φ : E × E → W} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {ι : UGroup r → E} (hι : Continuous ι)
    {a : E} (hmap : ∀ g : UGroup r, (a, ι g) ∈ Ω) :
    Integrable (fun g : UGroup r => Φ (a, ι g)) (haarProb r) :=
  continuous_integrable_haar (hΦ.continuousOn.comp_continuous (continuous_const.prodMk hι) hmap)

private lemma contDiffOn_integral_hasFDerivAt {r : ℕ} {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : UGroup r → E} (hι : Continuous ι)
    {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    {O : Set E} (hO : IsOpen O)
    (hmap : ∀ a ∈ O, ∀ g : UGroup r, (a, ι g) ∈ Ω)
    {Φ : E × E → W} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {a₀ : E} (ha₀ : a₀ ∈ O) :
    HasFDerivAt (fun x => ∫ g : UGroup r, Φ (x, ι g) ∂(haarProb r))
      (∫ g : UGroup r, (fderiv ℝ Φ (a₀, ι g)).comp (ContinuousLinearMap.inl ℝ E E) ∂(haarProb r))
      a₀ := by
  let Φ' : E × E → (E →L[ℝ] W) :=
    fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E E)
  have hΦ'_cd : ContDiffOn ℝ ∞ Φ' Ω :=
    (hΦ.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
  rcases Metric.isOpen_iff.mp hO a₀ ha₀ with ⟨ε, hε, hball⟩
  let r0 : ℝ := ε / 2
  have hr0 : 0 < r0 := half_pos hε
  have hcb_sub : closedBall a₀ r0 ⊆ O := fun x hx => hball (by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hx
    dsimp only [r0] at hx
    linarith)
  have hK_comp : IsCompact (closedBall a₀ r0 ×ˢ (Set.univ : Set (UGroup r))) :=
    (isCompact_closedBall a₀ r0).prod isCompact_univ
  have hΦ'_cont : ContinuousOn (fun p : E × UGroup r => Φ' (p.1, ι p.2))
      (closedBall a₀ r0 ×ˢ Set.univ) :=
    hΦ'_cd.continuousOn.comp (continuous_fst.prodMk (hι.comp continuous_snd)).continuousOn
      fun p hp => hmap p.1 (hcb_sub hp.1) p.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ closedBall a₀ r0, ∀ g : UGroup r, ‖Φ' (x, ι g)‖ ≤ M := by
    obtain ⟨C, hC⟩ := (hK_comp.image_of_continuousOn hΦ'_cont).isBounded.subset_closedBall 0
    refine ⟨max C 0, fun x hx g => ?_⟩
    have hm : Φ' (x, ι g) ∈ closedBall (0 : E →L[ℝ] W) C :=
      hC ⟨(x, g), ⟨hx, Set.mem_univ g⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans (le_max_left C 0)
  have hΦ_cont_g : ∀ x ∈ O, Continuous (fun g : UGroup r => Φ (x, ι g)) := fun x hx =>
    hΦ.continuousOn.comp_continuous (continuous_const.prodMk hι) (fun g => hmap x hx g)
  have hΦ'_cont_g : Continuous (fun g : UGroup r => Φ' (a₀, ι g)) :=
    hΦ'_cd.continuousOn.comp_continuous (continuous_const.prodMk hι) (fun g => hmap a₀ ha₀ g)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball a₀ r0) (bound := fun _ => M)
    (F := fun x (g : UGroup r) => Φ (x, ι g)) (F' := fun x (g : UGroup r) => Φ' (x, ι g))
    (Metric.ball_mem_nhds a₀ hr0) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hO.mem_nhds ha₀] with x hx
    exact (hΦ_cont_g x hx).aestronglyMeasurable
  · exact continuous_integrable_haar (hΦ_cont_g a₀ ha₀)
  · exact hΦ'_cont_g.aestronglyMeasurable
  · exact ae_of_all _ fun g x hx => hM x (Metric.ball_subset_closedBall hx) g
  · exact integrable_const M
  · refine ae_of_all _ fun g x hx => ?_
    have hxO : x ∈ O := hcb_sub (Metric.ball_subset_closedBall hx)
    have hdiff : HasFDerivAt Φ (fderiv ℝ Φ (x, ι g)) (x, ι g) :=
      ((hΦ.contDiffAt (hΩ.mem_nhds (hmap x hxO g))).differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun y : E => (y, ι g))
        (ContinuousLinearMap.inl ℝ E E) x := by
      change HasFDerivAt (fun y : E => (y, ι g)) ((ContinuousLinearMap.id ℝ E).prod 0) x
      exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (ι g) x)
    exact hdiff.comp x hin

private lemma contDiffOn_integral_nat {r : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {ι : UGroup r → E} (hι : Continuous ι)
    {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    {O : Set E} (hO : IsOpen O)
    (hmap : ∀ a ∈ O, ∀ g : UGroup r, (a, ι g) ∈ Ω) :
    ∀ (n : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {Φ : E × E → W},
      ContDiffOn ℝ ∞ Φ Ω →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun a => ∫ g : UGroup r, Φ (a, ι g) ∂(haarProb r)) O
  | 0, W, _, _, _, Φ, hΦ => by
    rw [Nat.cast_zero, contDiffOn_zero]
    intro a₀ ha₀
    refine ContinuousAt.continuousWithinAt ?_
    rcases Metric.isOpen_iff.mp hO a₀ ha₀ with ⟨ε, hε, hball⟩
    let r0 : ℝ := ε / 2
    have hr0 : 0 < r0 := half_pos hε
    have hcb_sub : closedBall a₀ r0 ⊆ O := fun x hx => hball (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; dsimp only [r0] at hx; linarith)
    have hK_comp : IsCompact (closedBall a₀ r0 ×ˢ (Set.univ : Set (UGroup r))) :=
      (isCompact_closedBall a₀ r0).prod isCompact_univ
    have hΦ_cont : ContinuousOn (fun p : E × UGroup r => Φ (p.1, ι p.2))
        (closedBall a₀ r0 ×ˢ Set.univ) :=
      hΦ.continuousOn.comp (continuous_fst.prodMk (hι.comp continuous_snd)).continuousOn
        fun p hp => hmap p.1 (hcb_sub hp.1) p.2
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ closedBall a₀ r0, ∀ g : UGroup r, ‖Φ (x, ι g)‖ ≤ M := by
      obtain ⟨C, hC⟩ := (hK_comp.image_of_continuousOn hΦ_cont).isBounded.subset_closedBall 0
      refine ⟨max C 0, fun x hx g => ?_⟩
      have hm : Φ (x, ι g) ∈ closedBall (0 : W) C := hC ⟨(x, g), ⟨hx, Set.mem_univ g⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left C 0)
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [hO.mem_nhds ha₀] with x hx
      exact (hΦ.continuousOn.comp_continuous (continuous_const.prodMk hι)
        (fun g => hmap x hx g)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a₀ hr0] with x hx
      exact ae_of_all _ fun g => hM x (Metric.ball_subset_closedBall hx) g
    · refine ae_of_all _ fun g => ?_
      have hct : ContinuousAt Φ (a₀, ι g) := hΦ.continuousOn.continuousAt (hΩ.mem_nhds (hmap a₀ ha₀ g))
      have hpair : ContinuousAt (fun x : E => (x, ι g)) a₀ :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (f := fun x : E => (x, ι g)) hct hpair
  | n + 1, W, _, _, _, Φ, hΦ => by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact (contDiffOn_integral_hasFDerivAt hι hΩ hO hmap hΦ ha).differentiableAt.differentiableWithinAt
    · intro htop
      exact absurd htop (by simp)
    · let Φ' : E × E → (E →L[ℝ] W) :=
        fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E E)
      have hΦ'_cd : ContDiffOn ℝ ∞ Φ' Ω :=
        (hΦ.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
      have ih := contDiffOn_integral_nat hι hΩ hO hmap n hΦ'_cd
      refine ih.congr fun a ha => ?_
      exact (contDiffOn_integral_hasFDerivAt hι hΩ hO hmap hΦ ha).fderiv

private lemma contDiffOn_integral_infty {r : ℕ} {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : UGroup r → E} (hι : Continuous ι)
    {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    {O : Set E} (hO : IsOpen O)
    (hmap : ∀ a ∈ O, ∀ g : UGroup r, (a, ι g) ∈ Ω)
    {Φ : E × E → W} (hΦ : ContDiffOn ℝ ∞ Φ Ω) :
    ContDiffOn ℝ ∞ (fun a => ∫ g : UGroup r, Φ (a, ι g) ∂(haarProb r)) O := by
  rw [show (∞ : WithTop ℕ∞) = (⊤ : ℕ∞) from rfl, contDiffOn_infty]
  intro n
  exact contDiffOn_integral_nat hι hΩ hO hmap n hΦ

private lemma integral_fderiv_comp_clm_eq_zero {r : ℕ} {E W W' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    {ι : UGroup r → E} (hι : Continuous ι)
    {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    {O : Set E} (hO : IsOpen O)
    (hmap : ∀ a ∈ O, ∀ g : UGroup r, (a, ι g) ∈ Ω)
    {Φ : E × E → W} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (L : (E →L[ℝ] W) →L[ℝ] W') {a : E} (ha : a ∈ O)
    (hzero : ∀ g : UGroup r, L (fderiv ℝ (fun x => Φ (x, ι g)) a) = 0) :
    L (fderiv ℝ (fun x => ∫ g : UGroup r, Φ (x, ι g) ∂(haarProb r)) a) = 0 := by
  have hfd := (contDiffOn_integral_hasFDerivAt hι hΩ hO hmap hΦ ha).fderiv
  rw [hfd]
  have hΦ'_cd : ContDiffOn ℝ ∞
      (fun p : E × E => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E E)) Ω :=
    (hΦ.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
  have hint_fd : Integrable
      (fun g : UGroup r => (fderiv ℝ Φ (a, ι g)).comp (ContinuousLinearMap.inl ℝ E E))
      (haarProb r) :=
    integrable_slice_of_contDiffOn hΦ'_cd hι (hmap a ha)
  rw [← L.integral_comp_comm hint_fd]
  have hzero' : ∀ g : UGroup r,
      L ((fderiv ℝ Φ (a, ι g)).comp (ContinuousLinearMap.inl ℝ E E)) = 0 := by
    intro g
    have hdiff_big : HasFDerivAt Φ (fderiv ℝ Φ (a, ι g)) (a, ι g) :=
      ((hΦ.contDiffAt (hΩ.mem_nhds (hmap a ha g))).differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun x : E => (x, ι g)) (ContinuousLinearMap.inl ℝ E E) a := by
      change HasFDerivAt (fun x : E => (x, ι g)) ((ContinuousLinearMap.id ℝ E).prod 0) a
      exact (hasFDerivAt_id a).prodMk (hasFDerivAt_const (ι g) a)
    have hfd_slice : fderiv ℝ (fun x => Φ (x, ι g)) a =
        (fderiv ℝ Φ (a, ι g)).comp (ContinuousLinearMap.inl ℝ E E) :=
      (hdiff_big.comp a hin).fderiv
    rw [← hfd_slice]
    exact hzero g
  simp_rw [hzero', integral_zero]

private lemma clm_comp_integral_slice {r : ℕ} {E W W' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    {Ω : Set (E × E)} {Φ : E × E → W} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {ι : UGroup r → E} (hι : Continuous ι)
    {a : E} (hmap : ∀ g : UGroup r, (a, ι g) ∈ Ω)
    (L : W →L[ℝ] W') :
    L (∫ g : UGroup r, Φ (a, ι g) ∂(haarProb r)) =
      ∫ g : UGroup r, L (Φ (a, ι g)) ∂(haarProb r) :=
  (L.integral_comp_comm (integrable_slice_of_contDiffOn hΦ hι hmap)).symm

private lemma continuousOn_alt_eval {X E : Type} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {s : Set X}
    {α : X → E [⋀^Fin m]→L[ℝ] ℂ} {v : X → Fin m → E}
    (hα : ContinuousOn α s) (hv : ∀ i : Fin m, ContinuousOn (fun x => v x i) s) :
    ContinuousOn (fun x => α x (v x)) s := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hv_cont : ContinuousWithinAt v s x₀ := continuousWithinAt_pi.mpr (fun i => hv i x₀ hx₀)
  have hα₀_cont : ContinuousWithinAt (fun x => α x₀ (v x)) s x₀ :=
    (α x₀).cont.continuousAt.comp_continuousWithinAt hv_cont
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp hα₀_cont (ε / 2) (half_pos hε)
  have hprod_cont : ContinuousWithinAt (fun x => ∏ i : Fin m, ‖v x i‖) s x₀ :=
    (continuousOn_finsetProd Finset.univ fun i _ => (hv i).norm) x₀ hx₀
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp hprod_cont 1 zero_lt_one
  let B : ℝ := (∏ i : Fin m, ‖v x₀ i‖) + 1
  have hB : 0 < B := by positivity
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.mp (hα x₀ hx₀) (ε / (2 * B)) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hxs hx => ?_⟩
  have hx1 : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x x₀ < δ₂ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : dist x x₀ < δ₃ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hd1 : ‖α x₀ (v x) - α x₀ (v x₀)‖ < ε / 2 := by
    simpa [dist_eq_norm] using h1 hxs hx1
  have hd2 : ∏ i : Fin m, ‖v x i‖ ≤ B := by
    have h2' := h2 hxs hx2
    rw [Real.dist_eq, abs_lt] at h2'
    linarith
  have hd3 : ‖α x - α x₀‖ < ε / (2 * B) := by
    simpa [dist_eq_norm] using h3 hxs hx3
  have hdiff : α x (v x) - α x₀ (v x₀) = (α x - α x₀) (v x) + (α x₀ (v x) - α x₀ (v x₀)) := by
    change α x (v x) - α x₀ (v x₀) = (α x (v x) - α x₀ (v x)) + (α x₀ (v x) - α x₀ (v x₀))
    ring
  rw [dist_eq_norm, hdiff]
  have hterm1 : ‖(α x - α x₀) (v x)‖ ≤ ‖α x - α x₀‖ * (∏ i : Fin m, ‖v x i‖) :=
    (α x - α x₀).le_opNorm (v x)
  have hterm1' : ‖(α x - α x₀) (v x)‖ < ε / 2 := by
    have hm1 : ‖α x - α x₀‖ * (∏ i : Fin m, ‖v x i‖) ≤ ‖α x - α x₀‖ * B :=
      mul_le_mul_of_nonneg_left hd2 (norm_nonneg _)
    have hm2 : ‖α x - α x₀‖ * B < (ε / (2 * B)) * B :=
      mul_lt_mul_of_pos_right hd3 hB
    have hm3 : (ε / (2 * B)) * B = ε / 2 := by field_simp [ne_of_gt hB]
    linarith
  calc ‖(α x - α x₀) (v x) + (α x₀ (v x) - α x₀ (v x₀))‖
      ≤ ‖(α x - α x₀) (v x)‖ + ‖α x₀ (v x) - α x₀ (v x₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1' hd1
    _ = ε := add_halves ε

-- Section 3: Haar-averaged U(r+1)-invariant closed m-form on O_2

def haarAvgForm {r m : ℕ} (η_0 : AmbientForm (ESpace r) m) : AmbientForm (ESpace r) m :=
  fun a => ∫ g : UGroup r, (η_0 (conjE g⁻¹ a)).compContinuousLinearMap (conjCLM g⁻¹) ∂(haarProb r)

private def conjActionBig {r : ℕ} (u : ESpace r) : ESpace r →L[ℝ] ESpace r :=
  LinearMap.mkContinuous
    { toFun := fun v => u * v * adj u
      map_add' := fun v1 v2 => by ext x i; simp [ContinuousLinearMap.mul_def]
      map_smul' := fun c v => by ext x i; simp [ContinuousLinearMap.mul_def, Complex.real_smul] }
    (‖u‖ * ‖adj u‖)
    (fun v => by
      change ‖u * v * adj u‖ ≤ ‖u‖ * ‖adj u‖ * ‖v‖
      have h1 : ‖u * v * adj u‖ ≤ ‖u * v‖ * ‖adj u‖ := ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := ContinuousLinearMap.opNorm_comp_le _ _
      have h3 : ‖u * v‖ * ‖adj u‖ ≤ (‖u‖ * ‖v‖) * ‖adj u‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      linarith [h1.trans h3])

private def leftMulCLM {r : ℕ} (u : ESpace r) : ESpace r →L[ℝ] ESpace r :=
  LinearMap.mkContinuous
    { toFun := fun v => u * v
      map_add' := fun v1 v2 => by ext x i; simp [ContinuousLinearMap.mul_def]
      map_smul' := fun c v => by ext x i; simp [ContinuousLinearMap.mul_def] }
    ‖u‖
    (fun v => ContinuousLinearMap.opNorm_comp_le u v)

private def rightMulCLM {r : ℕ} (w : ESpace r) : ESpace r →L[ℝ] ESpace r :=
  LinearMap.mkContinuous
    { toFun := fun v => v * w
      map_add' := fun v1 v2 => by ext x i; simp [ContinuousLinearMap.mul_def]
      map_smul' := fun c v => by ext x i; simp [ContinuousLinearMap.mul_def] }
    ‖w‖
    (fun v => (ContinuousLinearMap.opNorm_comp_le v w).trans_eq (mul_comm _ _))

private def leftMulBig (r : ℕ) : ESpace r →L[ℝ] (ESpace r →L[ℝ] ESpace r) :=
  LinearMap.mkContinuous
    { toFun := leftMulCLM
      map_add' := fun u1 u2 => ContinuousLinearMap.ext fun v => by
        ext x i; simp [leftMulCLM, ContinuousLinearMap.mul_def]
      map_smul' := fun c u => ContinuousLinearMap.ext fun v => by
        ext x i; simp [leftMulCLM, ContinuousLinearMap.mul_def] }
    1
    (fun u => by
      rw [one_mul]
      change ‖leftMulCLM u‖ ≤ ‖u‖
      unfold leftMulCLM
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u)
        (fun v => ContinuousLinearMap.opNorm_comp_le u v))

private def rightMulBig (r : ℕ) : ESpace r →L[ℝ] (ESpace r →L[ℝ] ESpace r) :=
  LinearMap.mkContinuous
    { toFun := rightMulCLM
      map_add' := fun w1 w2 => ContinuousLinearMap.ext fun v => by
        ext x i; simp [rightMulCLM, ContinuousLinearMap.mul_def]
      map_smul' := fun c w => ContinuousLinearMap.ext fun v => by
        ext x i; simp [rightMulCLM, ContinuousLinearMap.mul_def] }
    1
    (fun w => by
      rw [one_mul]
      change ‖rightMulCLM w‖ ≤ ‖w‖
      unfold rightMulCLM
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg w)
        (fun v => (ContinuousLinearMap.opNorm_comp_le v w).trans_eq (mul_comm _ _)))

private lemma contDiff_conjActionBig (r : ℕ) : ContDiff ℝ ∞ (conjActionBig (r := r)) := by
  have h1 : ContDiff ℝ ∞ (fun u : ESpace r => leftMulBig r u) :=
    IsBoundedLinearMap.contDiff
      ⟨⟨fun u1 u2 => map_add (leftMulBig r) u1 u2, fun c u => map_smul (leftMulBig r) c u⟩,
       ⟨1, zero_lt_one, fun u => by
         rw [one_mul]
         change ‖leftMulCLM u‖ ≤ ‖u‖
         unfold leftMulCLM
         exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u)
           (fun v => ContinuousLinearMap.opNorm_comp_le u v)⟩⟩
  have h2a : ContDiff ℝ ∞ (fun w : ESpace r => rightMulBig r w) :=
    IsBoundedLinearMap.contDiff
      ⟨⟨fun w1 w2 => map_add (rightMulBig r) w1 w2, fun c w => map_smul (rightMulBig r) c w⟩,
       ⟨1, zero_lt_one, fun w => by
         rw [one_mul]
         change ‖rightMulCLM w‖ ≤ ‖w‖
         unfold rightMulCLM
         exact LinearMap.mkContinuous_norm_le _ (norm_nonneg w)
           (fun v => (ContinuousLinearMap.opNorm_comp_le v w).trans_eq (mul_comm _ _))⟩⟩
  have h2 : ContDiff ℝ ∞ (fun u : ESpace r => rightMulBig r (adj u)) :=
    h2a.comp (contDiff_adj (r := r))
  have hcomp : ContDiff ℝ ∞ (fun u : ESpace r => (rightMulBig r (adj u)).comp (leftMulBig r u)) :=
    h2.clm_comp h1
  have heq : (conjActionBig (r := r)) = fun u => (rightMulBig r (adj u)).comp (leftMulBig r u) :=
    funext fun u => ContinuousLinearMap.ext fun v => rfl
  rw [heq]
  exact hcomp

private def conjCMap {r : ℕ} (g : UGroup r) : C(ESpace r, ESpace r) :=
  ⟨conjE g, (conjCLM g).continuous⟩

private lemma conjActionBig_of_ugroup {r : ℕ} (g : UGroup r) :
    conjActionBig g.1 = conjCLM g := by
  ext v x i; rfl

private def bigForm {r m : ℕ} (η_0 : AmbientForm (ESpace r) m)
    (p : ESpace r × ESpace r) : ESpace r [⋀^Fin m]→L[ℝ] ℂ :=
  (η_0 (p.2 * p.1 * adj p.2)).compContinuousLinearMap (conjActionBig p.2)

private lemma contDiffOn_bigForm {r m : ℕ} {O_2 : Set (ESpace r)} (hO : IsOpen O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη : ContDiffOn ℝ ∞ η_0 O_2) :
    let Ω : Set (ESpace r × ESpace r) := {p | p.2 * p.1 * adj p.2 ∈ O_2}
    IsOpen Ω ∧ ContDiffOn ℝ ∞ (bigForm η_0) Ω := by
  intro Ω
  have hmul_cd : ContDiff ℝ ∞ (fun p : ESpace r × ESpace r => p.2 * p.1 * adj p.2) :=
    ((contDiff_conjActionBig r).comp contDiff_snd).clm_apply contDiff_fst
  have hΩ : IsOpen Ω := hO.preimage hmul_cd.continuous
  refine ⟨hΩ, ?_⟩
  have hα : ContDiffOn ℝ ∞ (fun p : ESpace r × ESpace r => η_0 (p.2 * p.1 * adj p.2)) Ω :=
    hη.comp hmul_cd.contDiffOn (fun _ hp => hp)
  have hL : ContDiffOn ℝ ∞ (fun p : ESpace r × ESpace r => conjActionBig p.2) Ω :=
    ((contDiff_conjActionBig r).comp contDiff_snd).contDiffOn
  exact contDiffOn_compContinuousLinearMap_alt hα hL

private lemma bigForm_eq_conj {r m : ℕ} (η_0 : AmbientForm (ESpace r) m) (a : ESpace r) (g : UGroup r) :
    bigForm η_0 (a, g⁻¹.1) = (η_0 (conjE g⁻¹ a)).compContinuousLinearMap (conjCLM g⁻¹) := by
  simp only [bigForm, conjActionBig_of_ugroup]
  rfl

private lemma haarAvgForm_eq_bigForm {r m : ℕ} (η_0 : AmbientForm (ESpace r) m) :
    haarAvgForm η_0 = fun a => ∫ g : UGroup r, bigForm η_0 (a, g⁻¹.1) ∂(haarProb r) := by
  ext a v
  simp only [haarAvgForm, bigForm_eq_conj]

private lemma inv_val_continuous (r : ℕ) : Continuous (fun g : UGroup r => g⁻¹.1) :=
  continuous_subtype_val.comp continuous_inv

-- Section 4: Modular properties of haarAvgForm

private lemma haarAvgForm_contDiffOn {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2) :
    ContDiffOn ℝ ∞ (haarAvgForm η_0) O_2 := by
  obtain ⟨hΩ_open, hbig_cd⟩ := contDiffOn_bigForm hO_open hη_cd
  rw [haarAvgForm_eq_bigForm]
  exact contDiffOn_integral_infty (inv_val_continuous r) hΩ_open hO_open
    (fun a ha g => hO_inv g⁻¹ ha) hbig_cd

private lemma haarAvgForm_closed {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2)
    (hη_cl : ∀ a ∈ O_2, extDeriv η_0 a = 0) :
    ∀ a ∈ O_2, extDeriv (haarAvgForm η_0) a = 0 := by
  obtain ⟨hΩ_open, hbig_cd⟩ := contDiffOn_bigForm hO_open hη_cd
  intro a ha
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ESpace r) ℂ
    (fderiv ℝ (haarAvgForm η_0) a) = 0
  rw [haarAvgForm_eq_bigForm]
  refine integral_fderiv_comp_clm_eq_zero (inv_val_continuous r) hΩ_open hO_open
    (fun b hb g => hO_inv g⁻¹ hb) hbig_cd
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ESpace r) ℂ) ha fun g => ?_
  change extDeriv (fun x => bigForm η_0 (x, g⁻¹.1)) a = 0
  have heq_slice : (fun x => bigForm η_0 (x, g⁻¹.1)) =
      fun x => (η_0 (conjE g⁻¹ x)).compContinuousLinearMap (fderiv ℝ (conjE g⁻¹) x) := by
    ext x v
    have hfd : fderiv ℝ (conjE g⁻¹) x = conjCLM g⁻¹ := by
      change fderiv ℝ (conjCLM g⁻¹) x = conjCLM g⁻¹
      exact (conjCLM g⁻¹).fderiv
    rw [bigForm_eq_conj, hfd]
  rw [heq_slice]
  have hpb := extDeriv_pullback
    ((hη_cd.contDiffAt (hO_open.mem_nhds (hO_inv g⁻¹ ha))).differentiableAt (by simp))
    ((conjCLM g⁻¹).contDiff (n := 2)).contDiffAt (by simp)
  rw [hpb, hη_cl (conjE g⁻¹ a) (hO_inv g⁻¹ ha)]
  ext v; simp

private lemma haarAvgForm_inv {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2) :
    ∀ g : UGroup r, ∀ a ∈ O_2, ∀ v : Fin m → ESpace r,
      haarAvgForm η_0 (conjE g a) (fun i => conjE g (v i)) = haarAvgForm η_0 a v := by
  obtain ⟨_, hbig_cd⟩ := contDiffOn_bigForm hO_open hη_cd
  intro u a ha v
  have hL1 : (haarAvgForm η_0 (conjE u a)) (fun i => conjE u (v i)) =
      ∫ g : UGroup r, (bigForm η_0 (conjE u a, g⁻¹.1)) (fun i => conjE u (v i)) ∂(haarProb r) := by
    rw [haarAvgForm_eq_bigForm]
    exact clm_comp_integral_slice hbig_cd (inv_val_continuous r)
      (fun g => hO_inv g⁻¹ (hO_inv u ha)) (evalAltCLM (fun i => conjE u (v i)))
  have hL2 : (haarAvgForm η_0 a) v =
      ∫ g : UGroup r, (bigForm η_0 (a, g⁻¹.1)) v ∂(haarProb r) := by
    rw [haarAvgForm_eq_bigForm]
    exact clm_comp_integral_slice hbig_cd (inv_val_continuous r)
      (fun g => hO_inv g⁻¹ ha) (evalAltCLM v)
  rw [hL1, hL2]
  have hrew : (fun g : UGroup r => (bigForm η_0 (conjE u a, g⁻¹.1)) (fun i => conjE u (v i))) =
      fun g : UGroup r => (bigForm η_0 (a, (u⁻¹ * g)⁻¹.1)) v := by
    ext g
    rw [bigForm_eq_conj, bigForm_eq_conj]
    change η_0 (conjE g⁻¹ (conjE u a)) (fun i => conjE g⁻¹ (conjE u (v i))) =
      η_0 (conjE (u⁻¹ * g)⁻¹ a) (fun i => conjE (u⁻¹ * g)⁻¹ (v i))
    have hmul : g⁻¹ * u = (u⁻¹ * g)⁻¹ := by group
    have hconj : conjE g⁻¹ (conjE u a) = conjE (u⁻¹ * g)⁻¹ a := by
      rw [← conjE_mul, hmul]
    have hvec : (fun i => conjE g⁻¹ (conjE u (v i))) = fun i => conjE (u⁻¹ * g)⁻¹ (v i) := by
      ext i; rw [← conjE_mul, hmul]
    rw [hconj, hvec]
  rw [hrew]
  exact MeasureTheory.integral_mul_left_eq_self (fun g : UGroup r => (bigForm η_0 (a, g⁻¹.1)) v) u⁻¹

private lemma bigForm_simplex_continuousOn {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2)
    {s : Simplex m (ESpace r)} (hs : IsSmoothSimplex s)
    (hs_O : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, simplexExtension s t ∈ O_2) :
    ContinuousOn
      (fun p : Param m × UGroup r =>
        bigForm η_0 (simplexExtension s p.1, p.2⁻¹.1)
          (fun i => fderiv ℝ (simplexExtension s) p.1 (Pi.single i (1 : ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ Set.univ) := by
  obtain ⟨_, hbig_cd⟩ := contDiffOn_bigForm hO_open hη_cd
  obtain ⟨hg_cd, _⟩ := simplexExtension_eq_of_isSmooth hs
  let gs := simplexExtension s
  have hα : ContinuousOn (fun p : Param m × UGroup r => bigForm η_0 (gs p.1, p.2⁻¹.1))
      (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ Set.univ) :=
    hbig_cd.continuousOn.comp
      (((hg_cd 0).continuous.comp continuous_fst).prodMk ((inv_val_continuous r).comp continuous_snd)).continuousOn
      fun p hp => hO_inv p.2⁻¹ (hs_O p.1 hp.1)
  have hv : ∀ i : Fin m, ContinuousOn
      (fun p : Param m × UGroup r => fderiv ℝ gs p.1 (Pi.single i (1 : ℝ)))
      (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ Set.univ) := by
    intro i
    have hfd : Continuous (fderiv ℝ gs) := ((hg_cd 2).fderiv_right (m := 1) (by norm_num)).continuous
    exact ((hfd.clm_apply continuous_const).comp continuous_fst).continuousOn
  exact continuousOn_alt_eval hα hv

private lemma haarAvgForm_simplexPeriod {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2)
    {s : Simplex m (ESpace r)} (hs : IsSmoothSimplex s)
    (hs_O : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, simplexExtension s t ∈ O_2) :
    simplexPeriodE (haarAvgForm η_0) s =
      ∫ g : UGroup r, simplexPeriodE η_0 ((conjCMap g⁻¹).comp s) ∂(haarProb r) := by
  obtain ⟨_, hbig_cd⟩ := contDiffOn_bigForm hO_open hη_cd
  let gs := simplexExtension s
  let F : Param m → UGroup r → ℂ := fun t g =>
    bigForm η_0 (gs t, g⁻¹.1) (fun i => fderiv ℝ gs t (Pi.single i (1 : ℝ)))
  have hF_eval : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m,
      haarAvgForm η_0 (gs t) (fun i => fderiv ℝ gs t (Pi.single i (1 : ℝ))) =
      ∫ g : UGroup r, F t g ∂(haarProb r) := by
    intro t ht
    rw [haarAvgForm_eq_bigForm]
    exact clm_comp_integral_slice hbig_cd (inv_val_continuous r)
      (fun g => hO_inv g⁻¹ (hs_O t ht))
      (evalAltCLM (fun i => fderiv ℝ gs t (Pi.single i (1 : ℝ))))
  have hF_cont : ContinuousOn (Function.uncurry F)
      (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ Set.univ) :=
    bigForm_simplex_continuousOn hO_open hO_inv hη_cd hs hs_O
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)).prod (haarProb r)) := by
    have hK_prod : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ (Set.univ : Set (UGroup r))) :=
      (isCompact_stdSimplex' m).prod isCompact_univ
    obtain ⟨C, hC⟩ := (hK_prod.image_of_continuousOn hF_cont).isBounded.subset_closedBall 0
    have hfin : IsFiniteMeasure (volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_stdSimplex' m).measure_lt_top⟩
    let _ : IsFiniteMeasure (volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)) := hfin
    have hmeas_prod : MeasurableSet (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ (Set.univ : Set (UGroup r))) :=
      (measurableSet_stdSimplex m).prod MeasurableSet.univ
    have hpr : (volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)).prod (haarProb r) =
        (volume.prod (haarProb r)).restrict (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have haesm : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)).prod (haarProb r)) := by
      rw [hpr]
      exact hF_cont.aestronglyMeasurable hmeas_prod
    refine Integrable.of_bound haesm (max C 0) ?_
    have hae_mem : ∀ᵐ p ∂((volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)).prod (haarProb r)),
        p.1 ∈ OMA.S_wp_hodge_conjecture.stdSimplex m := by
      rw [hpr, ae_restrict_iff' hmeas_prod]
      exact ae_of_all _ fun p hp => hp.1
    filter_upwards [hae_mem] with p hp
    have hm : Function.uncurry F p ∈ closedBall (0 : ℂ) C := hC ⟨p, ⟨hp, Set.mem_univ p.2⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans (le_max_left C 0)
  have hlhs : simplexPeriodE (haarAvgForm η_0) s = ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex m,
      ∫ g : UGroup r, F t g ∂(haarProb r) :=
    setIntegral_congr_fun (measurableSet_stdSimplex m) hF_eval
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have hpb_g := simplexPeriodE_pullback (conjCLM g⁻¹) (fun d => (conjCLM g⁻¹).contDiff) η_0 hs
  have hmap_eq : conjCMap g⁻¹ = (⟨conjCLM g⁻¹, (conjCLM g⁻¹).continuous⟩ : C(ESpace r, ESpace r)) :=
    rfl
  dsimp only
  rw [hmap_eq, hpb_g]
  unfold simplexPeriodE pullbackForm
  refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun t _ => ?_
  dsimp only [F]
  rw [bigForm_eq_conj, (conjCLM g⁻¹).fderiv]
  rfl

private lemma continuous_simplexPeriod_conj {r m : ℕ} {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2)
    {s : Simplex m (ESpace r)} (hs : IsSmoothSimplex s)
    (hs_O : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, simplexExtension s t ∈ O_2) :
    Continuous (fun g : UGroup r => simplexPeriodE η_0 ((conjCMap g⁻¹).comp s)) := by
  let gs := simplexExtension s
  have heq_f : (fun g : UGroup r => simplexPeriodE η_0 ((conjCMap g⁻¹).comp s)) =
      fun g => ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex m,
        bigForm η_0 (gs t, g⁻¹.1) (fun i => fderiv ℝ gs t (Pi.single i (1 : ℝ))) := by
    ext g
    have hpb_g := simplexPeriodE_pullback (conjCLM g⁻¹) (fun d => (conjCLM g⁻¹).contDiff) η_0 hs
    have hmap_eq : conjCMap g⁻¹ = (⟨conjCLM g⁻¹, (conjCLM g⁻¹).continuous⟩ : C(ESpace r, ESpace r)) :=
      rfl
    rw [hmap_eq, hpb_g]
    unfold simplexPeriodE pullbackForm
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun t _ => ?_
    rw [bigForm_eq_conj, (conjCLM g⁻¹).fderiv]; rfl
  rw [heq_f]
  have hsc := bigForm_simplex_continuousOn hO_open hO_inv hη_cd hs hs_O
  have hK_prod : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex m ×ˢ (Set.univ : Set (UGroup r))) :=
    (isCompact_stdSimplex' m).prod isCompact_univ
  obtain ⟨C, hC⟩ := (hK_prod.image_of_continuousOn hsc).isBounded.subset_closedBall 0
  rw [continuous_iff_continuousAt]
  intro g0
  have hfin : IsFiniteMeasure (volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_stdSimplex' m).measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m)) := hfin
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max C 0) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun g =>
      (hsc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, Set.mem_univ g⟩)).aestronglyMeasurable (measurableSet_stdSimplex m)
  · refine Filter.Eventually.of_forall fun g => ?_
    rw [ae_restrict_iff' (measurableSet_stdSimplex m)]
    exact ae_of_all _ fun t ht => by
      have hm : bigForm η_0 (gs t, g⁻¹.1) (fun i => fderiv ℝ gs t (Pi.single i (1 : ℝ))) ∈
          closedBall (0 : ℂ) C := hC ⟨(t, g), ⟨ht, Set.mem_univ g⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left C 0)
  · rw [ae_restrict_iff' (measurableSet_stdSimplex m)]
    exact ae_of_all _ fun t ht =>
      (hsc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun g => ⟨ht, Set.mem_univ g⟩)).continuousAt

private lemma haarAvgForm_period {r m : ℕ}
    (h : Chain m (ESpace r) →ₗ[ℚ] ℚ)
    (hbd : ∀ z : Chain (m + 1) (ESpace r), ChainIn (Idem r) z → h (boundary m z) = 0)
    {O_2 : Set (ESpace r)} (hO_open : IsOpen O_2) (hGr_sub : Gr r ⊆ O_2)
    (hO_inv : ∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2)
    {η_0 : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ η_0 O_2)
    (hη_per : ∀ y : Chain m (ESpace r), ChainIn (Gr r) y → IsSmoothChain y → IsCycle y →
      periodE η_0 y = (h y : ℂ)) :
    ∀ y : Chain m (ESpace r), ChainIn (Gr r) y → IsSmoothChain y → IsCycle y →
      periodE (haarAvgForm η_0) y = (h y : ℂ) := by
  intro y hy_gr hy_sm hy_cyc
  have hs_O : ∀ s ∈ y.support, ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m,
      simplexExtension s t ∈ O_2 := by
    intro s hs t ht
    obtain ⟨_, hg_eq⟩ := simplexExtension_eq_of_isSmooth (hy_sm s (Finsupp.mem_support_iff.mp hs))
    have h1 := hg_eq (paramToBary t ht)
    have harg : (fun k : Fin m => (paramToBary t ht).val k.succ) = t := by ext k; simp [paramToBary]
    rw [harg] at h1
    rw [h1]
    exact hGr_sub (hy_gr s (Finsupp.mem_support_iff.mp hs) (paramToBary t ht))
  have hper_int : periodE (haarAvgForm η_0) y =
      ∫ g : UGroup r, periodE η_0 (pushChain (conjCMap g⁻¹) y) ∂(haarProb r) := by
    have h1 : periodE (haarAvgForm η_0) y =
        ∑ s ∈ y.support, (y s : ℂ) * simplexPeriodE (haarAvgForm η_0) s := rfl
    rw [h1]
    have h2 : ∑ s ∈ y.support, (y s : ℂ) * simplexPeriodE (haarAvgForm η_0) s =
        ∑ s ∈ y.support, ∫ g : UGroup r,
          (y s : ℂ) * simplexPeriodE η_0 ((conjCMap g⁻¹).comp s) ∂(haarProb r) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [haarAvgForm_simplexPeriod hO_open hO_inv hη_cd
        (hy_sm s (Finsupp.mem_support_iff.mp hs)) (hs_O s hs), integral_const_mul]
    rw [h2]
    have hint_s : ∀ s ∈ y.support,
        Integrable (fun g : UGroup r =>
          (y s : ℂ) * simplexPeriodE η_0 ((conjCMap g⁻¹).comp s)) (haarProb r) := fun s hs =>
      Integrable.const_mul (continuous_integrable_haar
        (continuous_simplexPeriod_conj hO_open hO_inv hη_cd
          (hy_sm s (Finsupp.mem_support_iff.mp hs)) (hs_O s hs))) _
    rw [← integral_finsetSum y.support hint_s]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    have hpush_eq : periodE η_0 (pushChain (conjCMap g⁻¹) y) =
        ∑ s ∈ y.support, (y s : ℂ) * simplexPeriodE η_0 ((conjCMap g⁻¹).comp s) := by
      conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, periodE_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [single_eq_smul_one s (y s), map_smul, periodE_smul]
      simp [pushChain, periodE_single]
    exact hpush_eq.symm
  rw [hper_int]
  have hconst_g : ∀ g : UGroup r,
      periodE η_0 (pushChain (conjCMap g⁻¹) y) = (h y : ℂ) := by
    intro g
    have hpush_gr : ChainIn (Gr r) (pushChain (conjCMap g⁻¹) y) :=
      chainIn_pushChain (conjCMap g⁻¹) (fun a ha => conjE_mem_gr g⁻¹ ha) hy_gr
    have hpush_sm : IsSmoothChain (pushChain (conjCMap g⁻¹) y) :=
      isSmoothChain_pushChain (conjCLM g⁻¹) (fun d => (conjCLM g⁻¹).contDiff) hy_sm
    have hpush_cyc : IsCycle (pushChain (conjCMap g⁻¹) y) := by
      cases m with
      | zero => trivial
      | succ k =>
        change boundary k (pushChain (conjCMap g⁻¹) y) = 0
        rw [boundary_pushChain, hy_cyc, map_zero]
    rw [hη_per _ hpush_gr hpush_sm hpush_cyc]
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : UGroup r) g⁻¹
    let clamp : ℝ → unitInterval := fun t =>
      ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    let H : C(ESpace r × ℝ, ESpace r) :=
      ⟨fun p => conjE (γ (clamp p.2)) p.1,
        ((contDiff_conjActionBig r).continuous.comp
          (continuous_subtype_val.comp (γ.continuous.comp (hclamp_cont.comp continuous_snd)))).clm_apply
          continuous_fst⟩
    have hH_idem : ∀ a ∈ Gr r, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (a, t) ∈ Idem r :=
      fun a ha t _ => (conjE_mem_gr (γ (clamp t)) ha).1
    have hH0 : ∀ a ∈ Gr r, ContinuousMap.id (ESpace r) a = H (a, 0) := by
      intro a _
      have hc0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
      change a = conjE (γ (clamp 0)) a
      rw [hc0, γ.source, conjE_one]
    have hH1 : ∀ a ∈ Gr r, (conjCMap g⁻¹) a = H (a, 1) := by
      intro a _
      have hc1 : clamp 1 = 1 := Subtype.ext (by simp [clamp])
      change conjE g⁻¹ a = conjE (γ (clamp 1)) a
      rw [hc1, γ.target]
    have hh_eq := homotopy_invariance_cocycle h hbd H hH_idem
      (ContinuousMap.id (ESpace r)) (conjCMap g⁻¹) hH0 hH1 hy_gr hy_cyc
    rw [pushChain_id] at hh_eq
    exact congrArg (fun q : ℚ => (q : ℂ)) hh_eq
  simp_rw [hconst_g, integral_const]
  have hprob : (haarProb r).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  rw [hprob, one_smul]

-- Main theorem of Part 4: U(r+1)-invariant smooth closed m-form on O_2 representing h on Gr r

theorem exists_invariant_closed_form (r m : ℕ)
    (h : Chain m (ESpace r) →ₗ[ℚ] ℚ)
    (hbd : ∀ z : Chain (m + 1) (ESpace r), ChainIn (Idem r) z → h (boundary m z) = 0) :
    ∃ (O_2 : Set (ESpace r)) (ηBar : AmbientForm (ESpace r) m),
      IsOpen O_2 ∧ Gr r ⊆ O_2 ∧
      (∀ g : UGroup r, Set.MapsTo (conjE g) O_2 O_2) ∧
      ContDiffOn ℝ ∞ ηBar O_2 ∧
      (∀ a ∈ O_2, extDeriv ηBar a = 0) ∧
      (∀ g : UGroup r, ∀ a ∈ O_2, ∀ v : Fin m → ESpace r,
        ηBar (conjE g a) (fun i => conjE g (v i)) = ηBar a v) ∧
      (∀ y : Chain m (ESpace r), ChainIn (Gr r) y → IsSmoothChain y → IsCycle y →
        periodE ηBar y = (h y : ℂ)) := by
  obtain ⟨O_2, η_0, hO_open, hGr_sub, hO_inv, hη_cd, hη_cl, hη_per⟩ :=
    exists_closed_form_representing_cocycle r m h hbd
  exact ⟨O_2, haarAvgForm η_0, hO_open, hGr_sub, hO_inv,
    haarAvgForm_contDiffOn hO_open hO_inv hη_cd,
    haarAvgForm_closed hO_open hO_inv hη_cd hη_cl,
    haarAvgForm_inv hO_open hO_inv hη_cd,
    haarAvgForm_period h hbd hO_open hGr_sub hO_inv hη_cd hη_per⟩

end CWPart4


-- ==================== CW_Part5_PullbackMain ====================

namespace CWPart5

open OMA.S_wp_hodge_conjecture CWPart1 CWPart2 CWPart3A CWPart3B CWPart4 Set Metric Filter
open scoped Classical BigOperators Topology ContDiff

-- Section 1: Global C^∞ cutoff of ηBar on ESpace r agreeing with ηBar on open O_3 ⊇ Gr r

private lemma exists_global_cutoff_form {r m : ℕ} {O_2 : Set (ESpace r)}
    (hO_open : IsOpen O_2) (hGr_sub : Gr r ⊆ O_2)
    {ηBar : AmbientForm (ESpace r) m} (hη_cd : ContDiffOn ℝ ∞ ηBar O_2) :
    ∃ (O_3 : Set (ESpace r)) (η_glob : AmbientForm (ESpace r) m),
      IsOpen O_3 ∧ Gr r ⊆ O_3 ∧ O_3 ⊆ O_2 ∧
      ContDiff ℝ ∞ η_glob ∧
      ∀ a ∈ O_3, η_glob a = ηBar a := by
  -- For each x ∈ Gr r, find ρ > 0 with frobBall x (2 * ρ) ⊆ O_2
  have hrad : ∀ x : Gr r, ∃ ρ : ℝ, 0 < ρ ∧ frobBall x.1 (2 * ρ) ⊆ O_2 := by
    intro x
    rcases Metric.isOpen_iff.mp hO_open x.1 (hGr_sub x.2) with ⟨ε, hε, hball⟩
    let C : ℝ := ((r : ℝ) + 1) + 1
    have hC : 0 < C := by positivity
    refine ⟨ε / (2 * C), by positivity, fun a ha => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖a - x.1‖ ≤ ((r : ℝ) + 1) * frobNormE (a - x.1) := norm_le_mul_frobNormE (a - x.1)
    have h2 : frobNormE (a - x.1) < 2 * (ε / (2 * C)) := ha
    have h3 : ((r : ℝ) + 1) ≤ C := by dsimp only [C]; linarith
    have h4 : ((r : ℝ) + 1) * frobNormE (a - x.1) ≤ C * frobNormE (a - x.1) :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    have h5 : C * frobNormE (a - x.1) < C * (2 * (ε / (2 * C))) :=
      mul_lt_mul_of_pos_left h2 hC
    have h6 : C * (2 * (ε / (2 * C))) = ε := by field_simp [ne_of_gt hC]
    linarith
  choose ρ hρ_pos hρ_sub using hrad
  have hcov : Gr r ⊆ ⋃ x : Gr r, frobBall x.1 (ρ x) := fun a ha =>
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, by simp only [frobBall, Set.mem_ofPred_eq, sub_self, frobNormE_zero]; exact hρ_pos ⟨a, ha⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_gr r).elim_finite_subcover (fun x : Gr r => frobBall x.1 (ρ x))
    (fun x => isOpen_frobBall x.1 (ρ x)) hcov
  let b : Gr r → ESpace r → ℝ := fun k a =>
    Real.smoothTransition (2 - frobSqE (a - k.1) / (ρ k) ^ 2)
  have hb_cd : ∀ k : Gr r, ContDiff ℝ ∞ (b k) := fun k =>
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_frobSqE r).comp (contDiff_id.sub contDiff_const)).div_const _))
  have hb_nonneg : ∀ k a, 0 ≤ b k a := fun k a => Real.smoothTransition.nonneg _
  have hb_eq_one : ∀ k a, a ∈ frobBall k.1 (ρ k) → b k a = 1 := by
    intro k a ha
    apply Real.smoothTransition.one_of_one_le
    have hsq : frobSqE (a - k.1) < (ρ k) ^ 2 := (Real.sqrt_lt' (hρ_pos k)).mp ha
    have hdiv : frobSqE (a - k.1) / (ρ k) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos (hρ_pos k))).mpr hsq
    linarith
  have hb_eq_zero : ∀ k a, 3 * (ρ k) ^ 2 < frobSqE (a - k.1) → b k a = 0 := by
    intro k a ha
    apply Real.smoothTransition.zero_of_nonpos
    have hdiv : 3 < frobSqE (a - k.1) / (ρ k) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos (hρ_pos k))).mpr ha
    linarith
  let S : ESpace r → ℝ := fun a => ∑ k ∈ F, b k a
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun k _ => hb_cd k
  have hS_ge_one : ∀ a ∈ Gr r, 1 ≤ S a := by
    intro a ha
    rcases Set.mem_iUnion₂.mp (hF ha) with ⟨k, hkF, hka⟩
    have hbk : b k a = 1 := hb_eq_one k a hka
    have hle : b k a ≤ ∑ j ∈ F, b j a := Finset.single_le_sum (fun j _ => hb_nonneg j a) hkF
    linarith
  let K_supp : Set (ESpace r) := ⋃ k ∈ F, {a : ESpace r | frobSqE (a - k.1) ≤ 3 * (ρ k) ^ 2}
  have hK_closed : IsClosed K_supp :=
    isClosed_biUnion_finset fun k _ =>
      isClosed_le ((contDiff_frobSqE r).continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hK_sub : K_supp ⊆ O_2 := by
    intro a ha
    rcases Set.mem_iUnion₂.mp ha with ⟨k, _, hka⟩
    have hka' : frobSqE (a - k.1) ≤ 3 * (ρ k) ^ 2 := hka
    refine hρ_sub k ?_
    change Real.sqrt (frobSqE (a - k.1)) < 2 * ρ k
    rw [Real.sqrt_lt' (by linarith [hρ_pos k])]
    have hsq_pos : 0 < (ρ k) ^ 2 := sq_pos_of_pos (hρ_pos k)
    nlinarith [hka', hsq_pos]
  let χ : ESpace r → ℝ := fun a => Real.smoothTransition (2 * S a)
  have hχ_cd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul hS_cd)
  let O_3 : Set (ESpace r) := O_2 ∩ {a : ESpace r | (1 : ℝ) / 2 < S a}
  have hO3_open : IsOpen O_3 := hO_open.inter (isOpen_lt continuous_const hS_cd.continuous)
  have hGr_O3 : Gr r ⊆ O_3 := fun a ha => ⟨hGr_sub ha, by change (1 : ℝ) / 2 < S a; linarith [hS_ge_one a ha]⟩
  have hO3_sub : O_3 ⊆ O_2 := Set.inter_subset_left
  let η_glob : AmbientForm (ESpace r) m := fun a => if a ∈ O_2 then χ a • ηBar a else 0
  have hη_glob_cd : ContDiff ℝ ∞ η_glob := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases ha : a ∈ O_2
    · have h1 : ContDiffAt ℝ ∞ (fun x => χ x • ηBar x) a :=
        hχ_cd.contDiffAt.smul (hη_cd.contDiffAt (hO_open.mem_nhds ha))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hO_open.mem_nhds ha] with x hx
      simp only [η_glob, if_pos hx]
    · have haK : a ∈ K_suppᶜ := fun h => ha (hK_sub h)
      have h1 : ContDiffAt ℝ ∞ (fun _ : ESpace r => (0 : ESpace r [⋀^Fin m]→L[ℝ] ℂ)) a :=
        contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds haK] with x hx
      have hSx : S x = 0 := by
        refine Finset.sum_eq_zero fun k hkF => hb_eq_zero k x ?_
        by_contra hle
        exact hx (Set.mem_iUnion₂.mpr ⟨k, hkF, le_of_not_gt hle⟩)
      have hχx : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by rw [hSx]; norm_num)
      by_cases hxO : x ∈ O_2
      · simp only [η_glob, if_pos hxO, hχx]; exact zero_smul ℝ (ηBar x)
      · simp only [η_glob, if_neg hxO]
  refine ⟨O_3, η_glob, hO3_open, hGr_O3, hO3_sub, hη_glob_cd, fun a ha => ?_⟩
  have ha2 : (1 : ℝ) / 2 < S a := ha.2
  have hχ1 : χ a = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [η_glob, if_pos ha.1, hχ1, one_smul]

-- Section 2: Compactness of Z and Segre cube X ⊆ HSpace N, plus homogeneous lifts of X

private lemma denom_ne_zero_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i, z i ≠ 0 := by
    by_contra h
    exact hz (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  rcases hex with ⟨i, hi⟩
  have hre_pos : 0 < (∑ j : Fin (n + 1), z j * star (z j)).re := by
    rw [Complex.re_sum]
    have hnonneg : ∀ j : Fin (n + 1), 0 ≤ (z j * star (z j)).re := fun j => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (z j).re, sq_nonneg (z j).im]
    have hipos : 0 < (z i * star (z i)).re := by
      have hnorm : 0 < ‖z i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      have hre : (z i * star (z i)).re = ‖z i‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      linarith
    exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ i, hipos⟩
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden]
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  exact mul_div_mul_left _ _ hcs

private lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ (fun z hz => denom_ne_zero_of_ne_zero hz)
  · exact ((continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))).continuousOn
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

private lemma contDiffOn_projPt {n : ℕ} :
    ContDiffOn ℝ ∞ (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hcoord : ∀ j : Fin (n + 1), ContDiff ℝ ∞ (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    contDiff_apply ℝ ℂ j
  have hconj : ∀ j : Fin (n + 1), ContDiff ℝ ∞ (fun z : Fin (n + 1) → ℂ => star (z j)) := fun j =>
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hcoord j)
  have hnum : ContDiffOn ℝ ∞ (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2))
      {z : Fin (n + 1) → ℂ | z ≠ 0} := ((hcoord ij.1).mul (hconj ij.2)).contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j))
      {z : Fin (n + 1) → ℂ | z ≠ 0} :=
    (ContDiff.sum fun j _ => (hcoord j).mul (hconj j)).contDiffOn
  have hdiv : ContDiffOn ℝ ∞
      (fun z : Fin (n + 1) → ℂ => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹)
      {z : Fin (n + 1) → ℂ | z ≠ 0} :=
    hnum.mul (hden.inv fun z hz => denom_ne_zero_of_ne_zero hz)
  simpa only [projPt, div_eq_mul_inv] using hdiv

private lemma continuous_mvPoly_eval {r : ℕ} (p : MvPolynomial (Fin r) ℂ) :
    Continuous (fun z : Fin r → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hfun : (fun z : Fin r → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; exact map_add (MvPolynomial.eval z) p q
    rw [hfun]; exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun z : Fin r → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by
      ext z; simp [map_mul]
    rw [hfun]; exact hp.mul (continuous_apply i)

private lemma eval_smul_of_isHomogeneous {r e : ℕ} {p : MvPolynomial (Fin r) ℂ}
    (hp : p.IsHomogeneous e) (c : ℂ) (z : Fin r → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ e * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ j : Fin r, d j = e := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  have hprod : ∏ j : Fin r, (c * z j) ^ d j = c ^ e * ∏ j : Fin r, z j ^ d j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]; ring

private lemma isCompact_of_projAlg {n : ℕ} {Z : Set (HSpace n)} (hZ : ProjAlg n Z) :
    IsCompact Z := by
  rcases hZ with ⟨eqs, heqs, hmem⟩
  let K : Set (Fin (n + 1) → ℂ) :=
    Metric.sphere (0 : Fin (n + 1) → ℂ) 1 ∩ ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0}
  have hK_closed : IsClosed (⋂ f ∈ eqs, {z : Fin (n + 1) → ℂ | MvPolynomial.eval z f = 0}) :=
    isClosed_biInter fun f _ => isClosed_eq (continuous_mvPoly_eval f) continuous_const
  have hK_compact : IsCompact K := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).inter_right hK_closed
  have hK_sub : K ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz.1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hZ_eq : Z = projPt '' K := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨z, hz0, rfl, hzero⟩
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let c : ℂ := ((‖z‖ : ℂ)⁻¹)
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hnz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z), inv_mul_cancel₀ (ne_of_gt hnz)]
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        rcases heqs f hf with ⟨e, hfe⟩
        rw [eval_smul_of_isHomogeneous hfe c z, hzero f hf, mul_zero]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hK_sub hz, rfl, ?_⟩
      intro f hf
      have := hz.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this f hf
  rw [hZ_eq]
  exact hK_compact.image_of_continuousOn (continuousOn_projPt.mono hK_sub)

private lemma segre_cube_compact_and_proj {n N : ℕ}
    (e : Fin (N + 1) ≃ (Fin 3 → Fin (n + 1))) {Z : Set (HSpace n)} (hZ : ProjAlg n Z) :
    let X : Set (HSpace N) :=
      {y | ∃ x : Fin 3 → HSpace n, (∀ t, x t ∈ Z) ∧ ∀ a b, y (a, b) = ∏ t, x t (e a t, e b t)}
    IsCompact X ∧ ∀ y ∈ X, ∃ w : Fin (N + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
  intro X
  have hZ_comp : IsCompact Z := isCompact_of_projAlg hZ
  let segreMap : (Fin 3 → HSpace n) → HSpace N :=
    fun x ab => ∏ t : Fin 3, x t (e ab.1 t, e ab.2 t)
  have hsegre_cont : Continuous segreMap :=
    continuous_pi fun ab => continuous_finsetProd Finset.univ fun t _ =>
      (continuous_apply (e ab.1 t, e ab.2 t)).comp (continuous_apply t)
  have hX_eq : X = segreMap '' Set.pi Set.univ (fun _ : Fin 3 => Z) := by
    ext y
    constructor
    · rintro ⟨x, hxZ, hxy⟩
      exact ⟨x, fun t _ => hxZ t, funext fun ⟨a, b⟩ => (hxy a b).symm⟩
    · rintro ⟨x, hxZ, rfl⟩
      exact ⟨x, fun t => hxZ t (Set.mem_univ t), fun a b => rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hX_eq]
    exact (isCompact_univ_pi fun _ => hZ_comp).image hsegre_cont
  · rintro y ⟨x, hxZ, hxy⟩
    rcases hZ with ⟨_, _, hmemZ⟩
    have hex : ∀ t : Fin 3, ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x t := fun t => by
      rcases (hmemZ (x t)).mp (hxZ t) with ⟨z, hz0, hzx, _⟩
      exact ⟨z, hz0, hzx⟩
    choose z hz0 hzx using hex
    let w : Fin (N + 1) → ℂ := fun a => ∏ t : Fin 3, z t (e a t)
    have hw0 : w ≠ 0 := by
      have hex_c : ∀ t : Fin 3, ∃ c : Fin (n + 1), z t c ≠ 0 := fun t => by
        by_contra h
        exact hz0 t (funext fun c => by by_contra hc; exact h ⟨c, hc⟩)
      choose c hc using hex_c
      intro h0
      have hval : w (e.symm c) = 0 := congrFun h0 (e.symm c)
      dsimp only [w] at hval
      simp only [Equiv.apply_symm_apply] at hval
      exact (Finset.prod_ne_zero_iff.mpr fun t _ => hc t) hval
    refine ⟨w, hw0, ?_⟩
    ext ⟨a, b⟩
    rw [hxy a b]
    simp only [projPt, w]
    have hsp : ∀ f : Fin 3 → ℂ, star (∏ t : Fin 3, f t) = ∏ t : Fin 3, star (f t) := fun f => by
      simpa only [Complex.star_def] using map_prod (starRingEnd ℂ) f Finset.univ
    have hnum : (∏ t : Fin 3, z t (e a t)) * star (∏ t : Fin 3, z t (e b t)) =
        ∏ t : Fin 3, (z t (e a t) * star (z t (e b t))) := by
      rw [hsp, ← Finset.prod_mul_distrib]
    have hden : (∑ c : Fin (N + 1), (∏ t : Fin 3, z t (e c t)) * star (∏ t : Fin 3, z t (e c t))) =
        ∏ t : Fin 3, ∑ j : Fin (n + 1), z t j * star (z t j) := by
      have h1 : ∀ c : Fin (N + 1),
          (∏ t : Fin 3, z t (e c t)) * star (∏ t : Fin 3, z t (e c t)) =
          ∏ t : Fin 3, (z t (e c t) * star (z t (e c t))) := fun c => by
        rw [hsp, ← Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [Fintype.sum_equiv e (fun c => ∏ t : Fin 3, z t (e c t) * star (z t (e c t)))
        (fun f : Fin 3 → Fin (n + 1) => ∏ t : Fin 3, z t (f t) * star (z t (f t))) (fun _ => rfl)]
      exact (Fintype.prod_sum (fun t j => z t j * star (z t j))).symm
    rw [hnum, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hzx t]; rfl

-- Section 3: C^∞ local extensions and holomorphic column frames on D = {w ≠ 0 | projPt w ∈ X}

private lemma smooth_eval_inf {N : ℕ} (p : MvPolynomial (Fin (N + 1)) ℂ) :
    ContDiff ℂ ∞ (fun z : Fin (N + 1) → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℂ ∞ (fun _ : Fin (N + 1) → ℂ => a))
  | add p q hp hq =>
    have hfun : (fun z : Fin (N + 1) → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; exact map_add (MvPolynomial.eval z) p q
    rw [hfun]; exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun z : Fin (N + 1) → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by
      ext z; simp [map_mul]
    rw [hfun]
    exact hp.mul (contDiff_apply ℂ ℂ i)

private lemma liftColumns_inf {N r : ℕ} {D : Set (Fin (N + 1) → ℂ)}
    {P : (Fin (N + 1) → ℂ) → ESpace r}
    {w : Fin (N + 1) → ℂ} (a : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ))
    (col : ∀ v : LSpace r, ∃ p : Fin (r + 1) → MvPolynomial (Fin (N + 1)) ℂ,
      let u := fun z i => MvPolynomial.eval (a z) (p i)
      u w = P w v ∧ ∀ z ∈ D, P z (u z) = u z) :
    ∃ S : (Fin (N + 1) → ℂ) → ESpace r,
      ContDiff ℂ ∞ S ∧ S (a w) = P w ∧ ∀ z ∈ D, P z * S (a z) = S (a z) := by
  let L := LSpace r
  let W := Fin (N + 1) → ℂ
  let b := Pi.basisFun ℂ (Fin (r + 1))
  choose p hp using fun i => col (b i)
  let u : Fin (r + 1) → W → L := fun i z j => MvPolynomial.eval z (p i j)
  let pr : Fin (r + 1) → L →L[ℂ] ℂ := fun i => ContinuousLinearMap.proj i
  let S : W → ESpace r := fun z => ∑ i, (ContinuousLinearMap.smulRightL ℂ L L (pr i)) (u i z)
  have act : ∀ (z : W) (v : L), S z v = ∑ i, v i • u i z := fun z v => by
    dsimp only [S]
    rw [sum_apply]
    rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · refine ContDiff.sum fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ L L (pr i)).contDiff.comp
      (contDiff_pi.mpr fun j => smooth_eval_inf (p i j))
  · apply ContinuousLinearMap.ext
    intro v
    rw [act]
    calc ∑ i, v i • u i (a w)
        = ∑ i, ((b.repr v) i) • P w (b i) :=
          Finset.sum_congr rfl fun i _ => congrArg (fun t => v i • t) (hp i).1
      _ = P w v := by
          have g := congrArg (P w) (b.sum_repr v)
          simpa only [map_sum, map_smul] using g
  · intro z hz
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, act, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul]
      exact congrArg (fun t => v i • t) ((hp i).2 z hz)

private lemma contDiffOn_ringInverse_units {r : ℕ} :
    ContDiffOn ℝ ∞ (Ring.inverse : ESpace r → ESpace r) {a : ESpace r | IsUnit a} := by
  rintro a ⟨u, rfl⟩
  exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt

private lemma contDiffOn_orthoProj_units {r : ℕ} :
    ContDiffOn ℝ ∞ (orthoProj (r := r)) {a : ESpace r | IsUnit (orthoS a)} := by
  have hS_cd : ContDiff ℝ ∞ (orthoS (r := r)) :=
    (contDiff_id.add contDiff_adj).sub contDiff_const
  exact contDiffOn_id.mul (contDiffOn_ringInverse_units.comp hS_cd.contDiffOn (fun _ ha => ha))

-- Section 4: Global C^∞ extension Φ : HSpace N → ESpace r agreeing with orthoProj ∘ F on X

private def hFrobSq {N : ℕ} (x : HSpace N) : ℝ :=
  ∑ p : Fin (N + 1) × Fin (N + 1), ((x p).re ^ 2 + (x p).im ^ 2)

private lemma contDiff_hFrobSq (N : ℕ) : ContDiff ℝ ∞ (hFrobSq (N := N)) := by
  refine ContDiff.sum fun p _ => ?_
  have hp : ContDiff ℝ ∞ (fun x : HSpace N => x p) := contDiff_apply ℝ ℂ p
  have hre : ContDiff ℝ ∞ (fun x : HSpace N => (x p).re) := Complex.reCLM.contDiff.comp hp
  have him : ContDiff ℝ ∞ (fun x : HSpace N => (x p).im) := Complex.imCLM.contDiff.comp hp
  exact (hre.pow 2).add (him.pow 2)

private lemma hFrobSq_eq_sum_norm_sq {N : ℕ} (x : HSpace N) :
    hFrobSq x = ∑ p : Fin (N + 1) × Fin (N + 1), ‖x p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_sq_le_hFrobSq {N : ℕ} (x : HSpace N) : ‖x‖ ^ 2 ≤ hFrobSq x := by
  rw [hFrobSq_eq_sum_norm_sq]
  have hle : ‖x‖ ≤ Real.sqrt (∑ p : Fin (N + 1) × Fin (N + 1), ‖x p‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro p
    have h1 : ‖x p‖ ^ 2 ≤ ∑ q : Fin (N + 1) × Fin (N + 1), ‖x q‖ ^ 2 :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖x q‖) (Finset.mem_univ p)
    exact (Real.sqrt_sq (norm_nonneg (x p))) ▸ Real.sqrt_le_sqrt h1
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (∑ p, ‖x p‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    _ = ∑ p, ‖x p‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma hFrobSq_zero {N : ℕ} : hFrobSq (0 : HSpace N) = 0 := by
  simp [hFrobSq]

private def liftCoord {N : ℕ} (c₀ : Fin (N + 1)) : HSpace N →L[ℝ] (Fin (N + 1) → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (i, c₀)

private lemma liftCoord_projPt_eq {N : ℕ} {c₀ : Fin (N + 1)} {w : Fin (N + 1) → ℂ}
    (hw : w ≠ 0) (hc₀ : w c₀ ≠ 0) :
    liftCoord c₀ (projPt w) ≠ 0 ∧ projPt (liftCoord c₀ (projPt w)) = projPt w := by
  let den : ℂ := ∑ j : Fin (N + 1), w j * star (w j)
  have hden : den ≠ 0 := denom_ne_zero_of_ne_zero hw
  let lam : ℂ := star (w c₀) / den
  have hlam : lam ≠ 0 := div_ne_zero (star_ne_zero.mpr hc₀) hden
  have hsmul : liftCoord c₀ (projPt w) = lam • w := by
    ext i
    simp only [liftCoord, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      projPt, Pi.smul_apply, smul_eq_mul, lam, den]
    ring
  rw [hsmul]
  exact ⟨smul_ne_zero hlam hw, projPt_smul hlam w⟩

private lemma projPt_diag_ne_zero {N : ℕ} {c₀ : Fin (N + 1)} {w : Fin (N + 1) → ℂ}
    (hw : w ≠ 0) (hc₀ : w c₀ ≠ 0) : projPt w (c₀, c₀) ≠ 0 := by
  simp only [projPt]
  exact div_ne_zero (mul_ne_zero hc₀ (star_ne_zero.mpr hc₀)) (denom_ne_zero_of_ne_zero hw)

private lemma exists_local_smooth_orthoProj {N r : ℕ} {X : Set (HSpace N)}
    (hX_proj : ∀ y ∈ X, ∃ w : Fin (N + 1) → ℂ, w ≠ 0 ∧ projPt w = y)
    {F : C(HSpace N, ESpace r)}
    (hF_idem : ∀ x ∈ X, F x * F x = F x)
    (hF_col : ∀ b : Bool,
      let P := fun z : Fin (N + 1) → ℂ => if b then 1 - F (projPt z) else F (projPt z)
      ∀ w ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, ∀ v : LSpace r,
        ∃ p : Fin (r + 1) → MvPolynomial (Fin (N + 1)) ℂ,
          let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
          u w = P w v ∧ ∀ z ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, P z (u z) = u z)
    {x₀ : HSpace N} (hx₀ : x₀ ∈ X) :
    ∃ (U : Set (HSpace N)) (Φ_loc : HSpace N → ESpace r),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ Φ_loc U ∧
      ∀ x ∈ U, x ∈ X → Φ_loc x = orthoProj (F x) := by
  let D : Set (Fin (N + 1) → ℂ) := {z | z ≠ 0 ∧ projPt z ∈ X}
  obtain ⟨w₀, hw₀_ne, hw₀_eq⟩ := hX_proj x₀ hx₀
  have hex_c : ∃ c₀ : Fin (N + 1), w₀ c₀ ≠ 0 := by
    by_contra h
    exact hw₀_ne (funext fun c => by by_contra hc; exact h ⟨c, hc⟩)
  obtain ⟨c₀, hc₀⟩ := hex_c
  let w₁ : Fin (N + 1) → ℂ := liftCoord c₀ x₀
  have hw₁_props : w₁ ≠ 0 ∧ projPt w₁ = x₀ := by
    dsimp only [w₁]; rw [← hw₀_eq]; exact liftCoord_projPt_eq hw₀_ne hc₀
  have hw₁_D : w₁ ∈ D := ⟨hw₁_props.1, hw₁_props.2.symm ▸ hx₀⟩
  obtain ⟨S, dS, hS, eS⟩ := liftColumns_inf (D := D) (P := fun z => F (projPt z)) (w := w₁)
    id (hF_col false w₁ hw₁_D)
  obtain ⟨T, dT, hT, eT⟩ := liftColumns_inf (D := D) (P := fun z => 1 - F (projPt z)) (w := w₁)
    (fun z => star z) (hF_col true w₁ hw₁_D)
  have hstar_cd : ContDiff ℝ ∞ (fun z : Fin (N + 1) → ℂ => star z) :=
    contDiff_pi.mpr fun i => Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)
  let B : (Fin (N + 1) → ℂ) → ESpace r := fun z => S z + T (star z)
  have hB_cd : ContDiff ℝ ∞ B := (dS.restrict_scalars ℝ).add ((dT.restrict_scalars ℝ).comp hstar_cd)
  have hBw₁ : B w₁ = 1 := by
    change S w₁ + T (star w₁) = 1
    change S w₁ = F (projPt w₁) at hS
    rw [hS, hT, add_sub_cancel]
  let f_loc : (Fin (N + 1) → ℂ) → ESpace r := fun z => S z * Ring.inverse (B z)
  let U_B : Set (Fin (N + 1) → ℂ) := {z | IsUnit (B z)}
  have hUB_open : IsOpen U_B := Units.isOpen.preimage hB_cd.continuous
  have hf_cd : ContDiffOn ℝ ∞ f_loc U_B :=
    (dS.restrict_scalars ℝ).contDiffOn.mul
      (contDiffOn_ringInverse_units.comp hB_cd.contDiffOn (fun _ hz => hz))
  have hf_eq : ∀ z ∈ U_B, z ∈ D → f_loc z = F (projPt z) := by
    intro z hzU hzD
    have h1 : (1 - F (projPt z)) * T (star z) = T (star z) := eT z hzD
    have ht : F (projPt z) * T (star z) = 0 := by
      rw [sub_mul, one_mul, sub_eq_self] at h1; exact h1
    have hs : F (projPt z) * S z = S z := eS z hzD
    have ha : F (projPt z) * B z = S z := by
      dsimp only [B]; rw [mul_add, hs, ht, add_zero]
    dsimp only [f_loc]
    rw [← ha, mul_assoc, Ring.mul_inverse_cancel _ hzU, mul_one]
  let O_ortho : Set (ESpace r) := {a | IsUnit (orthoS a)}
  have hO_ortho_open : IsOpen O_ortho :=
    Units.isOpen.preimage (((contDiff_id.add contDiff_adj).sub contDiff_const).continuous)
  let Φ_loc : HSpace N → ESpace r := fun x => orthoProj (f_loc (liftCoord c₀ x))
  let U : Set (HSpace N) :=
    {x : HSpace N | liftCoord c₀ x ∈ U_B ∧ f_loc (liftCoord c₀ x) ∈ O_ortho ∧ x (c₀, c₀) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : HSpace N | liftCoord c₀ x ∈ U_B} :=
      hUB_open.preimage (liftCoord c₀).continuous
    have h2 : IsOpen {x : HSpace N | liftCoord c₀ x ∈ U_B ∧ f_loc (liftCoord c₀ x) ∈ O_ortho} := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxB, hxO⟩
      have hf_cont_x : ContinuousAt (fun y => f_loc (liftCoord c₀ y)) x :=
        (hf_cd.continuousOn.continuousAt (hUB_open.mem_nhds hxB)).comp (liftCoord c₀).continuous.continuousAt
      exact Filter.inter_mem (h1.mem_nhds hxB) (hf_cont_x (hO_ortho_open.mem_nhds hxO))
    have h3 : IsOpen {x : HSpace N | x (c₀, c₀) ≠ 0} :=
      isOpen_ne.preimage (continuous_apply (c₀, c₀))
    have heq : U = {x : HSpace N | liftCoord c₀ x ∈ U_B ∧ f_loc (liftCoord c₀ x) ∈ O_ortho} ∩
        {x : HSpace N | x (c₀, c₀) ≠ 0} := by
      ext x; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    exact h2.inter h3
  have hx₀_U : x₀ ∈ U := by
    have hB1 : liftCoord c₀ x₀ ∈ U_B := by
      change IsUnit (B w₁); rw [hBw₁]; exact isUnit_one
    have hf1 : f_loc (liftCoord c₀ x₀) = F x₀ := by
      rw [hf_eq w₁ hB1 hw₁_D, hw₁_props.2]
    have hO1 : f_loc (liftCoord c₀ x₀) ∈ O_ortho := by
      rw [hf1]; exact isUnit_orthoS_of_idem (hF_idem x₀ hx₀)
    have hdiag : x₀ (c₀, c₀) ≠ 0 := by
      rw [← hw₀_eq]; exact projPt_diag_ne_zero hw₀_ne hc₀
    exact ⟨hB1, hO1, hdiag⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ_loc U :=
    contDiffOn_orthoProj_units.comp
      (hf_cd.comp (liftCoord c₀).contDiff.contDiffOn (fun _ hx => hx.1))
      (fun _ hx => hx.2.1)
  refine ⟨U, Φ_loc, hU_open, hx₀_U, hΦ_cd, fun x hxU hxX => ?_⟩
  obtain ⟨w, hw_ne, hw_eq⟩ := hX_proj x hxX
  have hwc₀ : w c₀ ≠ 0 := by
    intro h0
    have hd : x (c₀, c₀) = 0 := by rw [← hw_eq]; simp [projPt, h0]
    exact hxU.2.2 hd
  have hlift : liftCoord c₀ x ≠ 0 ∧ projPt (liftCoord c₀ x) = x := by
    rw [← hw_eq]; exact liftCoord_projPt_eq hw_ne hwc₀
  have hlift_D : liftCoord c₀ x ∈ D := ⟨hlift.1, hlift.2.symm ▸ hxX⟩
  dsimp only [Φ_loc]
  rw [hf_eq (liftCoord c₀ x) hxU.1 hlift_D, hlift.2]

private lemma exists_global_smooth_orthoProj {N r : ℕ} {X : Set (HSpace N)}
    (hX_comp : IsCompact X)
    (hX_proj : ∀ y ∈ X, ∃ w : Fin (N + 1) → ℂ, w ≠ 0 ∧ projPt w = y)
    {F : C(HSpace N, ESpace r)}
    (hF_idem : ∀ x ∈ X, F x * F x = F x)
    (hF_col : ∀ b : Bool,
      let P := fun z : Fin (N + 1) → ℂ => if b then 1 - F (projPt z) else F (projPt z)
      ∀ w ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, ∀ v : LSpace r,
        ∃ p : Fin (r + 1) → MvPolynomial (Fin (N + 1)) ℂ,
          let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
          u w = P w v ∧ ∀ z ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, P z (u z) = u z) :
    ∃ Φ : HSpace N → ESpace r,
      ContDiff ℝ ∞ Φ ∧ ∀ x ∈ X, Φ x = orthoProj (F x) := by
  have hloc : ∀ x : X, ∃ (U : Set (HSpace N)) (Φ_loc : HSpace N → ESpace r) (ρ : ℝ),
      IsOpen U ∧ 0 < ρ ∧ {y : HSpace N | hFrobSq (y - x.1) < 4 * ρ ^ 2} ⊆ U ∧
      ContDiffOn ℝ ∞ Φ_loc U ∧ ∀ y ∈ U, y ∈ X → Φ_loc y = orthoProj (F y) := by
    intro x
    obtain ⟨U, Φ_loc, hU_open, hxU, hΦ_cd, hΦ_eq⟩ :=
      exists_local_smooth_orthoProj hX_proj hF_idem hF_col x.2
    rcases Metric.isOpen_iff.mp hU_open x.1 hxU with ⟨ε, hε, hball⟩
    refine ⟨U, Φ_loc, ε / 2, hU_open, half_pos hε, fun y hy => hball ?_, hΦ_cd, hΦ_eq⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hy' : hFrobSq (y - x.1) < 4 * (ε / 2) ^ 2 := hy
    have h1 : ‖y - x.1‖ ^ 2 ≤ hFrobSq (y - x.1) := norm_sq_le_hFrobSq (y - x.1)
    have h2 : 4 * (ε / 2) ^ 2 = ε ^ 2 := by ring
    have h3 : ‖y - x.1‖ ^ 2 < ε ^ 2 := by linarith [hy', h1, h2]
    nlinarith [norm_nonneg (y - x.1), hε]
  choose U Φ_loc ρ hU_open hρ_pos hρ_sub hΦ_cd hΦ_eq using hloc
  have hopen_ball : ∀ x : X, IsOpen {y : HSpace N | hFrobSq (y - x.1) < (ρ x) ^ 2} := fun x =>
    isOpen_lt ((contDiff_hFrobSq N).continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hcov : X ⊆ ⋃ x : X, {y : HSpace N | hFrobSq (y - x.1) < (ρ x) ^ 2} := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simp only [Set.mem_ofPred_eq, sub_self, hFrobSq_zero]; exact sq_pos_of_pos (hρ_pos ⟨y, hy⟩)⟩
  obtain ⟨F_cov, hF_cov⟩ := hX_comp.elim_finite_subcover
    (fun x : X => {y : HSpace N | hFrobSq (y - x.1) < (ρ x) ^ 2}) hopen_ball hcov
  let b : X → HSpace N → ℝ := fun k y =>
    Real.smoothTransition (2 - hFrobSq (y - k.1) / (ρ k) ^ 2)
  have hb_cd : ∀ k : X, ContDiff ℝ ∞ (b k) := fun k =>
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_hFrobSq N).comp (contDiff_id.sub contDiff_const)).div_const _))
  have hb_nonneg : ∀ k y, 0 ≤ b k y := fun k y => Real.smoothTransition.nonneg _
  have hb_one : ∀ k y, hFrobSq (y - k.1) < (ρ k) ^ 2 → b k y = 1 := by
    intro k y hy
    apply Real.smoothTransition.one_of_one_le
    have hdiv : hFrobSq (y - k.1) / (ρ k) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos (hρ_pos k))).mpr hy
    linarith
  have hb_zero : ∀ k y, 3 * (ρ k) ^ 2 < hFrobSq (y - k.1) → b k y = 0 := by
    intro k y hy
    apply Real.smoothTransition.zero_of_nonpos
    have hdiv : 3 < hFrobSq (y - k.1) / (ρ k) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos (hρ_pos k))).mpr hy
    linarith
  let g : X → HSpace N → ESpace r := fun k y => if y ∈ U k then b k y • Φ_loc k y else 0
  have hg_cd : ∀ k : X, ContDiff ℝ ∞ (g k) := by
    intro k
    let Kk : Set (HSpace N) := {y : HSpace N | hFrobSq (y - k.1) ≤ 3 * (ρ k) ^ 2}
    have hKk_closed : IsClosed Kk :=
      isClosed_le ((contDiff_hFrobSq N).continuous.comp (continuous_id.sub continuous_const)) continuous_const
    have hKk_sub : Kk ⊆ U k := fun y hy => hρ_sub k (by
      have hy' : hFrobSq (y - k.1) ≤ 3 * (ρ k) ^ 2 := hy
      have hsq : 0 < (ρ k) ^ 2 := sq_pos_of_pos (hρ_pos k)
      change hFrobSq (y - k.1) < 4 * (ρ k) ^ 2
      linarith [hy', hsq])
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U k
    · have h1 : ContDiffAt ℝ ∞ (fun z => b k z • Φ_loc k z) y :=
        (hb_cd k).contDiffAt.smul ((hΦ_cd k).contDiffAt ((hU_open k).mem_nhds hy))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hU_open k).mem_nhds hy] with z hz
      simp only [g, if_pos hz]
    · have hyK : y ∈ Kkᶜ := fun h => hy (hKk_sub h)
      refine (contDiffAt_const (c := (0 : ESpace r))).congr_of_eventuallyEq ?_
      filter_upwards [hKk_closed.isOpen_compl.mem_nhds hyK] with z hz
      have hbz : b k z = 0 := hb_zero k z (lt_of_not_ge hz)
      by_cases hzU : z ∈ U k
      · simp only [g, if_pos hzU, hbz]; exact zero_smul ℝ (Φ_loc k z)
      · simp only [g, if_neg hzU]
  let S_cov : HSpace N → ℝ := fun y => ∑ k ∈ F_cov, b k y
  have hS_cd : ContDiff ℝ ∞ S_cov := ContDiff.sum fun k _ => hb_cd k
  have hS_nonneg : ∀ y, 0 ≤ S_cov y := fun y => Finset.sum_nonneg fun k _ => hb_nonneg k y
  let denom : HSpace N → ℝ := fun y => S_cov y + Real.smoothTransition (1 - 4 * S_cov y)
  have hdenom_cd : ContDiff ℝ ∞ denom :=
    hS_cd.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hS_cd)))
  have hdenom_ne : ∀ y, denom y ≠ 0 := by
    intro y
    by_cases hSy : S_cov y = 0
    · have hst : Real.smoothTransition (1 - 4 * S_cov y) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [hSy]; norm_num)
      dsimp only [denom]; rw [hst, hSy]; norm_num
    · have hpos : 0 < S_cov y := lt_of_le_of_ne (hS_nonneg y) (Ne.symm hSy)
      have hst : 0 ≤ Real.smoothTransition (1 - 4 * S_cov y) := Real.smoothTransition.nonneg _
      dsimp only [denom]; linarith
  let Φ : HSpace N → ESpace r := fun y => (denom y)⁻¹ • ∑ k ∈ F_cov, g k y
  have hΦ_glob_cd : ContDiff ℝ ∞ Φ :=
    (hdenom_cd.inv hdenom_ne).smul (ContDiff.sum fun k _ => hg_cd k)
  refine ⟨Φ, hΦ_glob_cd, fun y hyX => ?_⟩
  have hS_ge_one : 1 ≤ S_cov y := by
    rcases Set.mem_iUnion₂.mp (hF_cov hyX) with ⟨k, hkF, hky⟩
    have hbk : b k y = 1 := hb_one k y hky
    have hle : b k y ≤ ∑ j ∈ F_cov, b j y := Finset.single_le_sum (fun j _ => hb_nonneg j y) hkF
    linarith
  have hdenom_eq : denom y = S_cov y := by
    have hst : Real.smoothTransition (1 - 4 * S_cov y) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [denom]; rw [hst, add_zero]
  have hsum_eq : ∑ k ∈ F_cov, g k y = S_cov y • orthoProj (F y) := by
    have hsum_smul : (∑ k ∈ F_cov, b k y) • orthoProj (F y) =
        ∑ k ∈ F_cov, b k y • orthoProj (F y) := by
      ext x i
      simp only [smul_apply, Pi.smul_apply, sum_apply, Finset.sum_apply,
        Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul]
    change ∑ k ∈ F_cov, g k y = (∑ k ∈ F_cov, b k y) • orthoProj (F y)
    rw [hsum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hyU : y ∈ U k
    · simp only [g, if_pos hyU, hΦ_eq k y hyU hyX]
    · have hnot : ¬ hFrobSq (y - k.1) ≤ 3 * (ρ k) ^ 2 := fun hle =>
        hyU (hρ_sub k (by have hsq := sq_pos_of_pos (hρ_pos k); change hFrobSq (y - k.1) < 4 * (ρ k) ^ 2; linarith))
      have hbk : b k y = 0 := hb_zero k y (lt_of_not_ge hnot)
      simp only [g, if_neg hyU, hbk]
      exact (zero_smul ℝ (orthoProj (F y))).symm
  dsimp only [Φ]
  rw [hdenom_eq, hsum_eq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

-- Section 5: Pure (j, j) Hodge type via unitary Chern-Weil phase U_z = star z • q + (1 - q)

private lemma csmul_mul_E {r : ℕ} (c : ℂ) (a b : ESpace r) : (c • a) * b = c • (a * b) := by
  ext x i; simp [ContinuousLinearMap.mul_def]

private lemma mul_csmul_E {r : ℕ} (c : ℂ) (a b : ESpace r) : a * (c • b) = c • (a * b) := by
  ext x i; simp [ContinuousLinearMap.mul_def]

private lemma csmul_zero_E {r : ℕ} (c : ℂ) : c • (0 : ESpace r) = 0 := by
  ext x i; simp

private lemma rsmul_zero_E {r : ℕ} (a : ESpace r) : (0 : ℝ) • a = 0 := by
  ext x i; simp

private lemma unitary_phase_action {r : ℕ} {q : ESpace r} {z : ℂ}
    (hq : q ∈ Gr r) (hz : ‖z‖ = 1) :
    ∃ u : UGroup r, conjE u q = q ∧
      ∀ dQv dQv_z : ESpace r,
        dQv = dQv * q + q * dQv →
        dQv_z = dQv_z * q + q * dQv_z →
        dQv_z * q = z • (dQv * q) →
        q * dQv_z = star z • (q * dQv) →
        conjE u dQv = dQv_z := by
  have hq2 : q * q = q := hq.1
  have hqadj : adj q = q := hq.2
  have hz_mul : z * star z = 1 := by
    have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hz]; norm_num
  have hsz_mul : star z * z = 1 := by rw [mul_comm]; exact hz_mul
  have hq1q : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq2, sub_self]
  have h1qq : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq2, sub_self]
  have h1q2 : (1 - q) * (1 - q) = 1 - q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hq2]; abel
  let uVal : ESpace r := star z • q + (1 - q)
  have huAdj : adj uVal = z • q + (1 - q) := by
    dsimp only [uVal]
    rw [adj_add, adj_smul_complex, adj_sub, adj_one, hqadj, star_star]
  have hu_unit_r : uVal * adj uVal = 1 := by
    rw [huAdj]; dsimp only [uVal]
    rw [add_mul, mul_add, mul_add]
    simp only [csmul_mul_E, mul_csmul_E, smul_smul, hq2, hq1q, h1qq, h1q2,
      hz_mul, one_smul, csmul_zero_E, add_zero, zero_add]
    abel
  have hu_unit_l : adj uVal * uVal = 1 := by
    rw [huAdj]; dsimp only [uVal]
    rw [add_mul, mul_add, mul_add]
    simp only [csmul_mul_E, mul_csmul_E, smul_smul, hq2, hq1q, h1qq, h1q2,
      hsz_mul, one_smul, csmul_zero_E, add_zero, zero_add]
    abel
  let u : UGroup r := ⟨uVal, ⟨hu_unit_l, hu_unit_r⟩⟩
  have hconj_q : conjE u q = q := by
    change uVal * q * adj uVal = q
    rw [huAdj]; dsimp only [uVal]
    rw [add_mul, csmul_mul_E, hq2, h1qq, add_zero, mul_add,
      mul_csmul_E, csmul_mul_E, smul_smul, hz_mul, one_smul, hq2,
      csmul_mul_E, hq1q, csmul_zero_E, add_zero]
  refine ⟨u, hconj_q, fun dQv dQv_z hsplit hsplit_z hhol hantihol => ?_⟩
  have hq_dQv_q : q * dQv * q = 0 := by
    have h1 := congrArg (fun a => q * a * q) hsplit
    simp only [mul_add, add_mul, mul_assoc, hq2] at h1
    have h2 : q * (dQv * q) = q * (dQv * q) + q * (dQv * q) := by
      simpa only [← mul_assoc, hq2] using h1
    have h3 : q * (dQv * q) = 0 := by
      have := sub_eq_zero.mpr h2.symm
      rw [add_sub_cancel_left] at this
      exact this
    simpa only [mul_assoc] using h3
  have hterm1 : uVal * (dQv * q) * adj uVal = z • (dQv * q) := by
    have hleft : uVal * (dQv * q) = dQv * q := by
      dsimp only [uVal]
      rw [add_mul, csmul_mul_E, sub_mul, one_mul, ← mul_assoc, hq_dQv_q, csmul_zero_E, zero_add, sub_zero]
    rw [hleft, huAdj, mul_add, mul_csmul_E, mul_assoc, hq2, mul_assoc, hq1q, mul_zero, add_zero]
  have hterm2 : uVal * (q * dQv) * adj uVal = star z • (q * dQv) := by
    have hleft : uVal * (q * dQv) = star z • (q * dQv) := by
      dsimp only [uVal]
      rw [add_mul, csmul_mul_E, ← mul_assoc, hq2, ← mul_assoc, h1qq, zero_mul, add_zero]
    rw [hleft, huAdj, mul_add, csmul_mul_E, mul_csmul_E, hq_dQv_q, csmul_zero_E, csmul_zero_E, zero_add,
      csmul_mul_E, mul_sub, mul_one, hq_dQv_q, sub_zero]
  change uVal * dQv * adj uVal = dQv_z
  conv_lhs => rw [hsplit]
  rw [mul_add, add_mul, hterm1, hterm2, ← hhol, ← hantihol, ← hsplit_z]

private lemma tangent_pure_type_at {N r d j : ℕ} {X : Set (HSpace N)}
    {F : C(HSpace N, ESpace r)} (hF_idem : ∀ x ∈ X, F x * F x = F x)
    (hF_col : ∀ b : Bool,
      let P := fun z : Fin (N + 1) → ℂ => if b then 1 - F (projPt z) else F (projPt z)
      ∀ w ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, ∀ v : LSpace r,
        ∃ p : Fin (r + 1) → MvPolynomial (Fin (N + 1)) ℂ,
          let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
          u w = P w v ∧ ∀ z ∈ {z : Fin (N + 1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}, P z (u z) = u z)
    {Φ : HSpace N → ESpace r} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_eq : ∀ x ∈ X, Φ x = orthoProj (F x))
    {O_2 O_3 : Set (ESpace r)} (hGr_O3 : Gr r ⊆ O_3) (hO3_O2 : O_3 ⊆ O_2)
    {ηBar η_glob : AmbientForm (ESpace r) (2 * j)}
    (hη_glob_eq : ∀ a ∈ O_3, η_glob a = ηBar a)
    (hηBar_inv : ∀ u : UGroup r, ∀ a ∈ O_2, ∀ v : Fin (2 * j) → ESpace r,
      ηBar (conjE u a) (fun t => conjE u (v t)) = ηBar a v)
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (N + 1) → ℂ)}
    (hhol : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U)
    {z : ℂ} (hz : ‖z‖ = 1) (v : Fin (2 * j) → HChartSpace d) :
    let a := fun t => projPt (g t)
    let D := fderiv ℝ a x
    pullbackForm Φ η_glob (a x) (fun t => D (z • v t)) =
      z ^ j * star z ^ j * pullbackForm Φ η_glob (a x) (D ∘ v) := by
  intro a D
  rcases hhol with ⟨hU_open, hg_diff, hg_mem⟩
  let Q : HChartSpace d → ESpace r := fun t => Φ (a t)
  have hg_diff_c : DifferentiableAt ℂ g x := hg_diff.differentiableAt (hU_open.mem_nhds hx)
  have hg_diff_r : DifferentiableAt ℝ g x := hg_diff_c.restrictScalars ℝ
  have ha_diff : DifferentiableAt ℝ a x :=
    ((contDiffOn_projPt.contDiffAt (isOpen_ne.mem_nhds (hg_mem x hx).1)).differentiableAt (by simp)).comp x hg_diff_r
  have hΦ_diff : DifferentiableAt ℝ Φ (a x) := hΦ_cd.differentiable (by simp) (a x)
  have hQ_diff : DifferentiableAt ℝ Q x := hΦ_diff.comp x ha_diff
  have hdQ_comp : fderiv ℝ Q x = (fderiv ℝ Φ (a x)).comp D :=
    fderiv_comp x hΦ_diff ha_diff
  let dQ : HChartSpace d →L[ℝ] ESpace r := fderiv ℝ Q x
  let q : ESpace r := Q x
  have hax_X : a x ∈ X := (hg_mem x hx).2
  have hq_eq : q = orthoProj (F (a x)) := hΦ_eq (a x) hax_X
  have hq_gr : q ∈ Gr r := by rw [hq_eq]; exact (orthoProj_props (hF_idem (a x) hax_X)).1
  -- Build local holomorphic frame S(t) = S_0(g(t)) * q with Q(t) * S(t) = S(t) on U and S(x) = q
  let DD : Set (Fin (N + 1) → ℂ) := {w | w ≠ 0 ∧ projPt w ∈ X}
  have hgx_DD : g x ∈ DD := hg_mem x hx
  obtain ⟨S_0, hS0_cd, hS0_w, hS0_eq⟩ := liftColumns_inf (D := DD) (P := fun w => F (projPt w))
    (w := g x) id (hF_col false (g x) hgx_DD)
  let rightQ : ESpace r →L[ℂ] ESpace r :=
    ContinuousLinearMap.compL ℂ (LSpace r) (LSpace r) (LSpace r) |>.flip q
  let S : HChartSpace d → ESpace r := fun t => S_0 (g t) * q
  have hS_diff_c : DifferentiableAt ℂ S x := by
    have h1 : DifferentiableAt ℂ (fun t => S_0 (g t)) x :=
      (hS0_cd.differentiable (by simp) (g x)).comp x (hg_diff.differentiableAt (hU_open.mem_nhds hx))
    exact rightQ.differentiableAt.comp x h1
  have hS_diff_r : DifferentiableAt ℝ S x := hS_diff_c.restrictScalars ℝ
  have hSx : S x = q := by
    dsimp only [S]
    change S_0 (g x) = F (a x) at hS0_w
    rw [hS0_w, hq_eq]
    exact (orthoProj_props (hF_idem (a x) hax_X)).2.2
  have hQS : ∀ t ∈ U, Q t * S t = S t := by
    intro t ht
    have hat_X : a t ∈ X := (hg_mem t ht).2
    have hQt : Q t = orthoProj (F (a t)) := hΦ_eq (a t) hat_X
    have h1 : F (a t) * S_0 (g t) = S_0 (g t) := hS0_eq (g t) (hg_mem t ht)
    have h2 : orthoProj (F (a t)) * F (a t) = F (a t) := (orthoProj_props (hF_idem (a t) hat_X)).2.1
    dsimp only [S]
    rw [hQt, ← mul_assoc, ← h1, ← mul_assoc, h2]
  have hQQ : ∀ t ∈ U, Q t * Q t = Q t := fun t ht => by
    have hat_X : a t ∈ X := (hg_mem t ht).2
    dsimp only [Q]
    rw [hΦ_eq (a t) hat_X]
    exact (orthoProj_props (hF_idem (a t) hat_X)).1.1
  have hQadj : ∀ t ∈ U, adj (Q t) = Q t := fun t ht => by
    have hat_X : a t ∈ X := (hg_mem t ht).2
    dsimp only [Q]
    rw [hΦ_eq (a t) hat_X]
    exact (orthoProj_props (hF_idem (a t) hat_X)).1.2
  -- Differentiate Q*Q = Q, adj Q = Q, Q*S = S at x
  have hsplit : ∀ w : HChartSpace d, dQ w = dQ w * q + q * dQ w := by
    intro w
    have hfd_mul := (hQ_diff.hasFDerivAt.mul' hQ_diff.hasFDerivAt).fderiv
    have heq_f : (Q * Q) =ᶠ[𝓝 x] Q := by
      filter_upwards [hU_open.mem_nhds hx] with t ht; exact hQQ t ht
    have hfd_eq : fderiv ℝ (Q * Q) x = dQ := heq_f.fderiv_eq
    rw [hfd_eq] at hfd_mul
    have hv := congrArg (fun L : HChartSpace d →L[ℝ] ESpace r => L w) hfd_mul
    simpa only [add_apply, smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dQ, q, add_comm] using hv
  have hadj_dQ : ∀ w : HChartSpace d, adj (dQ w) = dQ w := by
    intro w
    have hfd_adj := ((adjCLM (r := r)).hasFDerivAt.comp x hQ_diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun t => adj (Q t)) x = (adjCLM (r := r)).comp dQ at hfd_adj
    have heq_f : (fun t => adj (Q t)) =ᶠ[𝓝 x] Q := by
      filter_upwards [hU_open.mem_nhds hx] with t ht; exact hQadj t ht
    have hfd_eq : fderiv ℝ (fun t => adj (Q t)) x = dQ := heq_f.fderiv_eq
    rw [hfd_eq] at hfd_adj
    exact congrArg (fun L : HChartSpace d →L[ℝ] ESpace r => L w) hfd_adj.symm
  have hhol_dQ : ∀ w : HChartSpace d, dQ (z • w) * q = z • (dQ w * q) := by
    intro w
    have hfd_mul := (hQ_diff.hasFDerivAt.mul' hS_diff_r.hasFDerivAt).fderiv
    have heq_f : (Q * S) =ᶠ[𝓝 x] S := by
      filter_upwards [hU_open.mem_nhds hx] with t ht; exact hQS t ht
    have hfd_eq : fderiv ℝ (Q * S) x = fderiv ℝ S x := heq_f.fderiv_eq
    rw [hfd_eq] at hfd_mul
    have hrel : ∀ u : HChartSpace d, dQ u * q = (1 - q) * fderiv ℝ S x u := fun u => by
      have hv := congrArg (fun L : HChartSpace d →L[ℝ] ESpace r => L u) hfd_mul
      simp only [add_apply, smul_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hSx] at hv
      have hv' : fderiv ℝ S x u = q * fderiv ℝ S x u + dQ u * q := by
        simpa only [dQ, q] using hv
      rw [sub_mul, one_mul]
      exact eq_sub_of_add_eq' hv'.symm
    have hdS_c : fderiv ℝ S x (z • w) = z • fderiv ℝ S x w := by
      have h1 := hS_diff_c.hasFDerivAt.restrictScalars ℝ
      have h2 : fderiv ℝ S x = (fderiv ℂ S x).restrictScalars ℝ := h1.fderiv
      rw [h2]
      exact (fderiv ℂ S x).map_smul z w
    rw [hrel (z • w), hdS_c, mul_csmul_E, ← hrel w]
  have hantihol_dQ : ∀ w : HChartSpace d, q * dQ (z • w) = star z • (q * dQ w) := by
    intro w
    have h1 := congrArg adj (hhol_dQ w)
    rw [adj_mul, adj_smul_complex, adj_mul, hq_gr.2, hadj_dQ (z • w), hadj_dQ w] at h1
    exact h1
  -- Construct unitary U_z and apply U(r+1)-invariance of ηBar
  obtain ⟨u, huq, hu_act⟩ := unitary_phase_action hq_gr hz
  have hudQ : ∀ w : HChartSpace d, conjE u (dQ w) = dQ (z • w) := fun w =>
    hu_act (dQ w) (dQ (z • w)) (hsplit w) (hsplit (z • w)) (hhol_dQ w) (hantihol_dQ w)
  have hz_pow : z ^ j * star z ^ j = 1 := by
    rw [← mul_pow]
    have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hz]; norm_num
  rw [hz_pow, one_mul]
  unfold pullbackForm
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : (⇑(fderiv ℝ Φ (a x)) ∘ fun t => D (z • v t)) = fun t => dQ (z • v t) :=
    funext fun t => by change ((fderiv ℝ Φ (a x)).comp D) (z • v t) = dQ (z • v t); rw [← hdQ_comp]
  have h2 : (⇑(fderiv ℝ Φ (a x)) ∘ ⇑D ∘ v) = fun t => dQ (v t) :=
    funext fun t => by change ((fderiv ℝ Φ (a x)).comp D) (v t) = dQ (v t); rw [← hdQ_comp]
  rw [h1, h2]
  change η_glob q (fun t => dQ (z • v t)) = η_glob q (fun t => dQ (v t))
  rw [hη_glob_eq q (hGr_O3 hq_gr)]
  have h3 : (fun t => dQ (z • v t)) = fun t => conjE u (dQ (v t)) := funext fun t => (hudQ (v t)).symm
  rw [h3]
  conv_lhs => rw [← huq]
  exact hηBar_inv u q (hO3_O2 (hGr_O3 hq_gr)) (fun t => dQ (v t))

-- Section 6: Main Theorem — OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1.H2

private lemma isCycle_pushChain {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) {y : Chain m E} (hy : IsCycle y) : IsCycle (pushChain f y) := by
  cases m with
  | zero => trivial
  | succ k =>
    change boundary k (pushChain f y) = 0
    rw [boundary_pushChain, hy, map_zero]

private lemma periodE_congr_on_chainIn {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {η₁ η₂ : AmbientForm E m} (heq : ∀ a ∈ S, η₁ a = η₂ a)
    {c : Chain m E} (hc : ChainIn S c) (hsm : IsSmoothChain c) :
    periodE η₁ c = periodE η₂ c := by
  change ∑ s ∈ c.support, (c s : ℂ) * simplexPeriodE η₁ s =
    ∑ s ∈ c.support, (c s : ℂ) * simplexPeriodE η₂ s
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 1
  unfold simplexPeriodE
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_stdSimplex m) fun t ht => ?_
  obtain ⟨_, hse⟩ := simplexExtension_eq_of_isSmooth (hsm s (Finsupp.mem_support_iff.mp hs))
  have h1 := hse (paramToBary t ht)
  have harg : (fun k : Fin m => (paramToBary t ht).val k.succ) = t := by ext k; simp [paramToBary]
  rw [harg] at h1
  rw [heq (simplexExtension s t) (h1 ▸ hc s (Finsupp.mem_support_iff.mp hs) (paramToBary t ht))]

theorem main_solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1.H2 := by
  intro n d Z hZ _ _ k _ i j N e V X Y W r L E D F ⟨hF_idem, _, hF_col⟩ h hbd
  -- 1. U(r+1)-invariant closed smooth (2*j)-form ηBar on O_2 ⊇ Gr r representing h
  obtain ⟨O_2, ηBar, hO2_open, hGr_O2, _, hηBar_cd, hηBar_cl, hηBar_inv, hηBar_per⟩ :=
    exists_invariant_closed_form r (2 * j) h hbd
  -- 2. Global C^∞ cutoff η_glob agreeing with ηBar on open O_3 ⊇ Gr r
  obtain ⟨O_3, η_glob, hO3_open, hGr_O3, hO3_O2, hη_glob_cd, hη_glob_eq⟩ :=
    exists_global_cutoff_form hO2_open hGr_O2 hηBar_cd
  -- 3. Compactness & homogeneous lifts of Segre cube X
  obtain ⟨hX_comp, hX_proj⟩ := segre_cube_compact_and_proj e hZ.1
  -- 4. Global C^∞ extension Φ : V → ESpace r agreeing with orthoProj ∘ F on X
  obtain ⟨Φ, hΦ_cd, hΦ_eq⟩ := exists_global_smooth_orthoProj hX_comp hX_proj hF_idem hF_col
  -- 5. Pullback form η := pullbackForm Φ η_glob : AmbientForm V (2 * j)
  let η : AmbientForm V (2 * j) := pullbackForm Φ η_glob
  refine Submodule.subset_span ?_
  refine ⟨η, ?_, ?_, ?_⟩
  -- 5a. Global smoothness
  · intro m'
    exact contDiff_pullbackForm
      (hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      (hη_glob_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  -- 5b. Closedness and pure (j, j) Hodge type along every HolLiftInto X
  · intro U g hhol x hx a D
    refine ⟨?_, ?_⟩
    · -- Closedness: extDeriv η (a x) = 0 (since Φ(a x) ∈ Gr r ⊆ O_3 where η_glob = ηBar)
      intro v
      have hpb := extDeriv_pullback
        (hη_glob_cd.differentiable (by simp) (Φ (a x)))
        (hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (by simp)
      have hax_X : a x ∈ X := (hhol.2.2 x hx).2
      have hΦax_gr : Φ (a x) ∈ Gr r := by
        rw [hΦ_eq (a x) hax_X]; exact (orthoProj_props (hF_idem (a x) hax_X)).1
      have heq_nhds : η_glob =ᶠ[𝓝 (Φ (a x))] ηBar := by
        filter_upwards [hO3_open.mem_nhds (hGr_O3 hΦax_gr)] with b hb
        exact hη_glob_eq b hb
      have hext_eq : extDeriv η_glob (Φ (a x)) = extDeriv ηBar (Φ (a x)) := by
        change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ESpace r) ℂ (fderiv ℝ η_glob (Φ (a x))) =
          ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ESpace r) ℂ (fderiv ℝ ηBar (Φ (a x)))
        rw [heq_nhds.fderiv_eq]
      have hcl : extDeriv η (a x) = 0 := by
        change extDeriv (fun y => (η_glob (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) (a x) = 0
        rw [hpb, hext_eq, hηBar_cl (Φ (a x)) (hO3_O2 (hGr_O3 hΦax_gr))]
        ext w; simp
      rw [hcl]; rfl
    · -- Pure (j, j) type via U_z = star z • q + (1 - q)
      intro z hz v
      exact tangent_pure_type_at hF_idem hF_col hΦ_cd hΦ_eq hGr_O3 hO3_O2
        hη_glob_eq hηBar_inv hhol hx hz v
  -- 5c. Period equality on every smooth cycle y ∈ Y
  · intro y
    let ΦC : C(V, ESpace r) := ⟨Φ, hΦ_cd.continuous⟩
    have hper1 : period η y.val = periodE η_glob (pushChain ΦC y.val) := by
      rw [← periodE_eq_period]
      exact (periodE_pushChain Φ (fun m' => hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        η_glob y.property.2.1).symm
    have hpush_gr : ChainIn (Gr r) (pushChain ΦC y.val) :=
      chainIn_pushChain ΦC (fun x hx => by
        change Φ x ∈ Gr r; rw [hΦ_eq x hx]; exact (orthoProj_props (hF_idem x hx)).1) y.property.1
    have hpush_sm : IsSmoothChain (pushChain ΦC y.val) :=
      isSmoothChain_pushChain Φ (fun m' => hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) y.property.2.1
    have hpush_cyc : IsCycle (pushChain ΦC y.val) := isCycle_pushChain ΦC y.property.2.2
    have hper2 : periodE η_glob (pushChain ΦC y.val) = periodE ηBar (pushChain ΦC y.val) :=
      periodE_congr_on_chainIn (fun a ha => hη_glob_eq a (hGr_O3 ha)) hpush_gr hpush_sm
    have hper3 : periodE ηBar (pushChain ΦC y.val) = (h (pushChain ΦC y.val) : ℂ) :=
      hηBar_per (pushChain ΦC y.val) hpush_gr hpush_sm hpush_cyc
    -- Homotopy invariance from F to Φ along linear path (1 - t) • F x + t • Φ x ∈ Idem r
    let H : C(V × ℝ, ESpace r) :=
      ⟨fun p => (1 - p.2) • F p.1 + p.2 • Φ p.1,
        ((continuous_const.sub continuous_snd).smul (F.continuous.comp continuous_fst)).add
          (continuous_snd.smul (hΦ_cd.continuous.comp continuous_fst))⟩
    have hH_idem : ∀ x ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (x, t) ∈ Idem r := fun x hx t _ => by
      change (1 - t) • F x + t • Φ x ∈ Idem r
      rw [hΦ_eq x hx]
      exact orthoProj_line_mem_idem (hF_idem x hx) t
    have hH0 : ∀ x ∈ X, F x = H (x, 0) := fun x _ => by
      change F x = (1 - (0 : ℝ)) • F x + (0 : ℝ) • Φ x
      rw [sub_zero, one_smul, rsmul_zero_E, add_zero]
    have hH1 : ∀ x ∈ X, ΦC x = H (x, 1) := fun x _ => by
      change Φ x = (1 - (1 : ℝ)) • F x + (1 : ℝ) • Φ x
      rw [sub_self, rsmul_zero_E, one_smul, zero_add]
    have hhom : h (pushChain F y.val) = h (pushChain ΦC y.val) :=
      (homotopy_invariance_cocycle h hbd H hH_idem F ΦC hH0 hH1 y.property.1 y.property.2.2).symm
    have hmap_eq : Finsupp.mapDomain (fun s : Simplex (2 * j) V => F.comp s) y.val =
        pushChain F y.val := rfl
    dsimp only
    rw [hmap_eq, hhom, ← hper3, ← hper2, ← hper1]

end CWPart5

end HodgeChernWeilH2Aux
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1.H2 :=
  HodgeChernWeilH2Aux.CWPart5.main_solution
