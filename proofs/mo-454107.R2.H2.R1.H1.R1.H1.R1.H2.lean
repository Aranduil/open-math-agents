import OMAReductions.R_mo_454107_R2_H2_R1_H1_R1_H1_R1
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace OAI
private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h
private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := if_neg h
end OAI



namespace OAI

/-!
# Gaussian cardinal functions for planar packing

The cardinal family and Fourier kernel follow the construction in
*A sharp Fourier certificate for planar circle packing* (OpenAI, 2026).
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def b : ℝ := Real.sqrt 3 / 2
noncomputable def h : ℝ := 2 / 5
noncomputable def B : ℝ := 4 / 3

def residues : Finset ℕ := {0, 1, 3, 4, 7, 9}


abbrev Node := {n : ℕ // 0 < n ∧ n % 12 ∈ residues}


abbrev X := lp (fun _ : Node × Bool => ℝ) 1

noncomputable def P (s : ℝ) : ℝ :=
  ∏ a ∈ residues, (2 * Real.sin (Real.pi * (s - a) / 12)) ^ 2

noncomputable def Pcoeff : ℕ → ℂ
  | 0 => 5
  | 1 => -1 + 2 * Complex.I * b
  | 2 => 1 + 2 * Complex.I * b
  | 3 => -2
  | 4 => -(1 / 2) + Complex.I * b
  | 5 => -1 - 2 * Complex.I * b
  | 6 => 1
  | _ => 0

noncomputable def Q (n : ℕ) : ℝ :=
  (Real.pi / 6) ^ 2 * ∏ a ∈ residues.erase (n % 12),
    (2 * Real.sin (Real.pi * (((n % 12 : ℕ) : ℝ) - (a : ℝ)) / 12)) ^ 2

noncomputable def D (n : ℕ) : ℝ :=
  (Real.pi / 6) * ∑ a ∈ residues.erase (n % 12),
    (Real.cos (Real.pi * (((n % 12 : ℕ) : ℝ) - (a : ℝ)) / 12) /
      Real.sin (Real.pi * (((n % 12 : ℕ) : ℝ) - (a : ℝ)) / 12))

noncomputable def lambda (t : ℝ) : ℂ :=
  Complex.I / ((b : ℂ) * ((t : ℂ) + Complex.I * (h : ℂ)))
noncomputable def z (t : ℝ) : ℂ :=
  -(B : ℂ) / ((t : ℂ) + Complex.I * (h : ℂ)) - Complex.I * (h : ℂ)


noncomputable def u (n j : ℕ) (t : ℝ) : ℂ :=
  -2 * (Real.pi : ℂ) ^ 2 * Complex.exp (-Complex.I * Real.pi * t * n) *
    ∑ l ∈ Finset.Icc (j+1) 6,
      ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

noncomputable def v (n j : ℕ) (t : ℝ) : ℂ :=
  2 * Complex.I * Real.pi * Complex.exp (-Complex.I * Real.pi * t * n) *
    ∑ l ∈ Finset.Icc (j+1) 6,
      Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

structure CardinalData where
  C : ℝ
  c₀ : ℝ
  d₀ : ℝ
  x : X

noncomputable def density (p : CardinalData) (j : ℕ) (t : ℝ) : ℂ :=
  (p.c₀ : ℂ) * u 0 j t + (p.d₀ : ℂ) * v 0 j t +
    ∑' n : Node, ((p.x (n, false) : ℂ) * u n.val j t +
      (p.x (n, true) : ℂ) * v n.val j t)


noncomputable def kernelMoment (ell : ℕ) (s t : ℝ) : ℂ :=
  lambda t * (Complex.I * Real.pi * z t) ^ ell *
    Complex.exp (Complex.I * Real.pi * z t * s)


noncomputable def K (p : CardinalData) (ell : ℕ) (s : ℝ) : ℝ :=
  ((p.C : ℂ) * (Pcoeff 0 * kernelMoment ell s 0 +
    ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell s ((j : ℝ) / 6)) +
    ∑ j ∈ Finset.range 6,
      ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
        density p j t * kernelMoment ell s t).re

noncomputable def positiveData (x : X) : CardinalData := ⟨0, 0, 0, x⟩


noncomputable def Scoords (x : X) (ni : Node × Bool) : ℝ :=
  if ni.2 then
    (D ni.1.val * K (positiveData x) 0 ni.1.val - K (positiveData x) 1 ni.1.val) /
      Q ni.1.val
  else -K (positiveData x) 0 ni.1.val / Q ni.1.val

noncomputable def fixed₁ (x : X) : CardinalData := ⟨-13/1000, 1, 11/25, x⟩
noncomputable def fixed₂ (x : X) : CardinalData := ⟨17/1000, 0, -46/125, x⟩

theorem b_pos : 0 < b := by unfold b; positivity

theorem b_sq : b ^ 2 = 3 / 4 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem B_eq_inv_b_sq : B = (b ^ 2)⁻¹ := by rw [b_sq]; norm_num [B]

theorem z_im (t : ℝ) : (z t).im = h * (B / (t ^ 2 + h ^ 2) - 1) := by
  simp [z, Complex.div_im, Complex.normSq, pow_two]
  ring

theorem strict_damping {t : ℝ} (ht : |t| ≤ 1) : (26 : ℝ) / 435 ≤ (z t).im := by
  rw [z_im]
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (abs_nonneg t) (show (0 : ℝ) ≤ 1 by norm_num)
    simpa using this.mpr ht
  have hd : 0 < t ^ 2 + h ^ 2 := by unfold h; positivity
  have hb : (4 : ℝ) / 3 / ((29 : ℝ) / 25) ≤ B / (t ^ 2 + h ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4/3) hd
    change t ^ 2 + (2/5 : ℝ) ^ 2 ≤ 29/25
    linarith
  unfold h at *
  norm_num at hb ⊢
  linarith



theorem X_summable (x : X) : Summable (fun ni : Node × Bool => |x ni|) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

theorem X_summable_coord (x : X) (i : Bool) : Summable (fun n : Node => |x (n, i)|) := by
  exact (X_summable x).comp_injective (fun _ _ hh => congrArg Prod.fst hh)


theorem X_norm (x : X) : ‖x‖ = ∑' n : Node, (|x (n, false)| + |x (n, true)|) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]
  rw [(X_summable x).tsum_prod]
  simp only [tsum_bool]

theorem X_summable_pairs (x : X) :
    Summable (fun n : Node => |x (n, false)| + |x (n, true)|) := by
  exact (X_summable_coord x false).add (X_summable_coord x true)


theorem h_pos : 0 < h := by norm_num [h]
theorem B_pos : 0 < B := by norm_num [B]

theorem imaginary_gaussian_denominator (t : ℝ) :
    h ≤ ‖(t : ℂ) + Complex.I * (h : ℂ)‖ := by
  have hh := Complex.abs_im_le_norm ((t : ℂ) + Complex.I * (h : ℂ))
  simpa [abs_of_pos h_pos] using hh

theorem lambda_bound (t : ℝ) : ‖lambda t‖ ≤ 1 / (b * h) := by
  rw [lambda, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b_pos]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos b_pos h_pos)
  exact mul_le_mul_of_nonneg_left (imaginary_gaussian_denominator t) b_pos.le

theorem z_bound (t : ℝ) : ‖z t‖ ≤ B / h + h := by
  have hden : 0 < ‖(t : ℂ) + Complex.I * (h : ℂ)‖ :=
    h_pos.trans_le (imaginary_gaussian_denominator t)
  calc
    ‖z t‖ ≤ ‖-(B : ℂ) / ((t : ℂ) + Complex.I * (h : ℂ))‖ +
      ‖Complex.I * (h : ℂ)‖ := norm_sub_le _ _
    _ = B / ‖(t : ℂ) + Complex.I * (h : ℂ)‖ + h := by
      simp [Complex.norm_real, abs_of_pos B_pos, abs_of_pos h_pos]
    _ ≤ B / h + h := add_le_add
      (div_le_div_of_nonneg_left B_pos.le h_pos (imaginary_gaussian_denominator t)) le_rfl

noncomputable def kappa : ℝ := 26 * Real.pi / 435

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity


theorem kernelMoment_bound (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ 1) :
    ‖kernelMoment ell s t‖ ≤ (1 / (b*h)) * (Real.pi * (B/h+h))^ell *
      Real.exp (-kappa*s) := by
  have hex : ‖Complex.exp (Complex.I * Real.pi * z t * s)‖ ≤
      Real.exp (-kappa*s) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_sub,
      sub_zero, zero_add]
    have hd := strict_damping ht
    dsimp [kappa]
    nlinarith [mul_nonneg Real.pi_pos.le hs]
  unfold kernelMoment
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul]
  have hb' := b_pos
  have hh' := h_pos
  have hB' := B_pos
  have hl := lambda_bound t
  have hz := z_bound t
  gcongr


def coeffMass : ℕ → ℝ
  | 0 => 5
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0

theorem Pcoeff_norm (j : ℕ) : ‖Pcoeff j‖ = coeffMass j := by
  have hb := b_sq
  rcases lt_or_ge j 7 with hj | hj
  · interval_cases j <;>
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num [coeffMass])).mp
    all_goals
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Pcoeff, coeffMass, Complex.normSq]
    all_goals nlinarith [hb]
  · have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    have hj3 : j ≠ 3 := by omega
    have hj4 : j ≠ 4 := by omega
    have hj5 : j ≠ 5 := by omega
    have hj6 : j ≠ 6 := by omega
    simp [Pcoeff, coeffMass]


lemma positive_coeff_mass : ∑ l ∈ Finset.Icc 1 6, ‖Pcoeff l‖ = 10 := by
  simp only [Pcoeff_norm]
  norm_num [Finset.sum_Icc_succ_top, coeffMass]

lemma positive_coeff_mass_le (j : ℕ) : ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l‖ ≤ 10 := by
  rw [← positive_coeff_mass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    simp only [Finset.mem_Icc] at hl ⊢
    omega
  · intro l _ _; exact norm_nonneg _

lemma phase_norm (n : ℕ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * Real.pi * t * n)‖ = 1 := by
  simp [Complex.norm_exp]

lemma atom_phase_norm (n l : ℕ) :
    ‖Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)‖ = 1 := by
  simp [Complex.norm_exp]

lemma frequency_distance_le {l : ℕ} (hl : l ≤ 6) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(l : ℂ)/6 - (t : ℂ)‖ ≤ 1 := by
  have he : (l : ℂ)/6 - (t : ℂ) = (((l : ℝ)/6 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hln : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlu : (l : ℝ) ≤ 6 := by exact_mod_cast hl
  constructor <;> linarith [ht.1, ht.2]


lemma u_bound (n j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖u n j t‖ ≤ 20 * Real.pi^2 := by
  have hs : ‖∑ l ∈ Finset.Icc (j+1) 6,
      ((l : ℂ)/6-t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ)/6*n)‖ ≤ 10 := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6,
        ‖((l : ℂ)/6-t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ)/6*n)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l‖ := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul, norm_mul, atom_phase_norm, mul_one]
        exact (mul_le_mul_of_nonneg_right (frequency_distance_le (Finset.mem_Icc.mp hl).2 ht)
          (norm_nonneg _)).trans_eq (one_mul _)
      _ ≤ 10 := positive_coeff_mass_le j
  unfold u
  rw [norm_mul, norm_mul, norm_mul, norm_pow, phase_norm]
  simp only [norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  nlinarith [sq_nonneg Real.pi]

lemma v_bound (n j : ℕ) {t : ℝ} (_ : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖v n j t‖ ≤ 20 * Real.pi := by
  have hs : ‖∑ l ∈ Finset.Icc (j+1) 6,
      Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ)/6*n)‖ ≤ 10 := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6,
        ‖Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ)/6*n)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l‖ := by simp only [norm_mul, atom_phase_norm, mul_one]
      _ ≤ 10 := positive_coeff_mass_le j
  unfold v
  rw [norm_mul, norm_mul, norm_mul, norm_mul, phase_norm]
  simp only [Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]

noncomputable def densityBound : ℝ := 20 * Real.pi^2

lemma densityBound_nonneg : 0 ≤ densityBound := by unfold densityBound; positivity

lemma v_bound' (n j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖v n j t‖ ≤ densityBound := by
  apply (v_bound n j ht).trans
  unfold densityBound
  nlinarith [Real.pi_gt_three]

lemma summand_bound (x : X) (n : Node) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(x (n, false) : ℂ) * u n.val j t + (x (n, true) : ℂ) * v n.val j t‖ ≤
      densityBound * (|x (n, false)| + |x (n, true)|) := by
  calc
    _ ≤ ‖(x (n, false) : ℂ) * u n.val j t‖ + ‖(x (n, true) : ℂ) * v n.val j t‖ := norm_add_le _ _
    _ = |x (n, false)| * ‖u n.val j t‖ + |x (n, true)| * ‖v n.val j t‖ := by
      simp [Complex.norm_real]
    _ ≤ |x (n, false)| * densityBound + |x (n, true)| * densityBound := by
      gcongr
      exacts [u_bound _ _ ht, v_bound' _ _ ht]
    _ = _ := by ring

lemma density_summable (x : X) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : Node => (x (n, false) : ℂ) * u n.val j t +
      (x (n, true) : ℂ) * v n.val j t) := by
  exact ((X_summable_pairs x).mul_left densityBound).of_norm_bounded
    (fun n => summand_bound x n j ht)

lemma density_bound (p : CardinalData) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖density p j t‖ ≤ densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) := by
  have hnorm : Summable (fun n : Node => ‖(p.x (n, false) : ℂ) * u n.val j t +
      (p.x (n, true) : ℂ) * v n.val j t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => summand_bound p.x n j ht)
    exact (X_summable_pairs p.x).mul_left densityBound
  have hsum : ‖∑' n : Node, ((p.x (n, false) : ℂ) * u n.val j t +
      (p.x (n, true) : ℂ) * v n.val j t)‖ ≤ densityBound * ‖p.x‖ := by
    calc
      _ ≤ ∑' n : Node, ‖(p.x (n, false) : ℂ) * u n.val j t +
        (p.x (n, true) : ℂ) * v n.val j t‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n : Node, densityBound * (|p.x (n, false)| + |p.x (n, true)|) :=
        hnorm.tsum_le_tsum (fun n => summand_bound p.x n j ht)
          ((X_summable_pairs p.x).mul_left densityBound)
      _ = densityBound * ‖p.x‖ := by rw [tsum_mul_left, ← X_norm]
  unfold density
  calc
    _ ≤ ‖(p.c₀ : ℂ) * u 0 j t‖ + ‖(p.d₀ : ℂ) * v 0 j t‖ +
      ‖∑' n : Node, ((p.x (n, false) : ℂ) * u n.val j t +
        (p.x (n, true) : ℂ) * v n.val j t)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ |p.c₀| * densityBound + |p.d₀| * densityBound + densityBound * ‖p.x‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exacts [u_bound _ _ ht, v_bound' _ _ ht]
    _ = _ := by ring


noncomputable def kernelEnvelope (ell : ℕ) (s : ℝ) : ℝ :=
  (1/(b*h)) * (Real.pi*(B/h+h))^ell * Real.exp (-kappa*s)

lemma kernelEnvelope_nonneg (ell : ℕ) (s : ℝ) : 0 ≤ kernelEnvelope ell s := by
  have := b_pos
  have := h_pos
  have := B_pos
  unfold kernelEnvelope
  positivity

lemma kernelMoment_bound' (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖kernelMoment ell s t‖ ≤ kernelEnvelope ell s := by
  apply kernelMoment_bound ell hs
  rw [abs_of_nonneg ht.1]
  exact ht.2

lemma atomic_bound (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖Pcoeff 0 * kernelMoment ell s 0 +
      ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell s ((j : ℝ)/6)‖ ≤
      25 * kernelEnvelope ell s := by
  have hzero : ‖Pcoeff 0 * kernelMoment ell s 0‖ ≤ 5 * kernelEnvelope ell s := by
    rw [norm_mul, Pcoeff_norm]
    apply mul_le_mul_of_nonneg_left (kernelMoment_bound' ell hs (by simp)) (by norm_num [coeffMass])
  have hsum : ‖∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell s ((j : ℝ)/6)‖ ≤
      20 * kernelEnvelope ell s := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 6, ‖2 * Pcoeff j * kernelMoment ell s ((j : ℝ)/6)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 6, 2 * ‖Pcoeff j‖ * kernelEnvelope ell s := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        gcongr
        apply kernelMoment_bound' ell hs
        have hju : (j : ℝ) ≤ 6 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        constructor
        · positivity
        · linarith
      _ = 20 * kernelEnvelope ell s := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, positive_coeff_mass]
        ring
  exact (norm_add_le _ _).trans (by linarith)

lemma piece_interval {j : ℕ} (hj : j < 6) {t : ℝ}
    (ht : t ∈ Set.uIcc ((j : ℝ)/6) (((j : ℝ)+1)/6)) : t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le (by linarith : (j : ℝ)/6 ≤ ((j : ℝ)+1)/6)] at ht
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
  constructor <;> linarith [ht.1, ht.2]

lemma integral_piece_bound (p : CardinalData) (ell j : ℕ) (hj : j < 6)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖∫ t in (j : ℝ)/6..((j : ℝ)+1)/6, density p j t * kernelMoment ell s t‖ ≤
      densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) * kernelEnvelope ell s / 6 := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => density p j t * kernelMoment ell s t)
    (a := (j : ℝ)/6) (b := ((j : ℝ)+1)/6)
    (C := densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) * kernelEnvelope ell s) ?_
  · convert hb using 1
    rw [show ((j : ℝ)+1)/6 - (j : ℝ)/6 = 1/6 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1/6)]
    ring
  · intro t ht
    have htr := piece_interval hj (Set.uIoc_subset_uIcc ht)
    rw [norm_mul]
    exact mul_le_mul (density_bound p j htr) (kernelMoment_bound' ell hs htr)
      (norm_nonneg _) (by have := densityBound_nonneg; positivity)


lemma K_bound (p : CardinalData) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |K p ell s| ≤
      (25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖)) * kernelEnvelope ell s := by
  have hatom : ‖(p.C : ℂ) * (Pcoeff 0 * kernelMoment ell s 0 +
      ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell s ((j : ℝ)/6))‖ ≤
      25 * |p.C| * kernelEnvelope ell s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |p.C| * (25 * kernelEnvelope ell s) := by
        gcongr; exact atomic_bound ell hs
      _ = _ := by ring
  have hsum : ‖∑ j ∈ Finset.range 6,
      ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6, density p j t * kernelMoment ell s t‖ ≤
      densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) * kernelEnvelope ell s := by
    calc
      _ ≤ ∑ j ∈ Finset.range 6,
        ‖∫ t in (j : ℝ)/6..((j : ℝ)+1)/6, density p j t * kernelMoment ell s t‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range 6,
        (densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) * kernelEnvelope ell s / 6) := by
        exact Finset.sum_le_sum fun j hj => integral_piece_bound p ell j (Finset.mem_range.mp hj) hs
      _ = _ := by simp; ring
  unfold K
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by nlinarith))


lemma continuous_u (n j : ℕ) : Continuous (u n j) := by
  unfold u
  fun_prop

lemma continuous_v (n j : ℕ) : Continuous (v n j) := by
  unfold v
  fun_prop

lemma continuousOn_density (p : CardinalData) (j : ℕ) :
    ContinuousOn (density p j) (Set.Icc (0 : ℝ) 1) := by
  unfold density
  refine ((continuous_const.mul (continuous_u 0 j)).add
    (continuous_const.mul (continuous_v 0 j))).continuousOn.add ?_
  apply continuousOn_tsum (u := fun n : Node =>
    densityBound * (|p.x (n, false)| + |p.x (n, true)|))
  · intro n
    exact ((continuous_const.mul (continuous_u n.val j)).add
      (continuous_const.mul (continuous_v n.val j))).continuousOn
  · exact (X_summable_pairs p.x).mul_left densityBound
  · intro n t ht
    exact summand_bound p.x n j ht

lemma denominator_ne (t : ℝ) : (t : ℂ) + Complex.I * h ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at hh
  exact (ne_of_gt h_pos) hh

lemma continuous_lambda : Continuous lambda := by
  unfold lambda
  fun_prop (disch := intro t; exact mul_ne_zero (by exact_mod_cast b_pos.ne') (denominator_ne t))

lemma continuous_z : Continuous z := by
  unfold z
  fun_prop (disch := intro t; exact denominator_ne t)

lemma continuous_kernelMoment (ell : ℕ) (s : ℝ) : Continuous (kernelMoment ell s) := by
  unfold kernelMoment
  exact (continuous_lambda.mul ((continuous_const.mul continuous_z).pow ell)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul continuous_z).mul continuous_const))

lemma piece_integrable (p : CardinalData) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    IntervalIntegrable (fun t => density p j t * kernelMoment ell s t) volume
      ((j : ℝ)/6) (((j : ℝ)+1)/6) := by
  exact ((continuousOn_density p j).mul (continuous_kernelMoment ell s).continuousOn).mono
    (fun _ ht => piece_interval hj ht) |>.intervalIntegrable

lemma density_positive_add (x y : X) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    density (positiveData (x+y)) j t = density (positiveData x) j t +
      density (positiveData y) j t := by
  simp only [density, positiveData, Complex.ofReal_zero, zero_mul, zero_add,
    lp.coeFn_add, Pi.add_apply, Complex.ofReal_add]
  simp_rw [add_mul]
  simp_rw [show ∀ n : Node,
    (x (n, false) : ℂ) * u n.val j t + (y (n, false) : ℂ) * u n.val j t +
    ((x (n, true) : ℂ) * v n.val j t + (y (n, true) : ℂ) * v n.val j t) =
    ((x (n, false) : ℂ) * u n.val j t + (x (n, true) : ℂ) * v n.val j t) +
    ((y (n, false) : ℂ) * u n.val j t + (y (n, true) : ℂ) * v n.val j t) from fun n => by ring]
  exact (density_summable x j ht).tsum_add (density_summable y j ht)

lemma density_positive_smul (r : ℝ) (x : X) (j : ℕ) (t : ℝ) :
    density (positiveData (r • x)) j t = (r : ℂ) * density (positiveData x) j t := by
  simp only [density, positiveData, Complex.ofReal_zero, zero_mul, zero_add,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_assoc, ← mul_add, tsum_mul_left]

lemma K_positive_add (x y : X) (ell : ℕ) (s : ℝ) :
    K (positiveData (x+y)) ell s = K (positiveData x) ell s + K (positiveData y) ell s := by
  have hp (j : ℕ) (hj : j < 6) :
      (∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
        density (positiveData (x+y)) j t * kernelMoment ell s t) =
      (∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
        density (positiveData x) j t * kernelMoment ell s t) +
      (∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
        density (positiveData y) j t * kernelMoment ell s t) := by
    rw [← intervalIntegral.integral_add (piece_integrable _ ell j hj s) (piece_integrable _ ell j hj s)]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [density_positive_add x y j (piece_interval hj ht), add_mul]
  unfold K
  simp only [positiveData, Complex.ofReal_zero, zero_mul, zero_add]
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hp j (Finset.mem_range.mp hj)

lemma K_positive_smul (r : ℝ) (x : X) (ell : ℕ) (s : ℝ) :
    K (positiveData (r • x)) ell s = r * K (positiveData x) ell s := by
  unfold K
  simp only [positiveData, Complex.ofReal_zero, zero_mul, zero_add]
  change (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
    density (positiveData (r • x)) j t * kernelMoment ell s t).re = _
  simp_rw [density_positive_smul, mul_assoc, intervalIntegral.integral_const_mul,
    ← Finset.mul_sum]
  simp [Complex.mul_re, positiveData]


lemma residue_lt {a : ℕ} (ha : a ∈ residues) : a < 12 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

lemma Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q
  apply mul_pos (sq_pos_of_pos (by positivity))
  apply Finset.prod_pos
  intro a ha
  have hane : a ≠ n % 12 := (Finset.mem_erase.mp ha).1
  have hal : a < 12 := residue_lt (Finset.mem_erase.mp ha).2
  have hnl : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hh1 : (-12 : ℝ) < ((n % 12 : ℕ) : ℝ) - a := by
    have ha' : (a : ℝ) < 12 := by exact_mod_cast hal
    have hn' : (0 : ℝ) ≤ ((n % 12 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hh2 : (((n % 12 : ℕ) : ℝ) - a) < 12 := by
    have hn' : ((n % 12 : ℕ) : ℝ) < 12 := by exact_mod_cast hnl
    have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    linarith
  have hs : Real.sin (Real.pi * (((n % 12 : ℕ) : ℝ) - a) / 12) ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt
      (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (by linarith : (0 : ℝ) < ((n%12 : ℕ):ℝ)-a+12)])
      (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (by linarith : (0 : ℝ) < 12-(((n%12 : ℕ):ℝ)-a))])]
    apply div_ne_zero
    · apply mul_ne_zero Real.pi_ne_zero
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hane)
    · norm_num
  exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hs)

lemma Q_mod (n : ℕ) : Q (n % 12) = Q n := by simp [Q]
lemma D_mod (n : ℕ) : D (n % 12) = D n := by simp [D]

noncomputable def nodeWeight (n : ℕ) : ℝ := (1 + |D n|) / Q n
noncomputable def allNodeWeight : ℝ := ∑ a ∈ residues, nodeWeight a

lemma nodeWeight_pos (n : ℕ) : 0 < nodeWeight n := by
  unfold nodeWeight
  exact div_pos (by positivity) (Q_pos n)

lemma allNodeWeight_nonneg : 0 ≤ allNodeWeight := by
  exact Finset.sum_nonneg fun a _ => (nodeWeight_pos a).le

lemma nodeWeight_le (n : Node) : nodeWeight n.val ≤ allNodeWeight := by
  have he : nodeWeight n.val = nodeWeight (n.val % 12) := by rw [nodeWeight, nodeWeight, Q_mod, D_mod]
  rw [he]
  exact Finset.single_le_sum (fun a _ => (nodeWeight_pos a).le) n.property.2

lemma K_positive_bound (x : X) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |K (positiveData x) ell s| ≤ densityBound * ‖x‖ * kernelEnvelope ell s := by
  simpa [positiveData] using K_bound (positiveData x) ell hs

lemma Scoords_bound (x : X) (ni : Node × Bool) :
    |Scoords x ni| ≤ allNodeWeight * densityBound * ‖x‖ *
      (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val) := by
  have he0 := kernelEnvelope_nonneg 0 (ni.1.val : ℝ)
  have he1 := kernelEnvelope_nonneg 1 (ni.1.val : ℝ)
  have hd := densityBound_nonneg
  have hx := norm_nonneg x
  have hq := Q_pos ni.1.val
  have hc0 := K_positive_bound x 0 (Nat.cast_nonneg ni.1.val)
  have hc1 := K_positive_bound x 1 (Nat.cast_nonneg ni.1.val)
  have hlocal : |Scoords x ni| ≤ nodeWeight ni.1.val * densityBound * ‖x‖ *
      (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val) := by
    unfold Scoords nodeWeight
    split
    · rw [abs_div, abs_of_pos hq]
      calc
        _ ≤ (|D ni.1.val| * |K (positiveData x) 0 ni.1.val| +
          |K (positiveData x) 1 ni.1.val|) / Q ni.1.val := by
          apply div_le_div_of_nonneg_right _ hq.le
          exact (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ (|D ni.1.val| * (densityBound * ‖x‖ * kernelEnvelope 0 ni.1.val) +
          densityBound * ‖x‖ * kernelEnvelope 1 ni.1.val) / Q ni.1.val := by gcongr
        _ ≤ _ := by
          apply (div_le_iff₀ hq).mpr
          field_simp
          nlinarith [mul_nonneg (abs_nonneg (D ni.1.val))
            (mul_nonneg (mul_nonneg hd hx) he1), mul_nonneg (mul_nonneg hd hx) he0]
    · rw [abs_div, abs_neg, abs_of_pos hq]
      calc
        _ ≤ (densityBound * ‖x‖ * kernelEnvelope 0 ni.1.val) / Q ni.1.val := by gcongr
        _ ≤ _ := by
          apply (div_le_iff₀ hq).mpr
          field_simp
          nlinarith [mul_nonneg (abs_nonneg (D ni.1.val))
            (mul_nonneg (mul_nonneg hd hx) (add_nonneg he0 he1)),
            mul_nonneg (mul_nonneg hd hx) he1]
  exact hlocal.trans (by gcongr; exact nodeWeight_le ni.1)


lemma exp_nat_summable : Summable (fun n : ℕ => Real.exp (-kappa * n)) := by
  have he : Real.exp (-kappa) < 1 := by rw [Real.exp_lt_one_iff]; linarith [kappa_pos]
  have hh := summable_geometric_of_lt_one (Real.exp_pos (-kappa)).le he
  simpa only [← Real.exp_nat_mul, mul_comm] using hh

lemma kernelEnvelope_summable (ell : ℕ) : Summable (fun n : Node => kernelEnvelope ell n.val) := by
  have hh := exp_nat_summable.comp_injective (i := fun n : Node => n.val) Subtype.val_injective
  exact hh.mul_left ((1/(b*h)) * (Real.pi*(B/h+h))^ell)

lemma pairEnvelope_summable : Summable (fun ni : Node × Bool =>
    kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val) := by
  apply (summable_prod_of_nonneg (fun ni =>
    add_nonneg (kernelEnvelope_nonneg _ _) (kernelEnvelope_nonneg _ _))).mpr
  constructor
  · intro n; exact Summable.of_finite
  · simpa only [tsum_bool] using
      ((kernelEnvelope_summable 0).add (kernelEnvelope_summable 1)).add
        ((kernelEnvelope_summable 0).add (kernelEnvelope_summable 1))

lemma Scoords_summable (x : X) : Summable (fun ni : Node × Bool => |Scoords x ni|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ni => Scoords_bound x ni)
  exact pairEnvelope_summable.mul_left (allNodeWeight * densityBound * ‖x‖)

lemma Scoords_mem (x : X) : Memℓp (Scoords x) 1 := by
  apply memℓp_gen
  simpa using Scoords_summable x

lemma Scoords_add (x y : X) (ni : Node × Bool) :
    Scoords (x+y) ni = Scoords x ni + Scoords y ni := by
  unfold Scoords
  split <;> simp only [K_positive_add] <;> ring

lemma Scoords_smul (r : ℝ) (x : X) (ni : Node × Bool) :
    Scoords (r • x) ni = r * Scoords x ni := by
  unfold Scoords
  split <;> simp only [K_positive_smul] <;> ring

noncomputable def Slinear : X →ₗ[ℝ] X where
  toFun x := ⟨Scoords x, Scoords_mem x⟩
  map_add' x y := lp.ext (funext fun ni => Scoords_add x y ni)
  map_smul' r x := lp.ext (funext fun ni => Scoords_smul r x ni)

noncomputable def Sbound : ℝ := allNodeWeight * densityBound *
  ∑' ni : Node × Bool, (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val)

lemma Sbound_nonneg : 0 ≤ Sbound := by
  unfold Sbound
  exact mul_nonneg (mul_nonneg allNodeWeight_nonneg densityBound_nonneg)
    (tsum_nonneg (fun ni => add_nonneg (kernelEnvelope_nonneg _ _) (kernelEnvelope_nonneg _ _)))

lemma Slinear_bound (x : X) : ‖Slinear x‖ ≤ Sbound * ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]
  change (∑' ni : Node × Bool, |Scoords x ni|) ≤ _
  calc
    _ ≤ ∑' ni : Node × Bool, allNodeWeight * densityBound * ‖x‖ *
      (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val) :=
      (Scoords_summable x).tsum_le_tsum (fun ni => Scoords_bound x ni)
        (pairEnvelope_summable.mul_left _)
    _ = Sbound * ‖x‖ := by rw [tsum_mul_left]; unfold Sbound; ring


noncomputable def S : X →L[ℝ] X := Slinear.mkContinuous Sbound Slinear_bound

lemma S_apply (x : X) (ni : Node × Bool) : S x ni = Scoords x ni := rfl

end SharpPlanar

namespace SharpPlanar
open Complex

noncomputable def complexLambda (t : ℂ) : ℂ :=
  Complex.I / ((b:ℂ) * (t+Complex.I*(h:ℂ)))
noncomputable def complexZ (t : ℂ) : ℂ :=
  -(B:ℂ)/(t+Complex.I*(h:ℂ))-Complex.I*(h:ℂ)

lemma complexLambda_real (t : ℝ) : complexLambda t = lambda t := rfl
lemma complexZ_real (t : ℝ) : complexZ t = z t := rfl


lemma reciprocal_disk_identity (a ζ : ℂ) (r : ℝ)
    (hΔ : Complex.normSq a-r^2 ≠ 0) :
    Complex.normSq (1-a*ζ)-r^2*Complex.normSq ζ =
      (Complex.normSq a-r^2)*Complex.normSq
        (ζ-(((Complex.normSq a-r^2)⁻¹:ℝ):ℂ)*conj a) -
          r^2/(Complex.normSq a-r^2) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,zero_mul] at *
  simp only [← sq] at hΔ
  field_simp [hΔ]
  ring

lemma reciprocal_disk_bound {a u : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hΔ : 0 < Complex.normSq a-r^2) (hu : ‖u-a‖ ≤ r) (hu0 : u ≠ 0) :
    ‖u⁻¹-(((Complex.normSq a-r^2)⁻¹:ℝ):ℂ)*conj a‖ ≤ r/(Complex.normSq a-r^2) := by
  let Δ := Complex.normSq a-r^2
  have hid := reciprocal_disk_identity a u⁻¹ r (ne_of_gt hΔ)
  have he : (1:ℂ)-a*u⁻¹ = (u-a)*u⁻¹ := by field_simp
  rw [he,Complex.normSq_mul,Complex.normSq_eq_norm_sq (u-a)] at hid
  have hnon : 0 ≤ Complex.normSq u⁻¹ := Complex.normSq_nonneg _
  have hsmall : Complex.normSq a-r^2 > 0 := hΔ
  have hprod : (‖u-a‖^2-r^2)*Complex.normSq u⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u-a)]) hnon
  rw [Complex.normSq_eq_norm_sq (u⁻¹-(((Complex.normSq a-r^2)⁻¹:ℝ):ℂ)*conj a)] at hid
  have hdpos : 0 < Δ := hΔ
  have hdne : Δ ≠ 0 := ne_of_gt hdpos
  have hratio : 0 ≤ r/Δ := div_nonneg hr hdpos.le
  have hn := norm_nonneg (u⁻¹-((Δ⁻¹:ℝ):ℂ)*conj a)
  have hsq : ‖u⁻¹-((Δ⁻¹:ℝ):ℂ)*conj a‖^2 ≤ (r/Δ)^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hdpos)).mp
    have heq : Δ^2*(r/Δ)^2 = r^2 := by field_simp
    rw [heq]
    have hprod' : Δ*‖u⁻¹-((Δ⁻¹:ℝ):ℂ)*conj a‖^2 ≤ r^2/Δ := by
      dsimp [Δ]
      nlinarith only [hid,hprod]
    have hh := mul_le_mul_of_nonneg_left hprod' hdpos.le
    have heq' : Δ*(r^2/Δ) = r^2 := by field_simp
    rw [heq'] at hh
    nlinarith only [hh]
  dsimp [Δ] at *
  nlinarith only [hsq, hn, hratio]


noncomputable def diskCenter (j : ℕ) : ℝ := (2*(j:ℝ)+1)/12

lemma disk_coordinate_bounds {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖t‖ ≤ 13/12 ∧ -(1/6:ℝ) ≤ t.im ∧ t.im ≤ 1/6 := by
  have hc0 : 0 ≤ diskCenter j := by unfold diskCenter; positivity
  have hc1 : diskCenter j ≤ 11/12 := by
    unfold diskCenter
    have : (j:ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    linarith
  have hi := (Complex.abs_im_le_norm (t-(diskCenter j:ℂ))).trans ht
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_le] at hi
  refine ⟨?_, hi⟩
  have hn := norm_add_le (t-(diskCenter j:ℂ)) (diskCenter j:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc0] at hn
  linarith

lemma disk_denominator_lower {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    7/30 ≤ ‖t+Complex.I*(h:ℂ)‖ := by
  have hi := (disk_coordinate_bounds hj ht).2.1
  have hn := (le_abs_self (t+Complex.I*(h:ℂ)).im).trans (Complex.abs_im_le_norm _)
  simp only [Complex.add_im,Complex.I_mul_im,Complex.ofReal_re] at hn
  norm_num [h] at hn ⊢
  linarith

lemma disk_denominator_ne {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) : t+Complex.I*(h:ℂ) ≠ 0 := by
  have hb := disk_denominator_lower hj ht
  intro he
  rw [he,norm_zero] at hb
  norm_num at hb

lemma b_lower_simple : 43/50 < b := by
  have hh := b_sq
  have hp := b_pos
  nlinarith

lemma disk_lambda_bound {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) : ‖complexLambda t‖ < 5 := by
  have hd := disk_denominator_lower hj ht
  have hb := b_lower_simple
  rw [complexLambda,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos b_pos]
  apply (div_lt_iff₀ (mul_pos b_pos (by linarith))).mpr
  nlinarith

lemma disk_z_bound {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) : ‖complexZ t‖ < 31/5 := by
  have hd := disk_denominator_lower hj ht
  have hm := norm_sub_le (-(B:ℂ)/(t+Complex.I*(h:ℂ))) (Complex.I*(h:ℂ))
  simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,
    Complex.norm_I,one_mul,abs_of_pos B_pos,abs_of_pos h_pos] at hm
  have hb : B/‖t+Complex.I*(h:ℂ)‖ ≤ (40:ℝ)/7 := by
    apply (div_le_iff₀ (by linarith : 0 < ‖t+Complex.I*(h:ℂ)‖)).mpr
    norm_num [B]
    linarith
  change ‖-(B:ℂ)/(t+Complex.I*(h:ℂ))-Complex.I*(h:ℂ)‖ < _
  norm_num [h] at hm hb ⊢
  linarith

lemma disk_delta_bounds {j : ℕ} (hj : j < 6) :
    167/1200 ≤ Complex.normSq ((diskCenter j:ℂ)+Complex.I*(h:ℂ))-(1/6:ℝ)^2 ∧
    Complex.normSq ((diskCenter j:ℂ)+Complex.I*(h:ℂ))-(1/6:ℝ)^2 ≤ 389/400 := by
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hj5 : (j:ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_mul_re,Complex.I_mul_im,
    neg_zero,add_zero,zero_add]
  unfold diskCenter h
  constructor <;> nlinarith [sq_nonneg (j:ℝ)]

lemma disk_z_imaginary {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    -(1402/17505:ℝ) ≤ (complexZ t).im := by
  let a : ℂ := (diskCenter j:ℂ)+Complex.I*(h:ℂ)
  let Δ : ℝ := Complex.normSq a-(1/6:ℝ)^2
  have hΔ : 0 < Δ := by
    have hh := (disk_delta_bounds hj).1
    change 167/1200 ≤ Δ at hh
    linarith
  have hΔ1 : Δ ≤ 389/400 := (disk_delta_bounds hj).2
  have hrec := reciprocal_disk_bound (a:=a) (u:=t+Complex.I*(h:ℂ))
    (by norm_num : (0:ℝ) ≤ 1/6) hΔ
    (by simpa [a] using ht) (disk_denominator_ne hj ht)
  have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm
    ((t+Complex.I*(h:ℂ))⁻¹-((Δ⁻¹:ℝ):ℂ)*conj a)).trans hrec)
  have haim : a.im = h := by simp [a]
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_im,zero_mul,add_zero,haim] at hi
  change (t+Complex.I*(h:ℂ))⁻¹.im-Δ⁻¹*(-h) ≤ (1/6)/Δ at hi
  have htop : (t+Complex.I*(h:ℂ))⁻¹.im ≤ ((1/6:ℝ)-h)/Δ := by
    rw [div_eq_mul_inv] at hi ⊢
    nlinarith only [hi]
  have heq : (complexZ t).im = -B*(t+Complex.I*(h:ℂ))⁻¹.im-h := by
    simp [complexZ,div_eq_mul_inv,Complex.mul_im]
  rw [heq]
  have hb := mul_le_mul_of_nonpos_left htop (neg_nonpos.mpr B_pos.le)
  have hq : -(1402/17505:ℝ) ≤ -B*((1/6-h)/Δ)-h := by
    have hh : (-(1402/17505:ℝ)+h)*Δ ≤ -B*(1/6-h) := by
      norm_num [B,h] at *
      nlinarith
    have hh' := (le_div_iff₀ hΔ).mpr hh
    linear_combination hh'
  linarith

lemma disk_z_imaginary_simple {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    -(81/1000:ℝ) < (complexZ t).im := by
  have hh := disk_z_imaginary hj ht
  linarith

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set


noncomputable def complexU (n j : ℕ) (t : ℂ) : ℂ :=
  -2 * (Real.pi:ℂ)^2 * Complex.exp (-Complex.I*Real.pi*t*n) *
    ∑ l ∈ Finset.Icc (j+1) 6,
      ((l:ℂ)/6-t)*Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)
noncomputable def complexV (n j : ℕ) (t : ℂ) : ℂ :=
  2*Complex.I*Real.pi*Complex.exp (-Complex.I*Real.pi*t*n) *
    ∑ l ∈ Finset.Icc (j+1) 6,
      Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)

lemma complexU_real (n j : ℕ) (t : ℝ) : complexU n j t = u n j t := rfl
lemma complexV_real (n j : ℕ) (t : ℝ) : complexV n j t = v n j t := rfl

lemma disk_frequency_distance {j : ℕ} (hj : j < 6) {l : ℕ}
    (hl : l ∈ Finset.Icc (j+1) 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) : ‖(l:ℂ)/6-t‖ ≤ 13/12 := by
  have hjr : (j:ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (l:ℝ) ≤ 6 := by exact_mod_cast (Finset.mem_Icc.mp hl).2
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hh : ‖(l:ℂ)/6-(diskCenter j:ℂ)‖ ≤ 11/12 := by
    rw [show (l:ℂ)/6-(diskCenter j:ℂ) = (((l:ℝ)/6-diskCenter j:ℝ):ℂ) by push_cast; rfl]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    unfold diskCenter
    constructor <;> linarith
  have hn := norm_sub_le ((l:ℂ)/6-(diskCenter j:ℂ)) (t-(diskCenter j:ℂ))
  rw [sub_sub_sub_cancel_right] at hn
  linarith

lemma disk_phase_bound {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖Complex.exp (-Complex.I*Real.pi*t*n)‖ ≤ Real.exp (100*Real.pi/6) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have ht' := (disk_coordinate_bounds hj ht).2.2
  have hn' : (n:ℝ) ≤ 100 := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    mul_zero,sub_zero,neg_zero,Complex.mul_im,zero_add]
  nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hn0,
    mul_nonneg Real.pi_pos.le (show 0 ≤ 100-(n:ℝ) by linarith)]

lemma complexU_disk_bound {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖complexU n j t‖ ≤ 250*Real.exp (100*Real.pi/6) := by
  have hs : ‖∑ l ∈ Finset.Icc (j+1) 6,
      ((l:ℂ)/6-t)*Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ ≤ (13/12)*10 := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6,
        ‖((l:ℂ)/6-t)*Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6, (13/12)*‖Pcoeff l‖ := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul,norm_mul,atom_phase_norm,mul_one]
        exact mul_le_mul_of_nonneg_right (disk_frequency_distance hj hl ht) (norm_nonneg _)
      _ ≤ (13/12)*10 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (positive_coeff_mass_le j) (by norm_num)
  unfold complexU
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ 2*Real.pi^2 * Real.exp (100*Real.pi/6) * ((13/12)*10) := by
      gcongr
      exact disk_phase_bound hj hn ht
    _ ≤ _ := by
      have hp := Real.pi_lt_d2
      have hp0 := Real.pi_pos
      have hp2 : Real.pi^2 < 10 := by nlinarith
      have he := Real.exp_pos (100*Real.pi/6)
      nlinarith

lemma complexV_disk_bound {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖complexV n j t‖ ≤ 250*Real.exp (100*Real.pi/6) := by
  have hs : ‖∑ l ∈ Finset.Icc (j+1) 6,
      Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ ≤ 10 := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l‖ := by simp only [norm_mul,atom_phase_norm,mul_one]
      _ ≤ 10 := positive_coeff_mass_le j
  unfold complexV
  simp only [norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ 2*Real.pi*Real.exp (100*Real.pi/6)*10 := by
      gcongr
      exact disk_phase_bound hj hn ht
    _ ≤ _ := by
      have := Real.pi_lt_d2
      have := Real.exp_pos (100*Real.pi/6)
      nlinarith

noncomputable def finiteDensity (c d : ℕ → ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  ∑ n ∈ Finset.range 101, ((c n:ℂ)*complexU n j t + (d n:ℂ)*complexV n j t)

lemma finiteDensity_disk_bound (c d : ℕ → ℝ)
    (hw : ∑ n ∈ Finset.range 101, (|c n|+|d n|) ≤ 3)
    {j : ℕ} (hj : j < 6) {t : ℂ} (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖finiteDensity c d j t‖ ≤ 1000*Real.exp (100*Real.pi/6) := by
  unfold finiteDensity
  calc
    _ ≤ ∑ n ∈ Finset.range 101, ‖(c n:ℂ)*complexU n j t + (d n:ℂ)*complexV n j t‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range 101, (|c n|+|d n|)*(250*Real.exp (100*Real.pi/6)) := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        _ ≤ ‖(c n:ℂ)*complexU n j t‖ + ‖(d n:ℂ)*complexV n j t‖ := norm_add_le _ _
        _ ≤ |c n| *(250*Real.exp (100*Real.pi/6)) + |d n| *(250*Real.exp (100*Real.pi/6)) := by
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          gcongr
          · exact complexU_disk_bound hj (by have := Finset.mem_range.mp hn; omega) ht
          · exact complexV_disk_bound hj (by have := Finset.mem_range.mp hn; omega) ht
        _ = _ := by ring
    _ ≤ 3*(250*Real.exp (100*Real.pi/6)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ _ := by have := Real.exp_pos (100*Real.pi/6); linarith

end SharpPlanar

namespace SharpPlanar
open Complex

noncomputable def complexDirectFactor (m y : ℝ) (ell : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I*Real.pi*t*m) * (Complex.I*Real.pi*t*y)^ell / (ell.factorial:ℂ)
noncomputable def complexTransformedFactor (m y : ℝ) (ell : ℕ) (t : ℂ) : ℂ :=
  complexLambda t * Complex.exp (Complex.I*Real.pi*complexZ t*m) *
    (Complex.I*Real.pi*complexZ t*y)^ell / (ell.factorial:ℂ)

lemma divided_power_norm (w : ℂ) (ell : ℕ) :
    ‖w^ell / (ell.factorial:ℂ)‖ ≤ Real.exp ‖w‖ := by
  simpa only [norm_div,norm_pow,Complex.norm_natCast] using
    Real.pow_div_factorial_le_exp ‖w‖ (norm_nonneg w) ell

lemma phase_exp_norm_bound {w : ℂ} {m L : ℝ} (hm : 0 ≤ m) (hw : -L ≤ w.im) :
    ‖Complex.exp (Complex.I*Real.pi*w*m)‖ ≤ Real.exp (Real.pi*m*L) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,
    zero_sub,sub_zero,zero_add]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hm) (show 0 ≤ w.im+L by linarith)]

lemma complexDirectFactor_disk_bound {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) {m y : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (hy : |y| ≤ 3/2) (ell : ℕ) :
    ‖complexDirectFactor m y ell t‖ ≤ Real.exp (Real.pi*(100/6+13/8)) := by
  have htn := (disk_coordinate_bounds hj ht).1
  have hti := (disk_coordinate_bounds hj ht).2.1
  have he : ‖Complex.exp (Complex.I*Real.pi*t*m)‖ ≤ Real.exp (Real.pi*100/6) := by
    refine (phase_exp_norm_bound hm0 hti).trans ?_
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hp : ‖(Complex.I*Real.pi*t*y)^ell/(ell.factorial:ℂ)‖ ≤
      Real.exp (Real.pi*(13/8)) := by
    refine (divided_power_norm _ ell).trans (Real.exp_le_exp.mpr ?_)
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hh := mul_le_mul htn hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 13/12)
    nlinarith [Real.pi_pos]
  rw [complexDirectFactor,mul_div_assoc,norm_mul]
  calc
    _ ≤ Real.exp (Real.pi*100/6)*Real.exp (Real.pi*(13/8)) :=
      mul_le_mul he hp (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma complexTransformedFactor_disk_bound {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) {m y : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (hy : |y| ≤ 3/2) (ell : ℕ) :
    ‖complexTransformedFactor m y ell t‖ ≤ 5*Real.exp (Real.pi*(87/5)) := by
  have htn := (disk_z_bound hj ht).le
  have hti := (disk_z_imaginary_simple hj ht).le
  have he : ‖Complex.exp (Complex.I*Real.pi*complexZ t*m)‖ ≤ Real.exp (Real.pi*(81/10)) := by
    refine (phase_exp_norm_bound hm0 hti).trans ?_
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hp : ‖(Complex.I*Real.pi*complexZ t*y)^ell/(ell.factorial:ℂ)‖ ≤
      Real.exp (Real.pi*(93/10)) := by
    refine (divided_power_norm _ ell).trans (Real.exp_le_exp.mpr ?_)
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hh := mul_le_mul htn hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 31/5)
    nlinarith [Real.pi_pos]
  rw [complexTransformedFactor,mul_div_assoc,norm_mul,norm_mul]
  calc
    _ ≤ (5*Real.exp (Real.pi*(81/10)))*Real.exp (Real.pi*(93/10)) :=
      mul_le_mul (mul_le_mul (disk_lambda_bound hj ht).le he (norm_nonneg _)
        (by norm_num)) hp (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

lemma numerical_moment_bound : (5000:ℝ)*Real.exp 111 < (10:ℝ)^53 := by
  have he : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
  have hex : Real.exp 111 = (Real.exp 1)^111 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hex]
  have hp : (Real.exp 1)^111 ≤ (11/4:ℝ)^111 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le 111
  calc
    _ ≤ 5000*(11/4:ℝ)^111 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ < _ := by norm_num

lemma directIntegrand_disk_bound (c d : ℕ → ℝ)
    (hw : ∑ n ∈ Finset.range 101, (|c n|+|d n|) ≤ 3)
    {j : ℕ} (hj : j < 6) {t : ℂ} (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6)
    {m y : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (hy : |y| ≤ 3/2) (ell : ℕ) :
    ‖finiteDensity c d j t * complexDirectFactor m y ell t‖ ≤ (10:ℝ)^53 := by
  rw [norm_mul]
  calc
    _ ≤ (1000*Real.exp (100*Real.pi/6))*Real.exp (Real.pi*(100/6+13/8)) :=
      mul_le_mul (finiteDensity_disk_bound c d hw hj ht)
        (complexDirectFactor_disk_bound hj ht hm0 hm1 hy ell) (norm_nonneg _) (by positivity)
    _ ≤ 5000*Real.exp 111 := by
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul (by norm_num) _ (Real.exp_pos _).le (by norm_num)
      apply Real.exp_le_exp.mpr
      have hp := Real.pi_lt_d4
      linarith
    _ ≤ _ := numerical_moment_bound.le

lemma transformedIntegrand_disk_bound (c d : ℕ → ℝ)
    (hw : ∑ n ∈ Finset.range 101, (|c n|+|d n|) ≤ 3)
    {j : ℕ} (hj : j < 6) {t : ℂ} (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6)
    {m y : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (hy : |y| ≤ 3/2) (ell : ℕ) :
    ‖finiteDensity c d j t * complexTransformedFactor m y ell t‖ ≤ (10:ℝ)^53 := by
  rw [norm_mul]
  calc
    _ ≤ (1000*Real.exp (100*Real.pi/6))*(5*Real.exp (Real.pi*(87/5))) :=
      mul_le_mul (finiteDensity_disk_bound c d hw hj ht)
        (complexTransformedFactor_disk_bound hj ht hm0 hm1 hy ell) (norm_nonneg _) (by positivity)
    _ = 5000*Real.exp ((100*Real.pi/6)+Real.pi*(87/5)) := by rw [Real.exp_add]; ring
    _ ≤ 5000*Real.exp 111 := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hp := Real.pi_lt_d4
      linarith
    _ ≤ _ := numerical_moment_bound.le

end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar

noncomputable def sinTable : ℕ → ℝ
  | 0 => 0 | 1 => 1/2 | 2 => b | 3 => 1 | 4 => b | 5 => 1/2
  | 6 => 0 | 7 => -1/2 | 8 => -b | 9 => -1 | 10 => -b | 11 => -1/2
  | _ => 0
noncomputable def cosTable : ℕ → ℝ
  | 0 => 1 | 1 => b | 2 => 1/2 | 3 => 0 | 4 => -1/2 | 5 => -b
  | 6 => -1 | 7 => -b | 8 => -1/2 | 9 => 0 | 10 => 1/2 | 11 => b
  | _ => 1

lemma trig_table (n : ℕ) (hn : n ≤ 12) :
    Real.sin (Real.pi * n / 6) = sinTable n ∧
    Real.cos (Real.pi * n / 6) = cosTable n := by
  induction n with
  | zero => norm_num [sinTable, cosTable]
  | succ n ih =>
    have hn' : n ≤ 12 := by omega
    obtain ⟨hs, hc⟩ := ih hn'
    rw [show Real.pi * (n+1 : ℕ) / 6 = Real.pi * n / 6 + Real.pi / 6 by push_cast; ring]
    rw [Real.sin_add, Real.cos_add, hs, hc, Real.sin_pi_div_six, Real.cos_pi_div_six]
    change sinTable n * b + cosTable n * (1/2) = sinTable (n+1) ∧
      cosTable n * b - sinTable n * (1/2) = cosTable (n+1)
    have hn11 : n ≤ 11 := by omega
    interval_cases n <;> norm_num [sinTable, cosTable] <;> constructor <;> nlinarith [b_sq]

lemma squared_sine_to_cos (x : ℝ) : (2 * Real.sin x)^2 = 2 - 2*Real.cos (2*x) := by
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma divided_cos_to_double (x : ℝ) :
    Real.cos x / Real.sin x = Real.sin (2*x) / (1 - Real.cos (2*x)) := by
  by_cases hs : Real.sin x = 0
  · simp [Real.sin_two_mul, hs]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have he : 1 - (2 * Real.cos x ^ 2 - 1) = 2 * Real.sin x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [he]
  field_simp

lemma Q_as_table (n : ℕ) : Q n =
    (Real.pi/6)^2 * ∏ a ∈ residues.erase (n % 12),
      (2 - 2*(cosTable (n%12)*cosTable a + sinTable (n%12)*sinTable a)) := by
  unfold Q
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  rw [squared_sine_to_cos,
    show 2 * (Real.pi * (((n%12 : ℕ):ℝ)-a)/12) =
      Real.pi*(n%12 : ℕ)/6 - Real.pi*a/6 by ring, Real.cos_sub]
  rw [(trig_table (n%12) (by omega)).1, (trig_table (n%12) (by omega)).2,
    (trig_table a (by have := residue_lt (Finset.mem_erase.mp ha).2; omega)).1,
    (trig_table a (by have := residue_lt (Finset.mem_erase.mp ha).2; omega)).2]


lemma D_as_table (n : ℕ) : D n = (Real.pi/6) *
    ∑ a ∈ residues.erase (n%12),
      (sinTable (n%12)*cosTable a - cosTable (n%12)*sinTable a) /
        (1 - (cosTable (n%12)*cosTable a + sinTable (n%12)*sinTable a)) := by
  unfold D
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [divided_cos_to_double,
    show 2 * (Real.pi * (((n%12 : ℕ):ℝ)-a)/12) =
      Real.pi*(n%12 : ℕ)/6 - Real.pi*a/6 by ring, Real.sin_sub, Real.cos_sub]
  rw [(trig_table (n%12) (by omega)).1, (trig_table (n%12) (by omega)).2,
    (trig_table a (by have := residue_lt (Finset.mem_erase.mp ha).2; omega)).1,
    (trig_table a (by have := residue_lt (Finset.mem_erase.mp ha).2; omega)).2]

lemma b_lt_one : b < 1 := by nlinarith [b_sq, b_pos]
lemma b_pow_even (n : ℕ) : b^(2*n) = (3/4 : ℝ)^n := by rw [pow_mul, b_sq]
lemma b_pow_odd (n : ℕ) : b^(2*n+1) = (3/4 : ℝ)^n * b := by rw [pow_add, b_pow_even]; simp
lemma b_pow_3 : b^3 = (3/4 : ℝ)^1 * b := b_pow_odd 1
lemma b_pow_4 : b^4 = (3/4 : ℝ)^2 := b_pow_even 2
lemma b_pow_5 : b^5 = (3/4 : ℝ)^2 * b := b_pow_odd 2
lemma b_pow_6 : b^6 = (3/4 : ℝ)^3 := b_pow_even 3
lemma b_pow_7 : b^7 = (3/4 : ℝ)^3 * b := b_pow_odd 3
lemma b_pow_8 : b^8 = (3/4 : ℝ)^4 := b_pow_even 4
lemma b_pow_9 : b^9 = (3/4 : ℝ)^4 * b := b_pow_odd 4
lemma b_pow_10 : b^10 = (3/4 : ℝ)^5 := b_pow_even 5

lemma Q_0 : Q 0 = Real.pi^2/3 := by
  rw [Q_as_table, show 0 % 12 = 0 from rfl,
    show residues.erase 0 = {1, 3, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  ring

lemma Q_1 : Q 1 = (2*Real.pi^2/3)*(2-2*b) := by
  rw [Q_as_table, show 1 % 12 = 1 from rfl,
    show residues.erase 1 = {0, 3, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq, b_pow_3]
  ring

lemma Q_3 : Q 3 = (2*Real.pi^2/3)*(2-2*b) := by
  rw [Q_as_table, show 3 % 12 = 3 from rfl,
    show residues.erase 3 = {0, 1, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf

lemma Q_4 : Q 4 = Real.pi^2/3 := by
  rw [Q_as_table, show 4 % 12 = 4 from rfl,
    show residues.erase 4 = {0, 1, 3, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  ring

lemma Q_7 : Q 7 = (2*Real.pi^2/3)*(2+2*b) := by
  rw [Q_as_table, show 7 % 12 = 7 from rfl,
    show residues.erase 7 = {0, 1, 3, 4, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq, b_pow_3]
  ring

lemma Q_9 : Q 9 = (2*Real.pi^2/3)*(2+2*b) := by
  rw [Q_as_table, show 9 % 12 = 9 from rfl,
    show residues.erase 9 = {0, 1, 3, 4, 7} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf

lemma one_sub_b_ne : 1 - b ≠ 0 := by linarith [b_lt_one]
lemma one_add_b_ne : 1 + b ≠ 0 := by linarith [b_pos]

lemma D_0 : D 0 = -7 * Real.pi * b / 9 := by
  rw [D_as_table, show 0 % 12 = 0 from rfl,
    show residues.erase 0 = {1, 3, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_pow_3]
  ring

lemma D_1 : D 1 = Real.pi * (3+2*b) / 18 := by
  rw [D_as_table, show 1 % 12 = 1 from rfl,
    show residues.erase 1 = {0, 3, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_sq]
  ring

lemma D_3 : D 3 = -Real.pi * (3+2*b) / 18 := by
  rw [D_as_table, show 3 % 12 = 3 from rfl,
    show residues.erase 3 = {0, 1, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_sq]
  ring

lemma D_4 : D 4 = 7 * Real.pi * b / 9 := by
  rw [D_as_table, show 4 % 12 = 4 from rfl,
    show residues.erase 4 = {0, 1, 3, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_pow_3]
  ring

lemma D_7 : D 7 = -Real.pi * (3-2*b) / 18 := by
  rw [D_as_table, show 7 % 12 = 7 from rfl,
    show residues.erase 7 = {0, 1, 3, 4, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_sq]
  ring

lemma D_9 : D 9 = Real.pi * (3-2*b) / 18 := by
  rw [D_as_table, show 9 % 12 = 9 from rfl,
    show residues.erase 9 = {0, 1, 3, 4, 7} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_sq]
  ring

lemma b_lt_thirteen_fifteenths : b < 13/15 := by nlinarith [b_sq, b_pos]
lemma pi_lower : (157/50 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
lemma pi_upper : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]

lemma Q_small_lower : (7/4 : ℝ) < (2*Real.pi^2/3)*(2-2*b) := by
  have hpi2 : (157/50 : ℝ)^2 < Real.pi^2 := by nlinarith [pi_lower, Real.pi_pos]
  have hf : (4/15 : ℝ) < 2-2*b := by linarith [b_lt_thirteen_fifteenths]
  have hx : (2*(157/50 : ℝ)^2/3)*(4/15) < (2*Real.pi^2/3)*(2-2*b) := by
    gcongr
  norm_num at hx
  linarith


theorem Q_lower (n : ℕ) (hn : n%12 ∈ residues) : (7/4 : ℝ) < Q n := by
  rw [← Q_mod]
  have hb := b_pos
  have hp := Real.pi_pos
  have hp2 : (157/50 : ℝ)^2 < Real.pi^2 := by nlinarith [pi_lower]
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hn | hn | hn | hn | hn | hn <;>
    rw [hn] <;> first | rw [Q_0] | rw [Q_1] | rw [Q_3] | rw [Q_4] | rw [Q_7] | rw [Q_9]
  · nlinarith
  · exact Q_small_lower
  · exact Q_small_lower
  · nlinarith
  · nlinarith [mul_pos (sq_pos_of_pos hp) hb]
  · nlinarith [mul_pos (sq_pos_of_pos hp) hb]


theorem D_abs_bound (n : ℕ) (hn : n%12 ∈ residues) : |D n| < 53/25 := by
  have hpbpos : 0 < Real.pi*b := mul_pos Real.pi_pos b_pos
  have hpb : Real.pi*b < (22/7 : ℝ)*(13/15) := by
    gcongr
    · exact le_of_lt b_pos
    · exact pi_upper
    · exact b_lt_thirteen_fifteenths
  have hp := Real.pi_pos
  have hpu := pi_upper
  rw [← D_mod]
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hn | hn | hn | hn | hn | hn <;>
    rw [hn] <;> first | rw [D_0] | rw [D_1] | rw [D_3] | rw [D_4] | rw [D_7] | rw [D_9]
  all_goals apply abs_lt.mpr; constructor <;> nlinarith

end SharpPlanar

end OAI

namespace OAI

/-!
# Gaussian cardinal interpolation

The folded spectral representation gives the cardinal values and derivatives.
Gaussian damping then extends the radial cardinal functions to Schwartz functions.
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory



open MeasureTheory
open scoped ComplexConjugate

namespace SharpPlanar

lemma weighted_exp_integral (c : ℂ) (hc : c ≠ 0) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, ((T : ℂ)-t)*Complex.exp (c*t)) =
      (Complex.exp (c*T)-1-c*T)/c^2 := by
  let F : ℝ → ℂ := fun t => (((T : ℂ)-t)*Complex.exp (c*t))/c +
      Complex.exp (c*t)/c^2
  have hd (t : ℝ) : HasDerivAt F (((T : ℂ)-t)*Complex.exp (c*t)) t := by
    have he : HasDerivAt (fun t : ℝ => Complex.exp (c*t))
        (Complex.exp (c*t)*c) t := by
      convert (((hasDerivAt_id (t : ℂ)).const_mul c).comp_ofReal).cexp using 1 <;> simp
    have ht : HasDerivAt (fun t : ℝ => (T : ℂ)-t) (-1) t := by
      convert ((hasDerivAt_id (t : ℂ)).const_sub (T : ℂ)).comp_ofReal using 1; simp
    convert ((ht.mul he).div_const c).add (he.div_const (c^2)) using 1
    all_goals first | rfl | (field_simp [hc]; ring)
  have hi : IntervalIntegrable (fun t : ℝ => ((T : ℂ)-t)*Complex.exp (c*t)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [F, Complex.ofReal_zero, sub_self, zero_mul, mul_zero, Complex.exp_zero,
    sub_zero, zero_div]
  field_simp
  ring

lemma exponential_division_one (U T : ℝ) (hu : U ≠ 0) :
    (Complex.exp (Complex.I*Real.pi*T*U)-1)/(U : ℂ) =
      Complex.I*Real.pi * ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I*Real.pi*t*U) := by
  have hc : Complex.I*(Real.pi : ℂ)*(U : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast hu)
  have he : (fun t : ℝ => Complex.exp (Complex.I*Real.pi*t*U)) =
      (fun t : ℝ => Complex.exp ((Complex.I*Real.pi*(U : ℂ))*t)) := by
    funext t; congr 1; ring
  rw [he, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

lemma exponential_division_two (U T : ℝ) (hu : U ≠ 0) :
    (Complex.exp (Complex.I*Real.pi*T*U)-1-Complex.I*Real.pi*T*U)/(U : ℂ)^2 =
      -(Real.pi : ℂ)^2 * ∫ t in (0 : ℝ)..T,
        ((T : ℂ)-t)*Complex.exp (Complex.I*Real.pi*t*U) := by
  have hc : Complex.I*(Real.pi : ℂ)*(U : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast hu)
  have he : (fun t : ℝ => ((T : ℂ)-t)*Complex.exp (Complex.I*Real.pi*t*U)) =
      (fun t : ℝ => ((T : ℂ)-t)*Complex.exp ((Complex.I*Real.pi*(U : ℂ))*t)) := by
    funext t; congr 2; ring
  rw [he, weighted_exp_integral _ hc]
  have hh : Complex.I*Real.pi*(U : ℂ)*T = Complex.I*Real.pi*T*U := by ring
  rw [hh]
  field_simp
  simp [Complex.I_sq]
  ring

end SharpPlanar

namespace SharpPlanar

lemma triangular_piece_integrals (N : ℕ) (a : ℕ → ℝ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ l, Continuous (f l)) :
    (∑ j ∈ Finset.range N, ∫ t in a j..a (j+1),
      ∑ l ∈ Finset.Icc (j+1) N, f l t) =
      ∑ l ∈ Finset.Icc 1 N, ∫ t in a 0..a l, f l t := by
  have ht (j : ℕ) : (∫ t in a j..a (j+1),
      ∑ l ∈ Finset.Icc (j+1) N, f l t) =
      ∑ l ∈ Finset.Icc (j+1) N, ∫ t in a j..a (j+1), f l t := by
    exact intervalIntegral.integral_finsetSum fun l _ => (hf l).intervalIntegrable _ _
  simp_rw [ht]
  have hswap := Finset.sum_Ico_Ico_comm' 0 (N+1)
    (fun j l => ∫ t in a j..a (j+1), f l t)
  have hi (j : ℕ) : Finset.Ico (j+1) (N+1) = Finset.Icc (j+1) N := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  simp only [Nat.Ico_zero_eq_range, hi] at hswap
  have hleft : (∑ j ∈ Finset.range (N+1),
      ∑ l ∈ Finset.Icc (j+1) N, ∫ t in a j..a (j+1), f l t) =
      ∑ j ∈ Finset.range N,
        ∑ l ∈ Finset.Icc (j+1) N, ∫ t in a j..a (j+1), f l t := by
    rw [Finset.sum_range_succ]
    simp
  rw [hleft] at hswap
  rw [hswap]
  have hadj (l : ℕ) : (∑ j ∈ Finset.range l, ∫ t in a j..a (j+1), f l t) =
      ∫ t in a 0..a l, f l t := by
    exact intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => (hf l).intervalIntegrable _ _)
  simp_rw [hadj]
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro l hl hn
    have : l = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range, not_and, not_le] at *
      omega
    simp [this]

noncomputable def foldedU (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
    u n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

noncomputable def foldedV (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
    v n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

lemma u_integrand (n j : ℕ) (s t : ℝ) :
    u n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s) =
    ∑ l ∈ Finset.Icc (j+1) 6,
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (-(Real.pi:ℂ)^2*((l:ℂ)/6-t)*
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n))) := by
  unfold u
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have he : Complex.exp (-Complex.I*Real.pi*(t:ℂ)*n) *
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*s) =
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  push_cast
  rw [show Complex.I*Real.pi*(l:ℂ)/6*n = Complex.I*Real.pi*((l:ℂ)/6)*n by ring]
  calc
    _ = 2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℂ)/6)*n)*
      (-(Real.pi:ℂ)^2*((l:ℂ)/6-t)*
        (Complex.exp (-Complex.I*Real.pi*(t:ℂ)*n)*
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s))) := by ring
    _ = _ := by rw [he]

lemma v_integrand (n j : ℕ) (s t : ℝ) :
    v n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s) =
    ∑ l ∈ Finset.Icc (j+1) 6,
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (Complex.I*Real.pi*Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n))) := by
  unfold v
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have he : Complex.exp (-Complex.I*Real.pi*(t:ℂ)*n) *
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*s) =
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  push_cast
  rw [show Complex.I*Real.pi*(l:ℂ)/6*n = Complex.I*Real.pi*((l:ℂ)/6)*n by ring]
  calc
    _ = 2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℂ)/6)*n)*
      (Complex.I*Real.pi*
        (Complex.exp (-Complex.I*Real.pi*(t:ℂ)*n)*
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s))) := by ring
    _ = _ := by rw [he]

end SharpPlanar

namespace SharpPlanar

lemma P_as_table (s : ℝ) : P s =
    ∏ a ∈ residues,
      (2 - 2*(Real.cos (Real.pi*s/6)*cosTable a + Real.sin (Real.pi*s/6)*sinTable a)) := by
  unfold P
  apply Finset.prod_congr rfl
  intro a ha
  rw [squared_sine_to_cos,
    show 2*(Real.pi*(s-a)/12) = Real.pi*s/6-Real.pi*a/6 by ring, Real.cos_sub]
  rw [(trig_table a (by have := residue_lt ha; omega)).1,
    (trig_table a (by have := residue_lt ha; omega)).2]

lemma polynomial_reduce (c d : ℝ) (hcd : c^2+d^2=1) :
    (2-2*c)*(2-2*(c*b+d/2))*(2-2*d)*(2+c-2*b*d)*(2+2*(c*b+d/2))*(2+2*d) =
      (4*(c/2+b*d)^2-3)^2*(1-2*(c/2+b*d))^2 := by
  have hd2 : d^2 = 1-c^2 := by linarith
  have hd3 : d^3 = (1-c^2)*d := by rw [pow_succ, hd2]
  have hd4 : d^4 = (1-c^2)^2 := by rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, hd2]
  have hd5 : d^5 = (1-c^2)^2*d := by rw [pow_succ, hd4]
  have hd6 : d^6 = (1-c^2)^3 := by rw [show (6 : ℕ) = 2*3 by norm_num, pow_mul, hd2]
  ring_nf
  simp only [b_sq, b_pow_3, b_pow_4, b_pow_5, b_pow_6, hd2, hd3, hd4, hd5, hd6]
  ring

lemma P_cos_factor (s : ℝ) : P s =
    (4*Real.cos (Real.pi*(s-2)/6)^2-3)^2 *
      (1-2*Real.cos (Real.pi*(s-2)/6))^2 := by
  rw [P_as_table]
  norm_num [residues, cosTable, sinTable]
  rw [show Real.pi*(s-2)/6=Real.pi*s/6-Real.pi/3 by ring,
    Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  change _ = (4*(Real.cos (Real.pi*s/6)*(1/2)+Real.sin (Real.pi*s/6)*b)^2-3)^2 *
    (1-2*(Real.cos (Real.pi*s/6)*(1/2)+Real.sin (Real.pi*s/6)*b))^2
  convert polynomial_reduce (Real.cos (Real.pi*s/6)) (Real.sin (Real.pi*s/6))
    (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi*s/6)]) using 1 <;> ring

end SharpPlanar

namespace SharpPlanar

lemma phase_nat (j : ℕ) (s : ℝ) :
    Complex.exp (Complex.I * Real.pi * ((j : ℝ)/6 : ℝ) * s) =
      ((Real.cos (Real.pi*s/6) : ℂ) + Real.sin (Real.pi*s/6)*Complex.I)^j := by
  rw [show Complex.I * Real.pi * ((j : ℝ)/6 : ℝ) * s =
      (j : ℂ) * ((Real.pi*s/6 : ℝ) * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_ofReal_mul_I]

lemma polynomial_fourier_algebra (c d : ℝ) (hcd : c^2+d^2=1) :
    (∏ a ∈ residues, (2-2*(c*cosTable a+d*sinTable a))) =
    (Pcoeff 0 + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
      2*Pcoeff j*((c : ℂ)+(d : ℂ)*Complex.I)^j).re := by
  have hd2 : d^2 = 1-c^2 := by linarith
  have hd3 : d^3 = (1-c^2)*d := by rw [pow_succ, hd2]
  have hd4 : d^4 = (1-c^2)^2 := by rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, hd2]
  have hd5 : d^5 = (1-c^2)^2*d := by rw [pow_succ, hd4]
  have hd6 : d^6 = (1-c^2)^3 := by rw [show (6 : ℕ) = 2*3 by norm_num, pow_mul, hd2]
  norm_num [residues, cosTable, sinTable, Finset.sum_Icc_succ_top, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring_nf
  simp only [b_sq, b_pow_3, hd2, hd3, hd4, hd5, hd6]
  ring


theorem P_fourier (s : ℝ) :
    P s = (Pcoeff 0 + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
      2*Pcoeff j*Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s)).re := by
  simp_rw [phase_nat]
  rw [P_as_table]
  exact polynomial_fourier_algebra _ _ (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi*s/6)])

end SharpPlanar

namespace SharpPlanar

noncomputable def Pmoment (ell : ℕ) (s : ℝ) : ℝ :=
  (Pcoeff 0 * (0 : ℂ)^ell + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
    2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell *
      Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s)).re

lemma Pmoment_zero (s : ℝ) : Pmoment 0 s = P s := by
  rw [P_fourier]
  simp [Pmoment]

lemma Pmoment_hasDerivAt (ell : ℕ) (s : ℝ) :
    HasDerivAt (Pmoment ell) (Pmoment (ell+1) s) s := by
  have hh (j : ℕ) : HasDerivAt (fun s : ℝ =>
      2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell *
        Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s))
      (2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^(ell+1) *
        Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s)) s := by
    have he := (((hasDerivAt_id (s : ℂ)).const_mul
      (Complex.I*Real.pi*((j : ℝ)/6 : ℝ))).comp_ofReal).cexp.const_mul
        (2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell)
    convert he using 1 <;> first | rfl | (simp only [mul_one, pow_succ, id_eq]; ring)
  have hd := ((hasDerivAt_const s (Pcoeff 0*(0 : ℂ)^ell)).add
    (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.Icc (1 : ℕ) 6) => hh j)))
  have hdr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  convert hdr using 1 <;> first | rfl | simp [Pmoment]

lemma trig_nat_mod12 (n : ℕ) :
    Real.sin (Real.pi*n/6) = sinTable (n%12) ∧
    Real.cos (Real.pi*n/6) = cosTable (n%12) := by
  have hn : (n : ℝ) = (n%12 : ℕ) + 12*(n/12 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n 12).symm
  have ha : Real.pi*n/6 = Real.pi*(n%12 : ℕ)/6 + (n/12 : ℕ)*(2*Real.pi) := by
    conv_lhs => rw [hn]
    ring
  rw [ha, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  exact trig_table (n%12) (by omega)

lemma Pmoment_mod (ell n : ℕ) : Pmoment ell n = Pmoment ell (n%12 : ℕ) := by
  unfold Pmoment
  simp only [phase_nat]
  rw [(trig_nat_mod12 n).1, (trig_nat_mod12 n).2,
    (trig_table (n%12) (by omega)).1, (trig_table (n%12) (by omega)).2]


lemma phase_node (j n : ℕ) :
    Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*(n : ℝ)) =
      (cosTable ((j*n)%12) : ℂ) + sinTable ((j*n)%12)*Complex.I := by
  rw [show Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*(n : ℝ) =
      ((Real.pi*(j*n : ℕ)/6 : ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, (trig_nat_mod12 (j*n)).1, (trig_nat_mod12 (j*n)).2]

lemma Pmoment_node_formula (ell n : ℕ) :
    Pmoment ell n =
      (Pcoeff 0*(0 : ℂ)^ell + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
        2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell *
          ((cosTable ((j*n)%12) : ℂ) + sinTable ((j*n)%12)*Complex.I)).re := by
  unfold Pmoment
  simp_rw [phase_node]

lemma Pmoment_node_0 :
    Pmoment 0 (0 : ℕ) = 0 ∧ Pmoment 1 (0 : ℕ) = 0 ∧
      Pmoment 2 (0 : ℕ) = 2*Q 0 ∧ Pmoment 3 (0 : ℕ) = 6*Q 0*D 0 := by
  rw [Q_0, D_0, Pmoment_node_formula 0 0, Pmoment_node_formula 1 0,
    Pmoment_node_formula 2 0, Pmoment_node_formula 3 0]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf

lemma Pmoment_node_1 :
    Pmoment 0 (1 : ℕ) = 0 ∧ Pmoment 1 (1 : ℕ) = 0 ∧
      Pmoment 2 (1 : ℕ) = 2*Q 1 ∧ Pmoment 3 (1 : ℕ) = 6*Q 1*D 1 := by
  rw [Q_1, D_1, Pmoment_node_formula 0 1, Pmoment_node_formula 1 1,
    Pmoment_node_formula 2 1, Pmoment_node_formula 3 1]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf
  all_goals simp only [b_sq]
  all_goals first | trivial | ring

lemma Pmoment_node_3 :
    Pmoment 0 (3 : ℕ) = 0 ∧ Pmoment 1 (3 : ℕ) = 0 ∧
      Pmoment 2 (3 : ℕ) = 2*Q 3 ∧ Pmoment 3 (3 : ℕ) = 6*Q 3*D 3 := by
  rw [Q_3, D_3, Pmoment_node_formula 0 3, Pmoment_node_formula 1 3,
    Pmoment_node_formula 2 3, Pmoment_node_formula 3 3]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf
  all_goals simp only [b_sq]
  all_goals first | trivial | ring

lemma Pmoment_node_4 :
    Pmoment 0 (4 : ℕ) = 0 ∧ Pmoment 1 (4 : ℕ) = 0 ∧
      Pmoment 2 (4 : ℕ) = 2*Q 4 ∧ Pmoment 3 (4 : ℕ) = 6*Q 4*D 4 := by
  rw [Q_4, D_4, Pmoment_node_formula 0 4, Pmoment_node_formula 1 4,
    Pmoment_node_formula 2 4, Pmoment_node_formula 3 4]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf
  all_goals simp only [b_sq]
  all_goals first | trivial | ring

lemma Pmoment_node_7 :
    Pmoment 0 (7 : ℕ) = 0 ∧ Pmoment 1 (7 : ℕ) = 0 ∧
      Pmoment 2 (7 : ℕ) = 2*Q 7 ∧ Pmoment 3 (7 : ℕ) = 6*Q 7*D 7 := by
  rw [Q_7, D_7, Pmoment_node_formula 0 7, Pmoment_node_formula 1 7,
    Pmoment_node_formula 2 7, Pmoment_node_formula 3 7]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf
  all_goals simp only [b_sq]
  all_goals first | trivial | ring

lemma Pmoment_node_9 :
    Pmoment 0 (9 : ℕ) = 0 ∧ Pmoment 1 (9 : ℕ) = 0 ∧
      Pmoment 2 (9 : ℕ) = 2*Q 9 ∧ Pmoment 3 (9 : ℕ) = 6*Q 9*D 9 := by
  rw [Q_9, D_9, Pmoment_node_formula 0 9, Pmoment_node_formula 1 9,
    Pmoment_node_formula 2 9, Pmoment_node_formula 3 9]
  norm_num [Finset.sum_Icc_succ_top, cosTable, sinTable, Pcoeff,
    pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals repeat' constructor
  all_goals try ring_nf
  all_goals simp only [b_sq]
  all_goals first | trivial | ring


theorem Pmoment_node_data (n : ℕ) (hn : n%12 ∈ residues) :
    Pmoment 0 n = 0 ∧ Pmoment 1 n = 0 ∧
      Pmoment 2 n = 2*Q n ∧ Pmoment 3 n = 6*Q n*D n := by
  rw [Pmoment_mod 0 n, Pmoment_mod 1 n, Pmoment_mod 2 n, Pmoment_mod 3 n,
    ← Q_mod n, ← D_mod n]
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hn | hn | hn | hn | hn | hn <;> rw [hn]
  · exact Pmoment_node_0
  · exact Pmoment_node_1
  · exact Pmoment_node_3
  · exact Pmoment_node_4
  · exact Pmoment_node_7
  · exact Pmoment_node_9

end SharpPlanar

namespace SharpPlanar

lemma foldedU_unfold (n : ℕ) (s : ℝ) : foldedU n s =
    (∑ l ∈ Finset.Icc (1 : ℕ) 6, ∫ t in (0 : ℝ)..((l : ℝ)/6),
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (-(Real.pi:ℂ)^2*((l:ℂ)/6-t)*
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n)))).re := by
  unfold foldedU
  simp_rw [u_integrand]
  congr 1
  convert triangular_piece_integrals 6 (fun j => (j : ℝ)/6)
    (fun l t => 2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (-(Real.pi:ℂ)^2*((l:ℂ)/6-t)*
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n)))) (fun l => by fun_prop) using 1 <;>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div]

lemma foldedV_unfold (n : ℕ) (s : ℝ) : foldedV n s =
    (∑ l ∈ Finset.Icc (1 : ℕ) 6, ∫ t in (0 : ℝ)..((l : ℝ)/6),
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (Complex.I*Real.pi*Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n)))).re := by
  unfold foldedV
  simp_rw [v_integrand]
  congr 1
  convert triangular_piece_integrals 6 (fun j => (j : ℝ)/6)
    (fun l t => 2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        (Complex.I*Real.pi*Complex.exp (Complex.I*Real.pi*(t:ℂ)*(s-n))))
      (fun l => by fun_prop) using 1 <;>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div]

lemma foldedU_divided (n : ℕ) (s : ℝ) (hs : s ≠ n) : foldedU n s =
    (∑ l ∈ Finset.Icc (1 : ℕ) 6,
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        ((Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))-1-
          Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))/(s-n : ℝ)^2)).re := by
  rw [foldedU_unfold]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have he := exponential_division_two (s-n) (l/6) (sub_ne_zero.mpr hs)
  push_cast at he ⊢
  rw [he]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

lemma foldedV_divided (n : ℕ) (s : ℝ) (hs : s ≠ n) : foldedV n s =
    (∑ l ∈ Finset.Icc (1 : ℕ) 6,
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        ((Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))-1)/(s-n : ℝ))).re := by
  rw [foldedV_unfold]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have he := exponential_division_one (s-n) (l/6) (sub_ne_zero.mpr hs)
  push_cast at he ⊢
  rw [he, intervalIntegral.integral_const_mul]


lemma exp_phase_split (T s v : ℝ) :
    Complex.exp (Complex.I*Real.pi*T*v)*
      Complex.exp (Complex.I*Real.pi*T*(s-v)) =
        Complex.exp (Complex.I*Real.pi*T*s) := by
  rw [← Complex.exp_add]
  congr 1
  ring

lemma foldedU_quotient (n : ℕ) (s : ℝ) (hs : s ≠ n) :
    foldedU n s = (P s-P n-Pmoment 1 n*(s-n))/(s-n)^2 := by
  rw [foldedU_divided n s hs]
  have ht (l : ℕ) :
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        ((Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))-1-
          Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))/(s-n : ℝ)^2) =
      (2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*s)-
        2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)-
        (2*Pcoeff l*(Complex.I*Real.pi*((l:ℝ)/6:ℝ))*
          Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n))*(s-n : ℝ))/(s-n : ℝ)^2 := by
    rw [← mul_div_assoc]
    congr 1
    have he := exp_phase_split ((l:ℝ)/6) s n
    push_cast at he ⊢
    calc
      _ = 2*Pcoeff l*(Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*n)*
          Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*(s-n)))-
          2*Pcoeff l*Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*n)-
          (2*Pcoeff l*(Complex.I*Real.pi*(l/6 : ℝ))*
            Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*n))*(s-n : ℝ) := by push_cast; ring
      _ = _ := by push_cast; rw [he]
  simp_rw [ht]
  rw [← Finset.sum_div]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [P_fourier s, P_fourier n]
  simp [Pmoment, Complex.mul_re]

lemma foldedV_quotient (n : ℕ) (s : ℝ) (hs : s ≠ n) :
    foldedV n s = (P s-P n)/(s-n) := by
  rw [foldedV_divided n s hs]
  have ht (l : ℕ) :
      2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n)*
        ((Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*(s-n))-1)/(s-n : ℝ)) =
      (2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*s)-
        2*Pcoeff l*Complex.exp (Complex.I*Real.pi*((l:ℝ)/6:ℝ)*n))/(s-n : ℝ) := by
    rw [← mul_div_assoc]
    congr 1
    have he := exp_phase_split ((l:ℝ)/6) s n
    push_cast at he ⊢
    calc
      _ = 2*Pcoeff l*(Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*n)*
          Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*(s-n)))-
          2*Pcoeff l*Complex.exp (Complex.I*Real.pi*(l/6 : ℝ)*n) := by push_cast; ring
      _ = _ := by push_cast; rw [he]
  simp_rw [ht]
  rw [← Finset.sum_div, Complex.div_ofReal_re]
  congr 1
  rw [Finset.sum_sub_distrib, P_fourier s, P_fourier n]
  simp [Complex.mul_re]

lemma folded_basis_quotients (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) (hs : s ≠ n) :
    foldedU n s = P s/(s-n)^2 ∧ foldedV n s = P s/(s-n) := by
  obtain ⟨h0,h1,-,-⟩ := Pmoment_node_data n hn
  rw [Pmoment_zero] at h0
  rw [foldedU_quotient n s hs, foldedV_quotient n s hs, h0, h1]
  simp

end SharpPlanar




open Set Filter MeasureTheory
namespace SharpPlanar
noncomputable def spectral (μ : Measure ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t, Complex.exp (((Real.pi*t*s : ℝ) : ℂ)*Complex.I) * f t ∂μ

lemma integrable_moment_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc a b)) (n : ℕ) :
    Integrable (fun t => ‖t‖^n * ‖f t‖) (volume.restrict (Icc a b)) := by
  have hc : ContinuousOn (fun t : ℝ => ‖t‖^n) (Icc a b) := by fun_prop
  exact IntegrableOn.continuousOn_mul hc hf.norm isCompact_Icc
end SharpPlanar

namespace SharpPlanar

lemma spectral_integrable {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : Integrable f μ) (s : ℝ) :
    Integrable (fun t => Complex.exp (((Real.pi*t*s : ℝ):ℂ)*Complex.I)*f t) μ := by
  refine (hf.norm).mono' ?_ ?_
  · exact (by fun_prop : Continuous (fun t : ℝ =>
        Complex.exp (((Real.pi*t*s : ℝ):ℂ)*Complex.I))).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · filter_upwards with t
    simp [Complex.norm_exp]

lemma spectral_hasDerivAt {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : Integrable f μ) (hm : Integrable (fun t => ‖t‖*‖f t‖) μ) (s : ℝ) :
    HasDerivAt (spectral μ f)
      (spectral μ (fun t => ((Real.pi*t : ℝ):ℂ)*Complex.I*f t) s) s := by
  have hf' : Integrable (fun t => ((Real.pi*t : ℝ):ℂ)*Complex.I*f t) μ := by
    refine (hm.const_mul Real.pi).mono' ?_ ?_
    · exact (((by fun_prop : Continuous (fun t : ℝ =>
          ((Real.pi*t : ℝ):ℂ)*Complex.I))).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · filter_upwards with t
      simp [abs_of_pos Real.pi_pos, mul_assoc]
  have he (t x : ℝ) : HasDerivAt (fun x : ℝ =>
      Complex.exp (((Real.pi*t*x : ℝ):ℂ)*Complex.I)*f t)
      (Complex.exp (((Real.pi*t*x : ℝ):ℂ)*Complex.I)*
        (((Real.pi*t : ℝ):ℂ)*Complex.I*f t)) x := by
    convert ((((hasDerivAt_id x).const_mul (Real.pi*t)).ofReal_comp.mul_const
      Complex.I).cexp.mul_const (f t)) using 1 <;> first | rfl | (simp only [mul_one, id_eq]; ring)
  have hr := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Set.univ) (bound := fun t => Real.pi*(‖t‖*‖f t‖))
    (F := fun x t => Complex.exp (((Real.pi*t*x : ℝ):ℂ)*Complex.I)*f t)
    (F' := fun x t => Complex.exp (((Real.pi*t*x : ℝ):ℂ)*Complex.I)*
      (((Real.pi*t : ℝ):ℂ)*Complex.I*f t))
    (Filter.univ_mem) (Filter.Eventually.of_forall fun x => (spectral_integrable hf x).aestronglyMeasurable)
    (spectral_integrable hf s) (spectral_integrable hf' s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t x _ => by
      simp [Complex.norm_exp, abs_of_pos Real.pi_pos, mul_assoc])
    (hm.const_mul Real.pi) (Filter.Eventually.of_forall fun t x _ => he t x)
  exact hr.2

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

lemma interval_spectral_eq (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    (∫ t in a..b, f t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)) =
      spectral (volume.restrict (Icc a b)) f s := by
  unfold spectral
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  simp only [mul_comm (f t)]
  congr 1
  congr 1
  push_cast
  ring

lemma interval_exponential_hasDerivAt {f : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in a..b,
      f t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s))
      (∫ t in a..b, f t * (Complex.I*Real.pi*(t:ℂ)) *
        Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)) s := by
  have hfi : IntegrableOn f (Icc a b) volume := hf.integrableOn_Icc
  have hder := spectral_hasDerivAt hfi (by
    simpa only [pow_one] using integrable_moment_Icc hfi 1) s
  have hfun : (fun s : ℝ => ∫ t in a..b, f t*Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)) =
      spectral (volume.restrict (Icc a b)) f :=
    funext (interval_spectral_eq f hab)
  rw [hfun]
  convert hder using 1
  rw [interval_spectral_eq _ hab]
  congr 1
  funext t
  push_cast
  ring

noncomputable def basisMoment (sec : Bool) (n ell : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
    (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

lemma basisMoment_zero (sec : Bool) (n : ℕ) : basisMoment sec n 0 =
    if sec then foldedV n else foldedU n := by
  cases sec <;> funext s <;> simp [basisMoment,foldedU,foldedV]

lemma basisMoment_hasDerivAt (sec : Bool) (n ell : ℕ) (s : ℝ) :
    HasDerivAt (basisMoment sec n ell) (basisMoment sec n (ell+1) s) s := by
  have hd (j : ℕ) : HasDerivAt (fun s : ℝ => ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
        Complex.exp (Complex.I*Real.pi*(t:ℂ)*s))
      (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^(ell+1) *
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)) s := by
    convert interval_exponential_hasDerivAt (by linarith : (j:ℝ)/6 ≤ ((j:ℝ)+1)/6)
      (f:=fun t => (if sec then v n j t else u n j t)*(Complex.I*Real.pi*(t:ℂ))^ell)
      (by cases sec <;> apply Continuous.continuousOn <;>
        apply Continuous.mul <;> first | exact continuous_u n j | exact continuous_v n j | fun_prop) s using 1
    congr 1
    funext t
    rw [pow_succ]
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.range 6) => hd j))

lemma basisU_factor (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    (s-n)^2*basisMoment false n 0 s = P s := by
  have hz := (Pmoment_node_data n hn).1
  rw [Pmoment_zero] at hz
  rw [basisMoment_zero]
  simp only [Bool.false_eq_true,ite_false]
  by_cases hs : s = n
  · simp [hs,hz]
  · rw [(folded_basis_quotients n hn s hs).1]
    field_simp

lemma basisV_factor (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    (s-n)*basisMoment true n 0 s = P s := by
  have hz := (Pmoment_node_data n hn).1
  rw [Pmoment_zero] at hz
  rw [basisMoment_zero]
  simp only [ite_true]
  by_cases hs : s = n
  · simp [hs,hz]
  · rw [(folded_basis_quotients n hn s hs).2]
    field_simp


lemma P_hasDerivAt (s : ℝ) : HasDerivAt P (Pmoment 1 s) s := by
  simpa only [show Pmoment 0 = P from funext Pmoment_zero] using Pmoment_hasDerivAt 0 s

lemma basisU_factor_deriv1 (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    2*(s-n)*basisMoment false n 0 s + (s-n)^2*basisMoment false n 1 s = Pmoment 1 s := by
  have hd := (((hasDerivAt_id s).sub_const (n:ℝ)).pow 2).mul
    (basisMoment_hasDerivAt false n 0 s)
  have heq : (fun s : ℝ => (s-n)^2*basisMoment false n 0 s) = P :=
    funext (basisU_factor n hn)
  simp only [Pi.mul_def, Pi.pow_def, id_eq] at hd
  rw [heq] at hd
  convert hd.unique (P_hasDerivAt s) using 1; simp

lemma basisU_factor_deriv2 (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    2*basisMoment false n 0 s + 4*(s-n)*basisMoment false n 1 s +
      (s-n)^2*basisMoment false n 2 s = Pmoment 2 s := by
  have hl := (hasDerivAt_id s).sub_const (n:ℝ)
  have hd := ((hl.const_mul 2).mul (basisMoment_hasDerivAt false n 0 s)).add
    ((hl.pow 2).mul (basisMoment_hasDerivAt false n 1 s))
  have heq : (fun s : ℝ => 2*(s-n)*basisMoment false n 0 s +
      (s-n)^2*basisMoment false n 1 s) = Pmoment 1 := funext (basisU_factor_deriv1 n hn)
  simp only [Pi.mul_def, Pi.pow_def, Pi.add_def, id_eq] at hd
  rw [heq] at hd
  convert hd.unique (Pmoment_hasDerivAt 1 s) using 1; simp; ring

lemma basisU_factor_deriv3 (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    6*basisMoment false n 1 s + 6*(s-n)*basisMoment false n 2 s +
      (s-n)^2*basisMoment false n 3 s = Pmoment 3 s := by
  have hl := (hasDerivAt_id s).sub_const (n:ℝ)
  have hd := (((basisMoment_hasDerivAt false n 0 s).const_mul 2).add
    ((hl.const_mul 4).mul (basisMoment_hasDerivAt false n 1 s))).add
    ((hl.pow 2).mul (basisMoment_hasDerivAt false n 2 s))
  have heq : (fun s : ℝ => 2*basisMoment false n 0 s +
      4*(s-n)*basisMoment false n 1 s+(s-n)^2*basisMoment false n 2 s) = Pmoment 2 :=
    funext (basisU_factor_deriv2 n hn)
  simp only [Pi.mul_def, Pi.pow_def, Pi.add_def, id_eq] at hd
  rw [heq] at hd
  convert hd.unique (Pmoment_hasDerivAt 2 s) using 1; simp; ring

lemma basisV_factor_deriv1 (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    basisMoment true n 0 s + (s-n)*basisMoment true n 1 s = Pmoment 1 s := by
  have hd := ((hasDerivAt_id s).sub_const (n:ℝ)).mul (basisMoment_hasDerivAt true n 0 s)
  have heq : (fun s : ℝ => (s-n)*basisMoment true n 0 s) = P :=
    funext (basisV_factor n hn)
  simp only [Pi.mul_def, id_eq] at hd
  rw [heq] at hd
  convert hd.unique (P_hasDerivAt s) using 1; simp

lemma basisV_factor_deriv2 (n : ℕ) (hn : n%12 ∈ residues) (s : ℝ) :
    2*basisMoment true n 1 s + (s-n)*basisMoment true n 2 s = Pmoment 2 s := by
  have hd := (basisMoment_hasDerivAt true n 0 s).add
    (((hasDerivAt_id s).sub_const (n:ℝ)).mul (basisMoment_hasDerivAt true n 1 s))
  have heq : (fun s : ℝ => basisMoment true n 0 s +
      (s-n)*basisMoment true n 1 s) = Pmoment 1 := funext (basisV_factor_deriv1 n hn)
  simp only [Pi.mul_def, Pi.add_def, id_eq] at hd
  rw [heq] at hd
  convert hd.unique (Pmoment_hasDerivAt 1 s) using 1; simp; ring


theorem basis_diagonal_jets (n : ℕ) (hn : n%12 ∈ residues) :
    basisMoment false n 0 n = Q n ∧ basisMoment false n 1 n = Q n*D n ∧
    basisMoment true n 0 n = 0 ∧ basisMoment true n 1 n = Q n := by
  obtain ⟨h0,h1,h2,h3⟩ := Pmoment_node_data n hn
  have hu0 := basisU_factor_deriv2 n hn n
  have hu1 := basisU_factor_deriv3 n hn n
  have hv0 := basisV_factor_deriv1 n hn n
  have hv1 := basisV_factor_deriv2 n hn n
  simp only [sub_self,zero_mul,zero_pow (by omega : 2 ≠ 0),add_zero] at hu0 hu1 hv0 hv1
  rw [h1] at hv0
  exact ⟨by linarith,by linarith,hv0,by linarith⟩


theorem basis_off_diagonal_jets (n m : ℕ) (hn : n%12 ∈ residues)
    (hm : m%12 ∈ residues) (hnm : m ≠ n) :
    basisMoment false n 0 m = 0 ∧ basisMoment false n 1 m = 0 ∧
    basisMoment true n 0 m = 0 ∧ basisMoment true n 1 m = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := Pmoment_node_data m hm
  rw [Pmoment_zero] at h0
  have hsub : (m:ℝ)-(n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
  have hu0 := basisU_factor n hn m
  have hv0 := basisV_factor n hn m
  rw [h0] at hu0 hv0
  have hu : basisMoment false n 0 m = 0 := (mul_eq_zero.mp hu0).resolve_left (pow_ne_zero 2 hsub)
  have hv : basisMoment true n 0 m = 0 := (mul_eq_zero.mp hv0).resolve_left hsub
  have hu1 := basisU_factor_deriv1 n hn m
  have hv1 := basisV_factor_deriv1 n hn m
  rw [hu,h1,mul_zero,zero_add] at hu1
  rw [hv,h1,zero_add] at hv1
  exact ⟨hu,(mul_eq_zero.mp hu1).resolve_left (pow_ne_zero 2 hsub),
    hv,(mul_eq_zero.mp hv1).resolve_left hsub⟩

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

lemma realSpectral_norm (ell : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    ‖(Complex.I*Real.pi*(t:ℂ))^ell * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)‖ ≤ Real.pi^ell := by
  have he : ‖Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, norm_pow, he, mul_one]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right Real.pi_pos.le ht.2

lemma basisMoment_bound (sec : Bool) (n ell : ℕ) (s : ℝ) :
    |basisMoment sec n ell s| ≤ densityBound * Real.pi^ell := by
  have hj (j : ℕ) (hj : j < 6) :
      ‖∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)‖ ≤ densityBound*Real.pi^ell/6 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
        Complex.exp (Complex.I*Real.pi*(t:ℂ)*s))
      (a:=(j:ℝ)/6) (b:=((j:ℝ)+1)/6) (C:=densityBound*Real.pi^ell) (fun t ht => ?_)
    · convert hh using 1
      rw [show ((j:ℝ)+1)/6-(j:ℝ)/6=1/6 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/6)]
      ring
    · rw [mul_assoc,norm_mul]
      apply mul_le_mul _ (realSpectral_norm ell (piece_interval hj (uIoc_subset_uIcc ht)) s)
        (norm_nonneg _) densityBound_nonneg
      cases sec
      · exact u_bound n j (piece_interval hj (uIoc_subset_uIcc ht))
      · exact v_bound' n j (piece_interval hj (uIoc_subset_uIcc ht))
  unfold basisMoment
  calc
    _ ≤ ‖∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ Finset.range 6, ‖∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
          Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range 6, densityBound*Real.pi^ell/6 := by
      exact Finset.sum_le_sum (fun j hj' => hj j (Finset.mem_range.mp hj'))
    _ = _ := by simp; ring

noncomputable def cardinalSeries (p : CardinalData) (ell : ℕ) (s : ℝ) : ℝ :=
  p.C*Pmoment ell s + p.c₀*basisMoment false 0 ell s + p.d₀*basisMoment true 0 ell s +
    ∑' n : Node, (p.x (n,false)*basisMoment false n.val ell s +
      p.x (n,true)*basisMoment true n.val ell s)

lemma cardinalSeries_summand_bound (p : CardinalData) (ell : ℕ) (s : ℝ) (n : Node) :
    ‖p.x (n,false)*basisMoment false n.val ell s +
      p.x (n,true)*basisMoment true n.val ell s‖ ≤
      (densityBound*Real.pi^ell)*(|p.x (n,false)|+|p.x (n,true)|) := by
  calc
    _ ≤ ‖p.x (n,false)*basisMoment false n.val ell s‖ +
        ‖p.x (n,true)*basisMoment true n.val ell s‖ := norm_add_le _ _
    _ = |p.x (n,false)| * |basisMoment false n.val ell s| +
        |p.x (n,true)| * |basisMoment true n.val ell s| := by simp [norm_mul,Real.norm_eq_abs]
    _ ≤ |p.x (n,false)| * (densityBound*Real.pi^ell)+
        |p.x (n,true)| * (densityBound*Real.pi^ell) := by
      gcongr <;> apply basisMoment_bound
    _ = _ := by ring

lemma cardinalSeries_summable (p : CardinalData) (ell : ℕ) (s : ℝ) :
    Summable (fun n : Node => p.x (n,false)*basisMoment false n.val ell s +
      p.x (n,true)*basisMoment true n.val ell s) :=
  ((X_summable_pairs p.x).mul_left (densityBound*Real.pi^ell)).of_norm_bounded
    (cardinalSeries_summand_bound p ell s)

lemma cardinalSeries_hasDerivAt (p : CardinalData) (ell : ℕ) (s : ℝ) :
    HasDerivAt (cardinalSeries p ell) (cardinalSeries p (ell+1) s) s := by
  have hsum := hasDerivAt_tsum
    ((X_summable_pairs p.x).mul_left (densityBound*Real.pi^(ell+1)))
    (fun n y => ((basisMoment_hasDerivAt false n.val ell y).const_mul (p.x (n,false))).add
      ((basisMoment_hasDerivAt true n.val ell y).const_mul (p.x (n,true))))
    (fun n y => cardinalSeries_summand_bound p (ell+1) y n)
    (cardinalSeries_summable p ell 0) s
  exact ((((Pmoment_hasDerivAt ell s).const_mul p.C).add
    ((basisMoment_hasDerivAt false 0 ell s).const_mul p.c₀)).add
    ((basisMoment_hasDerivAt true 0 ell s).const_mul p.d₀)).add hsum


lemma cardinalSeries_jets (p : CardinalData) (m : Node) :
    cardinalSeries p 0 m.val = Q m.val * p.x (m,false) ∧
    cardinalSeries p 1 m.val = Q m.val * (D m.val*p.x (m,false)+p.x (m,true)) := by
  obtain ⟨hP0,hP1,-,-⟩ := Pmoment_node_data m.val m.property.2
  obtain ⟨hU0,hU1,hV0,hV1⟩ := basis_diagonal_jets m.val m.property.2
  have hm : m.val ≠ 0 := Nat.ne_of_gt m.property.1
  have hz : 0%12 ∈ residues := by norm_num [residues]
  obtain ⟨hc0,hc1,hd0,hd1⟩ := basis_off_diagonal_jets 0 m.val hz m.property.2 hm
  have hother (n : Node) (hn : n ≠ m) :
      basisMoment false n.val 0 m.val = 0 ∧ basisMoment false n.val 1 m.val = 0 ∧
      basisMoment true n.val 0 m.val = 0 ∧ basisMoment true n.val 1 m.val = 0 := by
    apply basis_off_diagonal_jets n.val m.val n.property.2 m.property.2
    intro he
    exact hn (Subtype.ext he.symm)
  have hs0 : (∑' n : Node, (p.x (n,false)*basisMoment false n.val 0 m.val +
      p.x (n,true)*basisMoment true n.val 0 m.val)) = p.x (m,false)*Q m.val := by
    rw [tsum_eq_single m]
    · rw [hU0,hV0]; ring
    · intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := hother n hn
      simp [h0,h2]
  have hs1 : (∑' n : Node, (p.x (n,false)*basisMoment false n.val 1 m.val +
      p.x (n,true)*basisMoment true n.val 1 m.val)) =
      p.x (m,false)*(Q m.val*D m.val)+p.x (m,true)*Q m.val := by
    rw [tsum_eq_single m]
    · rw [hU1,hV1]
    · intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := hother n hn
      simp [h1,h3]
  constructor
  · simp only [cardinalSeries,hP0,hc0,hd0,hs0,mul_zero,zero_add]
    ring
  · simp only [cardinalSeries,hP1,hc1,hd1,hs1,mul_zero,zero_add]
    ring

lemma cardinalSeries_origin_jets (p : CardinalData) :
    cardinalSeries p 0 0 = Q 0 * p.c₀ ∧
    cardinalSeries p 1 0 = Q 0 * (D 0*p.c₀+p.d₀) := by
  have hz : 0%12 ∈ residues := by norm_num [residues]
  obtain ⟨hP0,hP1,-,-⟩ := Pmoment_node_data 0 hz
  obtain ⟨hU0,hU1,hV0,hV1⟩ := basis_diagonal_jets 0 hz
  simp only [Nat.cast_zero] at hP0 hP1 hU0 hU1 hV0 hV1
  have ha (n : Node) :
      basisMoment false n.val 0 0 = 0 ∧ basisMoment false n.val 1 0 = 0 ∧
      basisMoment true n.val 0 0 = 0 ∧ basisMoment true n.val 1 0 = 0 := by
    simpa only [Nat.cast_zero] using basis_off_diagonal_jets n.val 0 n.property.2 hz (Nat.ne_of_lt n.property.1)
  have hs0 : (∑' n : Node, (p.x (n,false)*basisMoment false n.val 0 0 +
      p.x (n,true)*basisMoment true n.val 0 0)) = 0 := by
    convert (tsum_zero : (∑' _ : Node, (0:ℝ)) = 0) using 1
    apply tsum_congr
    intro n
    simp [(ha n).1,(ha n).2.2.1]
  have hs1 : (∑' n : Node, (p.x (n,false)*basisMoment false n.val 1 0 +
      p.x (n,true)*basisMoment true n.val 1 0)) = 0 := by
    convert (tsum_zero : (∑' _ : Node, (0:ℝ)) = 0) using 1
    apply tsum_congr
    intro n
    simp [(ha n).2.1,(ha n).2.2.2]
  constructor
  · simp only [cardinalSeries,hP0,hU0,hV0,hs0,mul_zero,zero_add,add_zero]
    ring
  · simp only [cardinalSeries,hP1,hU1,hV1,hs1,mul_zero,zero_add,add_zero]
    ring

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

lemma interval_integral_tsum_uniform {ι : Type*} [Countable ι]
    {f : ι → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (g : ι → ℝ) (hg : Summable g)
    (hbound : ∀ i t, t ∈ Icc a b → ‖f i t‖ ≤ g i) :
    (∫ t in a..b, ∑' i, f i t) = ∑' i, ∫ t in a..b, f i t := by
  have hi (i : ι) : IntegrableOn (f i) (Icc a b) volume := (hf i).integrableOn_Icc
  have hb (i : ι) : ‖∫ t in Icc a b, ‖f i t‖‖ ≤ |b-a| *g i := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    calc
      _ ≤ g i * |b-a| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => by simpa using hbound i t (uIcc_of_le hab ▸ uIoc_subset_uIcc ht))
      _ = _ := mul_comm _ _
  have hs : Summable (fun i => ∫ t in Icc a b, ‖f i t‖) :=
    (hg.mul_left |b-a|).of_norm_bounded hb
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm

noncomputable def directKernel (ell : ℕ) (s t : ℝ) : ℂ :=
  (Complex.I*Real.pi*(t:ℂ))^ell * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)

lemma continuous_directKernel (ell : ℕ) (s : ℝ) : Continuous (directKernel ell s) := by
  unfold directKernel
  fun_prop

lemma directDensity_tsum (x : X) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, density (positiveData x) j t * directKernel ell s t) =
      ∑' n : Node, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        ((x (n,false):ℂ)*u n.val j t + (x (n,true):ℂ)*v n.val j t) * directKernel ell s t := by
  have he (t : ℝ) : density (positiveData x) j t * directKernel ell s t =
      ∑' n : Node, ((x (n,false):ℂ)*u n.val j t + (x (n,true):ℂ)*v n.val j t) * directKernel ell s t := by
    simp only [density,positiveData,Complex.ofReal_zero,zero_mul,zero_add,tsum_mul_right]
  simp_rw [he]
  apply interval_integral_tsum_uniform (by linarith : (j:ℝ)/6 ≤ ((j:ℝ)+1)/6)
    (fun n => by apply Continuous.continuousOn; apply Continuous.mul
                 · exact (continuous_const.mul (continuous_u n.val j)).add
                     (continuous_const.mul (continuous_v n.val j))
                 · exact continuous_directKernel ell s)
    (fun n : Node => (densityBound*Real.pi^ell)*(|x (n,false)|+|x (n,true)|))
    ((X_summable_pairs x).mul_left (densityBound*Real.pi^ell))
  intro n t ht
  rw [norm_mul]
  have ht' := piece_interval hj (show t ∈ uIcc ((j:ℝ)/6) (((j:ℝ)+1)/6) by
    rwa [uIcc_of_le (by linarith : (j:ℝ)/6 ≤ ((j:ℝ)+1)/6)])
  calc
    _ ≤ (densityBound*(|x (n,false)|+|x (n,true)|))*Real.pi^ell :=
      mul_le_mul (summand_bound x n j ht') (realSpectral_norm ell ht' s)
        (norm_nonneg _) (mul_nonneg densityBound_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = _ := by ring

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

lemma direct_piece_integrable (p : CardinalData) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    IntervalIntegrable (fun t => density p j t * directKernel ell s t) volume
      ((j:ℝ)/6) (((j:ℝ)+1)/6) := by
  exact ((continuousOn_density p j).mul (continuous_directKernel ell s).continuousOn).mono
    (fun _ ht => piece_interval hj ht) |>.intervalIntegrable

lemma basis_piece_integrable (sec : Bool) (n ell j : ℕ) (s : ℝ) :
    IntervalIntegrable (fun t => (if sec then v n j t else u n j t) * directKernel ell s t) volume
      ((j:ℝ)/6) (((j:ℝ)+1)/6) := by
  apply Continuous.intervalIntegrable
  cases sec
  · exact (continuous_u n j).mul (continuous_directKernel ell s)
  · exact (continuous_v n j).mul (continuous_directKernel ell s)

lemma direct_basis_pair (c d : ℝ) (n ell j : ℕ) (s : ℝ) :
    (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      ((c:ℂ)*u n j t+(d:ℂ)*v n j t)*directKernel ell s t) =
    (c:ℂ)*(∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,u n j t*directKernel ell s t) +
    (d:ℂ)*(∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,v n j t*directKernel ell s t) := by
  simp_rw [add_mul,mul_assoc]
  have hU : IntervalIntegrable (fun t => u n j t * directKernel ell s t) volume
      ((j:ℝ)/6) (((j:ℝ)+1)/6) := by simpa using basis_piece_integrable false n ell j s
  have hV : IntervalIntegrable (fun t => v n j t * directKernel ell s t) volume
      ((j:ℝ)/6) (((j:ℝ)+1)/6) := by simpa using basis_piece_integrable true n ell j s
  rw [intervalIntegral.integral_add (hU.const_mul (c:ℂ)) (hV.const_mul (d:ℂ)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

lemma direct_basis_integral_bound (x : X) (n : Node) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    ‖∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      ((x (n,false):ℂ)*u n.val j t+(x (n,true):ℂ)*v n.val j t)*directKernel ell s t‖ ≤
        ((densityBound*Real.pi^ell)/6)*(|x (n,false)|+|x (n,true)|) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => ((x (n,false):ℂ)*u n.val j t+(x (n,true):ℂ)*v n.val j t)*directKernel ell s t)
    (a:=(j:ℝ)/6) (b:=((j:ℝ)+1)/6)
    (C:=(densityBound*Real.pi^ell)*(|x (n,false)|+|x (n,true)|)) (fun t ht => ?_)
  · convert hh using 1
    rw [show ((j:ℝ)+1)/6-(j:ℝ)/6=1/6 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/6)]
    ring
  · rw [norm_mul]
    have ht' := piece_interval hj (uIoc_subset_uIcc ht)
    calc
      _ ≤ (densityBound*(|x (n,false)|+|x (n,true)|))*Real.pi^ell :=
        mul_le_mul (summand_bound x n j ht') (realSpectral_norm ell ht' s)
          (norm_nonneg _) (mul_nonneg densityBound_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ = _ := by ring

lemma direct_basis_integral_summable (x : X) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    Summable (fun n : Node => ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      ((x (n,false):ℂ)*u n.val j t+(x (n,true):ℂ)*v n.val j t)*directKernel ell s t) :=
  ((X_summable_pairs x).mul_left ((densityBound*Real.pi^ell)/6)).of_norm_bounded
    (fun n => direct_basis_integral_bound x n ell j hj s)

lemma direct_positive_series (x : X) (ell : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      density (positiveData x) j t * directKernel ell s t).re =
    ∑' n : Node, (x (n,false)*basisMoment false n.val ell s +
      x (n,true)*basisMoment true n.val ell s) := by
  have he (j : ℕ) (hj : j ∈ Finset.range 6) := directDensity_tsum x ell j (Finset.mem_range.mp hj) s
  conv_lhs => arg 1; rw [Finset.sum_congr rfl he]
  rw [← Summable.tsum_finsetSum (fun j hj => direct_basis_integral_summable x ell j (Finset.mem_range.mp hj) s)]
  change Complex.reCLM (∑' n : Node, ∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
    ((x (n,false):ℂ)*u n.val j t+(x (n,true):ℂ)*v n.val j t)*directKernel ell s t) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_sum
    (fun j hj => direct_basis_integral_summable x ell j (Finset.mem_range.mp hj) s))]
  apply tsum_congr
  intro n
  simp_rw [direct_basis_pair]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    Complex.reCLM_apply,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp [basisMoment,directKernel,mul_assoc]

end SharpPlanar


namespace SharpPlanar
lemma spectral_dirac_eq (t : ℝ) (c : ℂ) (s : ℝ) :
    spectral (Measure.dirac t) (fun _ => c) s =
      Complex.exp (((Real.pi*t*s : ℝ) : ℂ)*Complex.I) * c := by
  simp [spectral]


noncomputable def cardinal (p : CardinalData) (s : ℝ) : ℝ :=
  ((spectral (Measure.dirac 0) (fun _ => (p.C : ℂ) * Pcoeff 0) s) +
    (∑ j ∈ Finset.Icc (1 : ℕ) 6,
      spectral (Measure.dirac ((j : ℝ)/6)) (fun _ => 2*(p.C : ℂ)*Pcoeff j) s) +
    (∑ j ∈ Finset.range 6,
      spectral (volume.restrict (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)))
        (density p j) s)).re
end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

lemma directDensity_split (p : CardinalData) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, density p j t * directKernel ell s t) =
      (p.c₀:ℂ)*(∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, u 0 j t * directKernel ell s t) +
      (p.d₀:ℂ)*(∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, v 0 j t * directKernel ell s t) +
      (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, density (positiveData p.x) j t * directKernel ell s t) := by
  have he (t : ℝ) : density p j t * directKernel ell s t =
      ((p.c₀:ℂ)*u 0 j t+(p.d₀:ℂ)*v 0 j t)*directKernel ell s t +
      density (positiveData p.x) j t * directKernel ell s t := by
    simp [density,positiveData,add_mul]
  simp_rw [he]
  have ha : IntervalIntegrable (fun t => ((p.c₀:ℂ)*u 0 j t+(p.d₀:ℂ)*v 0 j t)*directKernel ell s t)
      volume ((j:ℝ)/6) (((j:ℝ)+1)/6) := by
    apply Continuous.intervalIntegrable
    exact ((continuous_const.mul (continuous_u 0 j)).add
      (continuous_const.mul (continuous_v 0 j))).mul (continuous_directKernel ell s)
  rw [intervalIntegral.integral_add ha (direct_piece_integrable _ ell j hj s),direct_basis_pair]

lemma directDensity_series (p : CardinalData) (ell : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      density p j t * directKernel ell s t).re =
    p.c₀*basisMoment false 0 ell s + p.d₀*basisMoment true 0 ell s +
      ∑' n : Node, (p.x (n,false)*basisMoment false n.val ell s +
        p.x (n,true)*basisMoment true n.val ell s) := by
  have he (j : ℕ) (hj : j ∈ Finset.range 6) := directDensity_split p ell j (Finset.mem_range.mp hj) s
  conv_lhs => arg 1; rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [direct_positive_series]
  simp only [basisMoment,Bool.false_eq_true,ite_false,ite_true,directKernel,mul_assoc]

lemma spectral_interval_direct (p : CardinalData) (j : ℕ) (s : ℝ) :
    spectral (volume.restrict (Icc ((j:ℝ)/6) (((j:ℝ)+1)/6))) (density p j) s =
    ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, density p j t * directKernel 0 s t := by
  rw [spectral,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith : (j:ℝ)/6 ≤ ((j:ℝ)+1)/6)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [directKernel,pow_zero,one_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

lemma cardinal_eq_cardinalSeries (p : CardinalData) (s : ℝ) :
    cardinal p s = cardinalSeries p 0 s := by
  unfold cardinal
  simp_rw [spectral_dirac_eq,spectral_interval_direct]
  have hat : (Complex.exp (((Real.pi*0*s:ℝ):ℂ)*Complex.I)*((p.C:ℂ)*Pcoeff 0) +
      ∑ j ∈ Finset.Icc (1:ℕ) 6,
        Complex.exp (((Real.pi*((j:ℝ)/6)*s:ℝ):ℂ)*Complex.I)*(2*(p.C:ℂ)*Pcoeff j)) =
      (p.C:ℂ)*(Pcoeff 0 + ∑ j ∈ Finset.Icc (1:ℕ) 6,
        2*Pcoeff j*Complex.exp (Complex.I*Real.pi*((j:ℝ)/6)*s)) := by
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have he : (((Real.pi*((j:ℝ)/6)*s:ℝ):ℂ)*Complex.I) =
        Complex.I*Real.pi*((j:ℝ)/6)*s := by push_cast; ring
    rw [he]
    ring
  rw [hat,Complex.add_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [directDensity_series]
  simp only [cardinalSeries,Pmoment,pow_zero,mul_one]
  push_cast
  ring

lemma cardinal_hasDerivAt (p : CardinalData) (s : ℝ) :
    HasDerivAt (cardinal p) (cardinalSeries p 1 s) s := by
  simpa only [funext (cardinal_eq_cardinalSeries p)] using cardinalSeries_hasDerivAt p 0 s

lemma cardinal_jets (p : CardinalData) (m : Node) :
    cardinal p m.val = Q m.val*p.x (m,false) ∧
      deriv (cardinal p) m.val = Q m.val*(p.x (m,true)+D m.val*p.x (m,false)) := by
  rcases cardinalSeries_jets p m with ⟨h0,h1⟩
  rw [cardinal_eq_cardinalSeries,h0,(cardinal_hasDerivAt p m.val).deriv]
  exact ⟨rfl,by simpa only [add_comm] using h1⟩

end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped Topology
lemma kernelMoment_hasDerivAt (ell : ℕ) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => kernelMoment ell s t) (kernelMoment (ell+1) s t) s := by
  have hd := ((((hasDerivAt_id s).ofReal_comp.const_mul (Complex.I*Real.pi*z t)).cexp).const_mul
    (lambda t*(Complex.I*Real.pi*z t)^ell))
  simpa only [kernelMoment,pow_succ,Complex.ofReal_one,id_eq,mul_one,one_mul,mul_assoc,
    mul_left_comm,mul_comm] using hd
lemma continuous_joint_kernel (ell : ℕ) :
    Continuous (fun st : ℝ×ℝ => kernelMoment ell st.1 st.2) := by
  unfold kernelMoment
  exact ((continuous_lambda.comp continuous_snd).mul
    ((continuous_const.mul (continuous_z.comp continuous_snd)).pow ell)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul (continuous_z.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp continuous_fst)))
lemma piece_hasDerivAt (p : CardinalData) (ell j : ℕ) (hj : j<6) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      density p j t * kernelMoment ell s t)
      (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, density p j t * kernelMoment (ell+1) s t) s := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (show ContinuousOn (fun st : ℝ×ℝ => kernelMoment (ell+1) st.1 st.2)
      (Set.Icc (s-1) (s+1) ×ˢ Set.Icc (0:ℝ) 1) from (continuous_joint_kernel _).continuousOn)
  have hr := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => density p j t * kernelMoment ell s t)
    (F' := fun s t => density p j t * kernelMoment (ell+1) s t)
    (s := Set.Icc (s-1) (s+1))
    (bound := fun _ => densityBound*(|p.c₀|+|p.d₀|+‖p.x‖)*max C 0)
    (Icc_mem_nhds (by linarith : s-1<s) (by linarith : s<s+1))
    (Filter.Eventually.of_forall fun x => (intervalIntegrable_iff.mp (piece_integrable p ell j hj x)).aestronglyMeasurable)
    (piece_integrable p ell j hj s)
    (intervalIntegrable_iff.mp (piece_integrable p (ell+1) j hj s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [norm_mul]
      exact mul_le_mul (density_bound p j (piece_interval hj (Set.uIoc_subset_uIcc ht)))
        ((hC (x,t) ⟨hx,piece_interval hj (Set.uIoc_subset_uIcc ht)⟩).trans (le_max_left _ _))
        (norm_nonneg _) (by have := densityBound_nonneg; positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => (kernelMoment_hasDerivAt ell t x).const_mul _)
  exact hr.2
lemma K_hasDerivAt (p : CardinalData) (ell : ℕ) (s : ℝ) :
    HasDerivAt (K p ell) (K p (ell+1) s) s := by
  have ha := ((kernelMoment_hasDerivAt ell 0 s).const_mul (Pcoeff 0)).add
    (HasDerivAt.fun_sum (u := Finset.Icc (1:ℕ) 6) fun j _ =>
      (kernelMoment_hasDerivAt ell ((j:ℝ)/6) s).const_mul (2*Pcoeff j))
  have hi := HasDerivAt.fun_sum (u := Finset.range 6) fun j hj =>
    piece_hasDerivAt p ell j (Finset.mem_range.mp hj) s
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((ha.const_mul (p.C:ℂ)).add hi)
end SharpPlanar

end OAI


namespace OAI.SharpPlanar

open Real Polynomial Finset MeasureTheory Set
open scoped BigOperators
open Polynomial.Chebyshev

lemma cheb_primitive_deriv80 (n : ℤ) (hn₁ : n + 1 ≠ 0) (hn₂ : n - 1 ≠ 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (T ℝ (n + 1)).eval x / (2 * (n + 1 : ℤ)) -
      (T ℝ (n - 1)).eval x / (2 * (n - 1 : ℤ))) ((T ℝ n).eval x) x := by
  have h := ((T ℝ (n + 1)).hasDerivAt x).div_const (2 * (n + 1 : ℤ) : ℝ)
  have h' := ((T ℝ (n - 1)).hasDerivAt x).div_const (2 * (n - 1 : ℤ) : ℝ)
  have hsub := h.sub h'
  refine hsub.congr_deriv ?_
  rw [T_derivative_eq_U, T_derivative_eq_U]
  simp only [eval_mul, eval_intCast]
  have hu := congrArg (fun p : ℝ[X] => p.eval x) (two_mul_T_eq_U_sub_U ℝ (n - 2))
  simp only [sub_add_cancel, eval_mul, eval_sub, eval_ofNat] at hu
  have hn₁' : (n + 1 : ℝ) ≠ 0 := by exact_mod_cast hn₁
  have hn₂' : (n - 1 : ℝ) ≠ 0 := by exact_mod_cast hn₂
  push_cast
  simp only [show n + 1 - 1 = n by omega, show n - 1 - 1 = n - 2 by omega]
  field_simp
  nlinarith [hu]

lemma cheb_integral80 (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ n).eval x) = (1 + (-1 : ℝ) ^ n) / (1 - (n : ℝ) ^ 2) := by
  by_cases hn : n = 1
  · subst n; norm_num [integral_id]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cheb_primitive_deriv80 (n : ℤ) (by omega) (by omega) x)
    ((T ℝ (n : ℤ)).continuous.intervalIntegrable (-1) 1)
  rw [h, T_eval_one, T_eval_one, T_eval_neg_one, T_eval_neg_one]
  have hp : ((n : ℤ) + 1).negOnePow = -(n : ℤ).negOnePow := by simp [Int.negOnePow_add]
  have hm : ((n : ℤ) - 1).negOnePow = -(n : ℤ).negOnePow := by simp [Int.negOnePow_sub]
  rw [hp, hm]
  simp only [Units.val_neg, Int.cast_neg]
  have hnat : (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := by rw [Int.cast_negOnePow]; simp
  rw [hnat]; push_cast
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn₂ : (n : ℝ) - 1 ≠ 0 := by exact_mod_cast (by omega : (n : ℤ) - 1 ≠ 0)
  have hn₃ : 1 - (n : ℝ) ^ 2 ≠ 0 := by
    intro hzero
    have : (n : ℝ) = 1 := by have := Nat.cast_nonneg (α := ℝ) n; nlinarith
    exact hn (by exact_mod_cast this)
  field_simp; ring

noncomputable def fejerAngle80 (v : ℕ) : ℝ := Real.pi * ((v : ℝ) + 1 / 2) / 80
noncomputable def fejerNode80 (v : ℕ) : ℝ := Real.cos (fejerAngle80 v)
noncomputable def fejerWeight80 (v : ℕ) : ℝ :=
  (1 - 2 * ∑ a ∈ Finset.Icc (1 : ℕ) 39,
    Real.cos (2 * (a : ℝ) * fejerAngle80 v) / (4 * (a : ℝ) ^ 2 - 1)) / 80

lemma fejer_recip_telescope80 (a : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1) = 1 / (2 * (a : ℝ) - 1) - 1 / (2 * (a : ℝ) + 1) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 2 * (a : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
  have h₃ : 4 * (a : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp; ring

lemma fejer_recip_sum80 (m : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1)) = 1 - 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, fejer_recip_telescope80 (m + 1) (by omega)]
    push_cast
    rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]; ring

lemma fejerWeight80_pos (v : ℕ) : 1 / (80 * 79 : ℝ) ≤ fejerWeight80 v := by
  have hsum : (2 : ℝ) * ∑ a ∈ Finset.Icc (1 : ℕ) 39,
      Real.cos (2 * (a : ℝ) * fejerAngle80 v) / (4 * (a : ℝ) ^ 2 - 1) ≤ 78 / 79 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ Finset.Icc (1 : ℕ) 39, (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have hd : 0 < 4 * (a : ℝ) ^ 2 - 1 := by nlinarith
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.cos_le_one (2 * (a : ℝ) * fejerAngle80 v)]) hd.le
      _ = 78 / 79 := by rw [fejer_recip_sum80]; norm_num
  unfold fejerWeight80; linarith

noncomputable def fejerPolynomial80 : ℝ[X] :=
  1 - ∑ a ∈ Finset.Icc (1 : ℕ) 39, (2 / (4 * (a : ℝ) ^ 2 - 1)) • T ℝ (2 * a)

lemma fejerPolynomial80_eval (v : ℕ) :
    fejerPolynomial80.eval (fejerNode80 v) = 80 * fejerWeight80 v := by
  unfold fejerPolynomial80
  rw [eval_sub, eval_one, eval_finsetSum]
  simp only [eval_smul, smul_eq_mul, fejerNode80, T_real_cos]
  unfold fejerWeight80
  simp only [Finset.mul_sum]; push_cast
  rw [show ∀ x : ℝ, 80 * (x / 80) = x from fun x => by ring]
  congr 1; apply Finset.sum_congr rfl; intro a _; ring

lemma fejerPolynomial80_degree : fejerPolynomial80.degree ≤ 78 := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · norm_num
  · apply (degree_sum_le _ _).trans
    apply Finset.sup_le; intro a ha
    apply (degree_smul_le _ _).trans
    rw [degree_T]
    have ha' := (Finset.mem_Icc.mp ha).2
    norm_cast; omega

lemma fejer_weighted_orthogonal80 (n : ℕ) :
    (∫ x, fejerPolynomial80.eval x * (T ℝ n).eval x ∂measureT) =
      (∫ x, (T ℝ n).eval x ∂measureT) -
      ∑ a ∈ Finset.Icc (1 : ℕ) 39, (2 / (4 * (a : ℝ) ^ 2 - 1)) *
        (∫ x, (T ℝ (2 * a)).eval x * (T ℝ n).eval x ∂measureT) := by
  unfold fejerPolynomial80
  simp only [eval_sub, eval_one, eval_finsetSum, eval_smul, smul_eq_mul, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_sub (integrable_measureT (by fun_prop)) (integrable_measureT (by fun_prop)),
    MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul]
  · intro a _; exact integrable_measureT (by fun_prop)

lemma fejer_integral80_zero :
    (∫ x, fejerPolynomial80.eval x * (T ℝ 0).eval x ∂measureT) = Real.pi := by
  change (∫ x, fejerPolynomial80.eval x * (T ℝ (0 : ℕ)).eval x ∂measureT) = _
  rw [fejer_weighted_orthogonal80 0]
  norm_num only [Nat.cast_zero] at *
  rw [integral_eval_T_real_measureT_zero]; simp only [sub_eq_self]
  apply Finset.sum_eq_zero; intro a ha
  have hne : 2 * a ≠ (0 : ℕ) := by have := (Finset.mem_Icc.mp ha).1; omega
  have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne
  push_cast at h; rw [h, mul_zero]

lemma fejer_integral80_even (k : ℕ) (hk : k ∈ Finset.Icc 1 39) :
    (∫ x, fejerPolynomial80.eval x * (T ℝ (2 * k)).eval x ∂measureT) =
      Real.pi / (1 - (2 * (k : ℝ)) ^ 2) := by
  have hk₀ : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hcast : (2 * (k : ℤ)) ≠ 0 := by omega
  have he := fejer_weighted_orthogonal80 (2 * k)
  push_cast at he; rw [he, integral_eval_T_real_measureT_of_ne_zero hcast]
  rw [Finset.sum_eq_single_of_mem k hk]
  · have hh := integral_T_real_mul_self_measureT_of_ne_zero (by omega : 2 * k ≠ 0)
    push_cast at hh; rw [hh, show 1 - (2 * (k : ℝ)) ^ 2 = -(4 * (k : ℝ) ^ 2 - 1) by ring]
    simp only [div_neg]; ring
  · intro a ha hne
    have hh := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega : 2 * a ≠ 2 * k)
    push_cast at hh; rw [hh, mul_zero]

lemma fejer_integral80_odd (k : ℕ) :
    (∫ x, fejerPolynomial80.eval x * (T ℝ (2 * k + 1)).eval x ∂measureT) = 0 := by
  have hh := fejer_weighted_orthogonal80 (2 * k + 1)
  push_cast at hh
  rw [hh, integral_eval_T_real_measureT_of_ne_zero (by omega : (2 * (k : ℤ) + 1) ≠ 0)]
  have he : (∑ a ∈ Finset.Icc (1 : ℕ) 39, (2 / (4 * (a : ℝ) ^ 2 - 1)) *
      (∫ x, (T ℝ (2 * a)).eval x * (T ℝ (2 * k + 1)).eval x ∂measureT)) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega : 2 * a ≠ 2 * k + 1)
    push_cast at h; rw [h, mul_zero]
  rw [he, sub_self]

lemma fejer_cheb_integral80 (n : ℕ) (hn : n < 80) :
    (∫ x, fejerPolynomial80.eval x * (T ℝ n).eval x ∂measureT) =
      (Real.pi / 2) * (∫ x in (-1 : ℝ)..1, (T ℝ n).eval x) := by
  rw [cheb_integral80]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : n = 2 * k := by omega
    rw [he] at hn ⊢
    by_cases hk₀ : k = 0
    · subst k
      simpa only [Nat.mul_zero, Nat.cast_zero, pow_zero, add_self_div_two,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one, one_add_one_eq_two,
        div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using fejer_integral80_zero
    · rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; rfl,
        fejer_integral80_even k (by simp only [Finset.mem_Icc]; omega)]
      simp only [pow_mul, neg_one_sq, one_pow, Nat.cast_mul, Nat.cast_ofNat]; ring
  · subst n
    rw [show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; rfl, fejer_integral80_odd]
    simp [pow_add, pow_mul]

lemma fejer_polynomial_integral80 (P : ℝ[X]) (hP : P.degree < 80) :
    (∫ x, fejerPolynomial80.eval x * P.eval x ∂measureT) =
      (Real.pi / 2) * (∫ x in (-1 : ℝ)..1, P.eval x) := by
  have hmem : P ∈ degreeLT ℝ 80 := by rwa [mem_degreeLT]
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio 80 = Finset.range 80 by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · simp_rw [mul_left_comm (fejerPolynomial80.eval _) (c _),
      MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [show (chebyshevTsequence ℝ n) = T ℝ n by rfl, fejer_cheb_integral80 n (Finset.mem_range.mp hn)]
    ring
  · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro _ _; exact integrable_measureT (by fun_prop)

lemma fejer80_exact (P : ℝ[X]) (hP : P.degree < 80) :
    ∑ v ∈ Finset.range 80, fejerWeight80 v * P.eval (fejerNode80 v) =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, P.eval x) := by
  by_cases hp : P = 0
  · simp [hp]
  have hdP : P.natDegree ≤ 79 := by
    have : P.natDegree < (80 : ℕ) := (natDegree_lt_iff_degree_lt hp).mpr hP
    omega
  have hdF : fejerPolynomial80.natDegree ≤ 78 := natDegree_le_iff_degree_le.mpr fejerPolynomial80_degree
  have hd : (fejerPolynomial80 * P).degree < 2 * 80 := by
    apply lt_of_le_of_lt degree_le_natDegree
    have hnat : (fejerPolynomial80 * P).natDegree ≤ 157 := natDegree_mul_le.trans (by omega)
    exact_mod_cast (by omega : (fejerPolynomial80 * P).natDegree < 2 * 80)
  have h := integral_eq_sumZeroes (P := fejerPolynomial80 * P) (by norm_num : 80 ≠ 0) hd
  simp only [eval_mul] at h
  rw [fejer_polynomial_integral80 P hP] at h
  unfold sumZeroes at h
  have he : ∀ v : ℕ, Real.cos (((2 * (v : ℝ) + 1) / 160) * Real.pi) = fejerNode80 v := by
    intro v; unfold fejerNode80 fejerAngle80; congr 1; ring
  norm_num only [Nat.cast_ofNat] at h
  simp only [he, eval_mul, fejerPolynomial80_eval] at h
  simp only [mul_assoc, ← Finset.mul_sum] at h
  have halg (A B : ℝ) (hab : Real.pi / 2 * A = Real.pi / 80 * (80 * B)) : B = (1 / 2 : ℝ) * A := by
    nlinarith only [hab, Real.pi_pos]
  exact halg _ _ h

lemma fejer80_mass : ∑ v ∈ Finset.range 80, fejerWeight80 v = 1 := by
  have h := fejer80_exact 1 (by norm_num); norm_num at h ⊢; exact h

lemma fejerNode80_mem (v : ℕ) : fejerNode80 v ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

-- Direct Chebyshev expansion of x^m and Chernoff truncation!
lemma monomial_cheb_identity (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    x ^ m = (1 / (2 : ℝ) ^ m) * ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * (T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs).eval x := by
  let θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos]
  have hC : ((Real.cos θ : ℂ) ^ m) =
      (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * Complex.exp ((((m : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    have hc : (Real.cos θ : ℂ) = (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    rw [hc, div_pow, div_eq_mul_inv, mul_comm, one_div, add_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [mul_comm _ ((m.choose j : ℂ))]
    congr 2
    have hsub : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub hj'
    push_cast
    rw [hsub]
    ring
  have hre := congrArg Complex.re hC
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  rw [hre]
  rw [show (1 / (2 : ℂ) ^ m) = (((1 / (2 : ℝ) ^ m : ℝ) : ℂ)) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show (m.choose j : ℂ) = (((m.choose j : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  have hexp : (Complex.exp ((((m : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      Real.cos (((m : ℤ) - 2 * (j : ℤ) : ℤ) * θ) := by
    rw [show ((((m : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (((((m : ℤ) - 2 * (j : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hexp, T_real_cos]
  change Real.cos (((m : ℤ) - 2 * (j : ℤ) : ℤ) * θ) =
    Real.cos (((((m : ℤ) - 2 * (j : ℤ)).natAbs : ℕ) : ℝ) * θ)
  rcases Int.natAbs_eq ((m : ℤ) - 2 * (j : ℤ)) with h1 | h1
  · have hr := congrArg (Int.cast (R := ℝ)) h1
    simp only [Int.cast_natCast] at hr; rw [hr]
  · have hr := congrArg (Int.cast (R := ℝ)) h1
    simp only [Int.cast_neg, Int.cast_natCast] at hr; rw [hr, neg_mul, Real.cos_neg]

noncomputable def chebTruncPoly (m N : ℕ) : ℝ[X] :=
  (1 / (2 : ℝ) ^ m) • ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => ((m : ℤ) - 2 * (j : ℤ)).natAbs < N),
    (m.choose j : ℝ) • T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs

lemma chebTruncPoly_degree (m N : ℕ) (hN : 0 < N) : (chebTruncPoly m N).degree < N := by
  unfold chebTruncPoly
  apply lt_of_le_of_lt (degree_smul_le _ _)
  apply lt_of_le_of_lt (degree_sum_le _ _)
  have hle : (((Finset.range (m + 1)).filter (fun j : ℕ => ((m : ℤ) - 2 * (j : ℤ)).natAbs < N)).sup fun j =>
      ((m.choose j : ℝ) • T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs).degree) ≤ ((N - 1 : ℕ) : WithBot ℕ) := by
    apply Finset.sup_le; intro j hj
    have hlt : ((m : ℤ) - 2 * (j : ℤ)).natAbs < N := (Finset.mem_filter.mp hj).2
    apply (degree_smul_le _ _).trans
    rw [degree_T]
    have hnat : ((m : ℤ) - 2 * (j : ℤ)).natAbs ≤ N - 1 := by omega
    exact_mod_cast hnat
  exact hle.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt hN zero_lt_one))

lemma chebTruncPoly_error (m N : ℕ) {t : ℝ} (ht : 1 < t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x ^ m - (chebTruncPoly m N).eval x| ≤ 2 * t⁻¹ ^ N * ((t + t⁻¹) / 2) ^ m := by
  have ht0 : 0 < t := by linarith
  have hti0 : 0 < t⁻¹ := inv_pos.mpr ht0
  have h1 : x ^ m - (chebTruncPoly m N).eval x =
      (1 / (2 : ℝ) ^ m) * ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
        (m.choose j : ℝ) * (T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs).eval x := by
    rw [monomial_cheb_identity m x hx]
    unfold chebTruncPoly
    rw [eval_smul, smul_eq_mul, eval_finsetSum]
    simp only [eval_smul, smul_eq_mul, ← mul_sub]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun j : ℕ => ((m : ℤ) - 2 * (j : ℤ)).natAbs < N)]
    simp only [not_lt, add_sub_cancel_left]
  rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m)]
  have hT : ∀ k : ℕ, |(T ℝ k).eval x| ≤ 1 := by
    intro k
    rw [← Real.cos_arccos hx.1 hx.2, T_real_cos]
    exact Real.abs_cos_le_one _
  have hsum1 : |∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
      (m.choose j : ℝ) * (T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs).eval x| ≤
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
        (m.choose j : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hT _)
  -- Chernoff bound on each filtered term
  have hchern : ∀ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
      (m.choose j : ℝ) ≤
        t⁻¹ ^ N * ((m.choose j : ℝ) * t ^ (m - j) * t⁻¹ ^ j + (m.choose j : ℝ) * t⁻¹ ^ (m - j) * t ^ j) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hNle : N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs := (Finset.mem_filter.mp hj).2
    have hpow_le : (1 : ℝ) ≤ t⁻¹ ^ N * (t ^ (m - j) * t⁻¹ ^ j + t⁻¹ ^ (m - j) * t ^ j) := by
      have hz1 : t ^ (m - j) * t⁻¹ ^ j = t ^ ((m : ℤ) - 2 * (j : ℤ)) := by
        rw [← zpow_natCast t (m - j), inv_pow, ← zpow_natCast t j, ← zpow_neg, ← zpow_add₀ ht0.ne']
        congr 1; omega
      have hz2 : t⁻¹ ^ (m - j) * t ^ j = t ^ (2 * (j : ℤ) - (m : ℤ)) := by
        rw [inv_pow, ← zpow_natCast t (m - j), ← zpow_neg, ← zpow_natCast t j, ← zpow_add₀ ht0.ne']
        congr 1; omega
      rw [hz1, hz2]
      have hge : (t : ℝ) ^ (N : ℤ) ≤ t ^ ((m : ℤ) - 2 * (j : ℤ)) + t ^ (2 * (j : ℤ) - (m : ℤ)) := by
        rcases le_total 0 ((m : ℤ) - 2 * (j : ℤ)) with h0 | h0
        · have hle : (N : ℤ) ≤ (m : ℤ) - 2 * (j : ℤ) := by omega
          exact (zpow_le_zpow_right₀ ht.le hle).trans (le_add_of_nonneg_right (zpow_nonneg ht0.le _))
        · have hle : (N : ℤ) ≤ 2 * (j : ℤ) - (m : ℤ) := by omega
          exact (zpow_le_zpow_right₀ ht.le hle).trans (le_add_of_nonneg_left (zpow_nonneg ht0.le _))
      have hinv : t⁻¹ ^ N * t ^ (N : ℤ) = 1 := by
        rw [zpow_natCast, inv_pow, inv_mul_cancel₀ (pow_ne_zero N ht0.ne')]
      calc (1 : ℝ) = t⁻¹ ^ N * t ^ (N : ℤ) := hinv.symm
        _ ≤ t⁻¹ ^ N * (t ^ ((m : ℤ) - 2 * (j : ℤ)) + t ^ (2 * (j : ℤ) - (m : ℤ))) :=
          mul_le_mul_of_nonneg_left hge (pow_nonneg hti0.le N)
    calc (m.choose j : ℝ) = (m.choose j : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m.choose j : ℝ) * (t⁻¹ ^ N * (t ^ (m - j) * t⁻¹ ^ j + t⁻¹ ^ (m - j) * t ^ j)) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsum2 : (∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs), (m.choose j : ℝ)) ≤
      2 * t⁻¹ ^ N * (t + t⁻¹) ^ m := by
    calc _ ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
            t⁻¹ ^ N * ((m.choose j : ℝ) * t ^ (m - j) * t⁻¹ ^ j + (m.choose j : ℝ) * t⁻¹ ^ (m - j) * t ^ j) :=
          Finset.sum_le_sum hchern
      _ ≤ ∑ j ∈ Finset.range (m + 1),
            t⁻¹ ^ N * ((m.choose j : ℝ) * t ^ (m - j) * t⁻¹ ^ j + (m.choose j : ℝ) * t⁻¹ ^ (m - j) * t ^ j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j _ _; positivity
      _ = t⁻¹ ^ N * ((∑ j ∈ Finset.range (m + 1), t⁻¹ ^ j * t ^ (m - j) * (m.choose j : ℝ)) +
            (∑ j ∈ Finset.range (m + 1), t ^ j * t⁻¹ ^ (m - j) * (m.choose j : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1
          · apply Finset.sum_congr rfl; intro j _; ring
          · apply Finset.sum_congr rfl; intro j _; ring
      _ = t⁻¹ ^ N * ((t⁻¹ + t) ^ m + (t + t⁻¹) ^ m) := by rw [← add_pow, ← add_pow]
      _ = 2 * t⁻¹ ^ N * (t + t⁻¹) ^ m := by rw [add_comm t⁻¹ t]; ring
  calc (1 / (2 : ℝ) ^ m) * |∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => N ≤ ((m : ℤ) - 2 * (j : ℤ)).natAbs),
          (m.choose j : ℝ) * (T ℝ ((m : ℤ) - 2 * (j : ℤ)).natAbs).eval x|
      ≤ (1 / (2 : ℝ) ^ m) * (2 * t⁻¹ ^ N * (t + t⁻¹) ^ m) :=
        mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (by positivity)
    _ = 2 * t⁻¹ ^ N * ((t + t⁻¹) / 2) ^ m := by rw [div_pow]; ring

-- Exact Fejer-80 quadrature error for analytic functions on |w| <= 2 with |f(w)| <= M!
lemma fejer80_analytic_average_error (f : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 2))
    (hbound : ∀ z ∈ Metric.sphere 0 2, ‖f z‖ ≤ M) :
    ‖(1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x) -
      ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * f (fejerNode80 v.val)‖ ≤
      M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by
  let a : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  let p : ℝ → ℂ := fun x => ∑ m ∈ Finset.range 200, a m * (((chebTruncPoly m 80).eval x : ℝ) : ℂ)
  have ha_bound : ∀ m, ‖a m‖ ≤ M * (1 / 2 : ℝ) ^ m := by
    intro m
    have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num : (0 : ℝ) < 2) hf hbound
    rw [show a m = (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 from rfl, norm_mul, norm_inv, Complex.norm_natCast]
    have hfac : (0 : ℝ) < m.factorial := by positivity
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖
        ≤ (m.factorial : ℝ)⁻¹ * (m.factorial * M / 2 ^ m) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = M * (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]; field_simp
  let ε : ℝ := M * (2 * (1 / 2 : ℝ) ^ 200 + 38 * (2 / 7 : ℝ) ^ 80)
  have herr : ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - p x‖ ≤ ε := by
    intro x hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have := abs_le.mpr hx; linarith
    have hsum := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hx_ball
    have hs : HasSum (fun m : ℕ => a m * (x : ℂ) ^ m) (f x) := by
      convert hsum using 1
      all_goals first | rfl | (funext m; simp only [a, sub_zero, smul_eq_mul]; ring)
    have htail : ‖f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m‖ ≤ 2 * M * (1 / 2 : ℝ) ^ 200 := by
      have hsub := hs.summable.sum_add_tsum_nat_add 200
      rw [hs.tsum_eq] at hsub
      have heq : f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m = ∑' m, a (m + 200) * (x : ℂ) ^ (m + 200) := by
        rw [← hsub]; abel
      rw [heq]
      have hg : HasSum (fun m : ℕ => M * (1 / 2 : ℝ) ^ 200 * (1 / 2 : ℝ) ^ m)
          (M * (1 / 2 : ℝ) ^ 200 / (1 - 1 / 2)) :=
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hbd := tsum_of_norm_bounded (f := fun m : ℕ => a (m + 200) * (x : ℂ) ^ (m + 200)) hg (fun m => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hx1 : |x| ^ (m + 200) ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
        calc ‖a (m + 200)‖ * |x| ^ (m + 200)
            ≤ (M * (1 / 2 : ℝ) ^ (m + 200)) * 1 := mul_le_mul (ha_bound _) hx1 (by positivity) (by positivity)
          _ = M * (1 / 2 : ℝ) ^ 200 * (1 / 2 : ℝ) ^ m := by rw [pow_add]; ring)
      have hhalf2 : M * (1 / 2 : ℝ) ^ 200 / (1 - 1 / 2) = 2 * M * (1 / 2 : ℝ) ^ 200 := by ring
      linarith
    have hcheb : ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x‖ ≤ 38 * M * (2 / 7 : ℝ) ^ 80 := by
      change ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) -
          ∑ m ∈ Finset.range 200, a m * (((chebTruncPoly m 80).eval x : ℝ) : ℂ)‖ ≤ _
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ m ∈ Finset.range 200, ‖a m * (x : ℂ) ^ m - a m * (((chebTruncPoly m 80).eval x : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range 200, (M * (1 / 2 : ℝ) ^ m) * (2 * (2 / 7 : ℝ) ^ 80 * (53 / 28 : ℝ) ^ m) := by
          apply Finset.sum_le_sum; intro m _
          rw [← mul_sub, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hc := chebTruncPoly_error m 80 (t := (7 / 2 : ℝ)) (by norm_num) hx
          have h72 : ((7 / 2 : ℝ))⁻¹ = 2 / 7 := by norm_num
          have h53 : ((7 / 2 : ℝ) + (7 / 2 : ℝ)⁻¹) / 2 = 53 / 28 := by norm_num
          rw [h53, h72] at hc
          exact mul_le_mul (ha_bound m) hc (abs_nonneg _) (mul_nonneg hM (pow_nonneg (by norm_num) m))
        _ = 2 * M * (2 / 7 : ℝ) ^ 80 * ∑ m ∈ Finset.range 200, (53 / 56 : ℝ) ^ m := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
          have hp : (1 / 2 : ℝ) ^ m * (53 / 28 : ℝ) ^ m = (53 / 56 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          calc M * (1 / 2 : ℝ) ^ m * (2 * (2 / 7 : ℝ) ^ 80 * (53 / 28 : ℝ) ^ m)
              = 2 * M * (2 / 7 : ℝ) ^ 80 * ((1 / 2 : ℝ) ^ m * (53 / 28 : ℝ) ^ m) := by ring
            _ = 2 * M * (2 / 7 : ℝ) ^ 80 * (53 / 56 : ℝ) ^ m := by rw [hp]
        _ ≤ 2 * M * (2 / 7 : ℝ) ^ 80 * (1 / (1 - 53 / 56 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg (by norm_num) 80))
          rw [geom_sum_eq (by norm_num : (53 / 56 : ℝ) ≠ 1)]
          have hpos : (0 : ℝ) ≤ (53 / 56 : ℝ) ^ 200 := pow_nonneg (by norm_num) 200
          have heq1 : ((53 / 56 : ℝ) ^ 200 - 1) / (53 / 56 - 1) = (1 - (53 / 56 : ℝ) ^ 200) / (1 - 53 / 56) := by ring
          rw [heq1]
          exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ 38 * M * (2 / 7 : ℝ) ^ 80 := by
          have : 0 ≤ M * (2 / 7 : ℝ) ^ 80 := mul_nonneg hM (pow_nonneg (by norm_num) 80)
          nlinarith
    have htri : ‖f x - p x‖ ≤ ‖f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m‖ +
        ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x‖ := by
      have := norm_add_le (f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m)
        ((∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x)
      simpa only [sub_add_sub_cancel] using this
    calc ‖f x - p x‖ ≤ 2 * M * (1 / 2 : ℝ) ^ 200 + 38 * M * (2 / 7 : ℝ) ^ 80 := htri.trans (add_le_add htail hcheb)
      _ = ε := by dsimp [ε]; ring
  -- Now apply positive quadrature error with exactness of p!
  have hexact : (1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, p x) =
      ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * p (fejerNode80 v.val) := by
    dsimp [p]
    rw [intervalIntegral.integral_finsetSum (fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _),
      Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hfe := fejer80_exact (chebTruncPoly m 80) (chebTruncPoly_degree m 80 (by norm_num))
    have hfeC := congrArg (fun r : ℝ => (r : ℂ)) hfe
    push_cast at hfeC
    rw [← mul_assoc, mul_comm (1 / 2 : ℂ) (a m), mul_assoc, ← hfeC, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun v => (fejerWeight80 v : ℂ) * (a m * (((chebTruncPoly m 80).eval (fejerNode80 v) : ℝ) : ℂ))) 80]
    apply Finset.sum_congr rfl; intro v _; ring
  have hc : ContinuousOn (fun x : ℝ => f x) (Icc (-1 : ℝ) 1) := by
    apply hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
    intro x hx; apply subset_closure
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.mpr hx; linarith
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hi₁ : IntervalIntegrable (fun x : ℝ => f x) volume (-1) 1 := hc.intervalIntegrable_of_Icc (by norm_num)
  have hi₂ : IntervalIntegrable p volume (-1) 1 := hp.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hdiff : (1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x) -
      ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * f (fejerNode80 v.val) =
      (1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x - p x) -
      ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * (f (fejerNode80 v.val) - p (fejerNode80 v.val)) := by
    rw [intervalIntegral.integral_sub hi₁ hi₂, mul_sub, hexact]
    simp only [mul_sub, Finset.sum_sub_distrib]; abel
  rw [hdiff]
  have hI : ‖(1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, f x - p x‖ ≤ ε := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h1 : ‖∫ x in (-1 : ℝ)..1, f x - p x‖ ≤ ∫ x in (-1 : ℝ)..1, ‖f x - p x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have h2 : (∫ x in (-1 : ℝ)..1, ‖f x - p x‖) ≤ ∫ x in (-1 : ℝ)..1, ε :=
      intervalIntegral.integral_mono_on (by norm_num) (hi₁.sub hi₂).norm intervalIntegrable_const herr
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  have hS : ‖∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * (f (fejerNode80 v.val) - p (fejerNode80 v.val))‖ ≤ ε := by
    calc _ ≤ ∑ v : Fin 80, ‖(fejerWeight80 v.val : ℂ) * (f (fejerNode80 v.val) - p (fejerNode80 v.val))‖ := norm_sum_le _ _
      _ ≤ ∑ v : Fin 80, fejerWeight80 v.val * ε := by
        apply Finset.sum_le_sum; intro v _
        have hw : 0 ≤ fejerWeight80 v.val := le_trans (by positivity) (fejerWeight80_pos v.val)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (herr _ (fejerNode80_mem v.val)) hw
      _ = (∑ v : Fin 80, fejerWeight80 v.val) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [Fin.sum_univ_eq_sum_range, fejer80_mass, one_mul]
  calc _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add hI hS)
    _ = M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by dsimp [ε]; ring

end OAI.SharpPlanar


namespace OAI.SharpPlanar.FastBall

def scale : Nat := 10 ^ 20
def scaleInt : Int := (scale : Int)

lemma scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
lemma scaleInt_pos : (0 : ℤ) < scaleInt := by decide +kernel
lemma scaleInt_cast : (scaleInt : ℝ) = (scale : ℝ) := by simp [scaleInt]

def forceNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceInt (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => match n with | 0 => k (Int.ofNat 0) | m + 1 => k (Int.ofNat (m + 1))
  | Int.negSucc n => match n with | 0 => k (Int.negSucc 0) | m + 1 => k (Int.negSucc (m + 1))

lemma forceNat_eq (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

lemma forceInt_eq (z : Int) (k : Int → α) : forceInt z k = k z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

lemma abs_int_cast_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    have h : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by simp [Int.negSucc_eq]
    rw [h, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; rfl

lemma abs_ediv_sub_le_one (a : ℤ) {d : ℤ} (hd : d ≠ 0) :
    |(a : ℝ) / (d : ℝ) - ((Int.ediv a d : ℤ) : ℝ)| ≤ 1 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hmod : Int.emod a d + d * Int.ediv a d = a := Int.emod_add_mul_ediv a d
  have hlo : 0 ≤ Int.emod a d := Int.emod_nonneg a hd
  have hhi : Int.emod a d < |d| := Int.emod_lt_abs a hd
  have heq : (a : ℝ) / (d : ℝ) - ((Int.ediv a d : ℤ) : ℝ) = ((Int.emod a d : ℤ) : ℝ) / (d : ℝ) := by
    have hm : ((Int.emod a d : ℤ) : ℝ) + (d : ℝ) * ((Int.ediv a d : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast hmod
    field_simp [hdR]; linarith
  rw [heq, abs_div]
  have hloR : (0 : ℝ) ≤ (Int.emod a d : ℝ) := by exact_mod_cast hlo
  have hhiR : (Int.emod a d : ℝ) ≤ |(d : ℝ)| := by
    have : (Int.emod a d : ℝ) < (|d| : ℝ) := by exact_mod_cast hhi
    simpa [Int.cast_abs] using this.le
  rw [abs_of_nonneg hloR]
  exact (div_le_one (abs_pos.mpr hdR)).mpr hhiR

lemma ceil_div_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hnat : n ≤ ((n + d - 1) / d) * d := by
    have hdiv := Nat.div_add_mod (n + d - 1) d
    have hmod := Nat.mod_lt (n + d - 1) hd
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

structure RBall where
  mid : ℤ
  rad : ℕ
  deriving DecidableEq, Repr

def RBall.Contains (a : RBall) (x : ℝ) : Prop :=
  |(scale : ℝ) * x - (a.mid : ℝ)| ≤ (a.rad : ℝ)

def RBall.zero : RBall := ⟨0, 0⟩
def RBall.one : RBall := ⟨scaleInt, 0⟩

lemma RBall.contains_zero : RBall.zero.Contains 0 := by simp [RBall.Contains, RBall.zero]
lemma RBall.contains_one : RBall.one.Contains 1 := by simp [RBall.Contains, RBall.one, scaleInt_cast]

def RBall.rat (num : ℤ) (den : ℕ) : RBall :=
  ⟨Int.ediv (num * scaleInt) (den : ℤ), 1⟩

lemma RBall.contains_rat (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (RBall.rat num den).Contains ((num : ℝ) / (den : ℝ)) := by
  unfold RBall.Contains RBall.rat
  have h := abs_ediv_sub_le_one (num * scaleInt) (d := (den : ℤ)) (by omega)
  push_cast at h ⊢
  rw [scaleInt_cast] at h
  convert h using 2; ring

def RBall.add (a b : RBall) : RBall := ⟨a.mid + b.mid, a.rad + b.rad⟩
def RBall.sub (a b : RBall) : RBall := ⟨a.mid - b.mid, a.rad + b.rad⟩
def RBall.neg (a : RBall) : RBall := ⟨-a.mid, a.rad⟩

lemma RBall.contains_add {a b : RBall} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x + y) := by
  unfold RBall.Contains RBall.add at *
  have heq : (scale : ℝ) * (x + y) - ((a.mid + b.mid : ℤ) : ℝ) =
      ((scale : ℝ) * x - a.mid) + ((scale : ℝ) * y - b.mid) := by
    push_cast; ring
  rw [heq]
  have h := (abs_add_le _ _).trans (add_le_add hx hy)
  exact_mod_cast h

lemma RBall.contains_neg {a : RBall} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  unfold RBall.Contains RBall.neg at *
  have heq : (scale : ℝ) * (-x) - ((-a.mid : ℤ) : ℝ) = -((scale : ℝ) * x - a.mid) := by
    push_cast; ring
  rw [heq, abs_neg]; exact hx

lemma RBall.contains_sub {a b : RBall} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.sub b).Contains (x - y) := by
  have h := RBall.contains_add hx (RBall.contains_neg hy)
  simpa [RBall.Contains, RBall.sub, RBall.add, RBall.neg, sub_eq_add_neg] using h

def RBall.scaleRat (a : RBall) (num : ℤ) (den : ℕ) : RBall :=
  ⟨Int.ediv (a.mid * num) (den : ℤ), (num.natAbs * a.rad + den - 1) / den + 1⟩

lemma RBall.contains_scaleRat {a : RBall} {x : ℝ} (hx : a.Contains x) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (a.scaleRat num den).Contains (((num : ℝ) / (den : ℝ)) * x) := by
  unfold RBall.Contains RBall.scaleRat at *
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have h1 : (scale : ℝ) * (((num : ℝ) / (den : ℝ)) * x) - ((Int.ediv (a.mid * num) (den : ℤ) : ℤ) : ℝ) =
      ((num : ℝ) / (den : ℝ)) * ((scale : ℝ) * x - (a.mid : ℝ)) +
      (((a.mid * num : ℤ) : ℝ) / ((den : ℤ) : ℝ) - ((Int.ediv (a.mid * num) (den : ℤ) : ℤ) : ℝ)) := by
    push_cast; field_simp [hdR.ne']; ring
  rw [h1]
  have ha := abs_ediv_sub_le_one (a.mid * num) (d := (den : ℤ)) (by omega)
  have hb : |((num : ℝ) / (den : ℝ)) * ((scale : ℝ) * x - (a.mid : ℝ))| ≤ (num.natAbs * a.rad : ℝ) / (den : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hdR, abs_int_cast_natAbs, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) hdR.le
  have hc := ceil_div_le (num.natAbs * a.rad) hd
  have htri := abs_add_le (((num : ℝ) / (den : ℝ)) * ((scale : ℝ) * x - (a.mid : ℝ)))
    ((((a.mid * num : ℤ) : ℝ) / ((den : ℤ) : ℝ) - ((Int.ediv (a.mid * num) (den : ℤ) : ℤ) : ℝ)))
  push_cast at ha hc htri ⊢
  linarith

def RBall.mul (a b : RBall) : RBall :=
  ⟨Int.ediv (a.mid * b.mid) scaleInt,
   (a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad + scale - 1) / scale + 1⟩

lemma RBall.contains_mul {a b : RBall} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x * y) := by
  unfold RBall.Contains RBall.mul at *
  have hs : (0 : ℝ) < (scale : ℝ) := scale_pos
  set δx := (scale : ℝ) * x - (a.mid : ℝ)
  set δy := (scale : ℝ) * y - (b.mid : ℝ)
  have hxy : (scale : ℝ) * (x * y) - ((Int.ediv (a.mid * b.mid) scaleInt : ℤ) : ℝ) =
      ((a.mid : ℝ) * δy + (b.mid : ℝ) * δx + δx * δy) / (scale : ℝ) +
      (((a.mid * b.mid : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.mid * b.mid) scaleInt : ℤ) : ℝ)) := by
    rw [scaleInt_cast]; dsimp [δx, δy]; push_cast; field_simp [hs.ne']; ring
  rw [hxy]
  have h1 := abs_ediv_sub_le_one (a.mid * b.mid) (d := scaleInt) (by exact scaleInt_pos.ne')
  have h2 : |((a.mid : ℝ) * δy + (b.mid : ℝ) * δx + δx * δy) / (scale : ℝ)| ≤
      (((a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad : ℕ) : ℝ)) / (scale : ℝ) := by
    rw [abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    have hna := abs_int_cast_natAbs a.mid
    have hnb := abs_int_cast_natAbs b.mid
    have t1 : |(a.mid : ℝ) * δy| ≤ (a.mid.natAbs : ℝ) * (b.rad : ℝ) := by
      rw [abs_mul, hna]; exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
    have t2 : |(b.mid : ℝ) * δx| ≤ (b.mid.natAbs : ℝ) * (a.rad : ℝ) := by
      rw [abs_mul, hnb]; exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    have t3 : |δx * δy| ≤ (a.rad : ℝ) * (b.rad : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _)
    have tri := (abs_add_le ((a.mid : ℝ) * δy + (b.mid : ℝ) * δx) (δx * δy)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    push_cast; linarith
  have h3 := ceil_div_le (a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad) (by norm_num [scale] : 0 < scale)
  have htri := abs_add_le (((a.mid : ℝ) * δy + (b.mid : ℝ) * δx + δx * δy) / (scale : ℝ))
    (((a.mid * b.mid : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.mid * b.mid) scaleInt : ℤ) : ℝ))
  push_cast at h1 h2 h3 htri ⊢; linarith

def RBall.inv (a : RBall) : RBall :=
  let lo := a.mid.natAbs - a.rad
  let den := a.mid.natAbs * lo
  ⟨Int.ediv (scaleInt * scaleInt) a.mid, (scale * scale * a.rad + den - 1) / den + 1⟩

lemma RBall.contains_inv {a : RBall} {x : ℝ} (hx : a.Contains x) (hpos : a.rad < a.mid.natAbs) :
    a.inv.Contains x⁻¹ := by
  unfold RBall.Contains RBall.inv at *
  have hs : (0 : ℝ) < (scale : ℝ) := scale_pos
  have hna := abs_int_cast_natAbs a.mid
  have hlo_pos : 0 < a.mid.natAbs - a.rad := by omega
  have hmid_ne : a.mid ≠ 0 := by intro h; simp [h] at hpos
  have hmid_neR : (a.mid : ℝ) ≠ 0 := by exact_mod_cast hmid_ne
  have hlo_le : ((a.mid.natAbs - a.rad : ℕ) : ℝ) ≤ |(scale : ℝ) * x| := by
    have h1 := abs_sub_abs_le_abs_sub (a.mid : ℝ) ((scale : ℝ) * x)
    rw [abs_sub_comm, hna] at h1
    have hsub : ((a.mid.natAbs - a.rad : ℕ) : ℝ) = (a.mid.natAbs : ℝ) - (a.rad : ℝ) := Nat.cast_sub hpos.le
    linarith
  have hx_ne : x ≠ 0 := by
    intro h; simp [h] at hlo_le
    have : (0 : ℝ) < ((a.mid.natAbs - a.rad : ℕ) : ℝ) := by exact_mod_cast hlo_pos
    linarith
  have hsplit : (scale : ℝ) * x⁻¹ - ((Int.ediv (scaleInt * scaleInt) a.mid : ℤ) : ℝ) =
      ((scale : ℝ) * (scale : ℝ) * ((a.mid : ℝ) - (scale : ℝ) * x)) / ((a.mid : ℝ) * ((scale : ℝ) * x)) +
      (((scaleInt * scaleInt : ℤ) : ℝ) / (a.mid : ℝ) - ((Int.ediv (scaleInt * scaleInt) a.mid : ℤ) : ℝ)) := by
    push_cast; rw [scaleInt_cast]; field_simp [hs.ne', hmid_neR, hx_ne]; ring
  rw [hsplit]
  have h1 := abs_ediv_sub_le_one (scaleInt * scaleInt) hmid_ne
  have hden_pos : 0 < a.mid.natAbs * (a.mid.natAbs - a.rad) := Nat.mul_pos (by omega) hlo_pos
  have hden_le : ((a.mid.natAbs * (a.mid.natAbs - a.rad) : ℕ) : ℝ) ≤ |(a.mid : ℝ) * ((scale : ℝ) * x)| := by
    rw [abs_mul, hna, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hlo_le (Nat.cast_nonneg _)
  have h2 : |((scale : ℝ) * (scale : ℝ) * ((a.mid : ℝ) - (scale : ℝ) * x)) / ((a.mid : ℝ) * ((scale : ℝ) * x))| ≤
      (((scale * scale * a.rad : ℕ) : ℝ)) / ((a.mid.natAbs * (a.mid.natAbs - a.rad) : ℕ) : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hs, abs_sub_comm]
    have hnum : (scale : ℝ) * (scale : ℝ) * |(scale : ℝ) * x - (a.mid : ℝ)| ≤ ((scale * scale * a.rad : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hx (by positivity)
    exact div_le_div₀ (by positivity) hnum (by exact_mod_cast hden_pos) hden_le
  have h3 := ceil_div_le (scale * scale * a.rad) hden_pos
  have htri := abs_add_le
    (((scale : ℝ) * (scale : ℝ) * ((a.mid : ℝ) - (scale : ℝ) * x)) / ((a.mid : ℝ) * ((scale : ℝ) * x)))
    (((scaleInt * scaleInt : ℤ) : ℝ) / (a.mid : ℝ) - ((Int.ediv (scaleInt * scaleInt) a.mid : ℤ) : ℝ))
  push_cast at h1 h2 h3 htri ⊢; linarith

lemma RBall.abs_lt_rat {a : RBall} {x : ℝ} (hx : a.Contains x) {u : ℤ} {v : ℕ} (hv : 0 < v)
    (hc : ((a.mid.natAbs + a.rad : ℕ) : ℤ) * (v : ℤ) < u * scaleInt) : |x| < (u : ℝ) / (v : ℝ) := by
  unfold RBall.Contains at hx
  have hs := scale_pos
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have h1 : (scale : ℝ) * |x| ≤ |(a.mid : ℝ)| + (a.rad : ℝ) := by
    have := abs_sub_abs_le_abs_sub ((scale : ℝ) * x) (a.mid : ℝ)
    rw [abs_mul, abs_of_pos hs] at this
    linarith
  have hcR : (|(a.mid : ℝ)| + (a.rad : ℝ)) * (v : ℝ) < (u : ℝ) * (scale : ℝ) := by
    have : (((a.mid.natAbs + a.rad : ℕ) : ℤ) * (v : ℤ) : ℝ) < ((u * scaleInt : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at this; rw [scaleInt_cast] at this; exact this
  rw [lt_div_iff₀ hvR]
  nlinarith

lemma RBall.gt_rat {a : RBall} {x : ℝ} (hx : a.Contains x) {u : ℤ} {v : ℕ} (hv : 0 < v)
    (hc : u * scaleInt < (a.mid - (a.rad : ℤ)) * (v : ℤ)) : (u : ℝ) / (v : ℝ) < x := by
  have hs := scale_pos
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hlo : (a.mid : ℝ) - (a.rad : ℝ) ≤ (scale : ℝ) * x := by linarith [(abs_le.mp hx).1]
  have hcR : (u : ℝ) * (scale : ℝ) < ((a.mid : ℝ) - (a.rad : ℝ)) * (v : ℝ) := by
    have : ((u * scaleInt : ℤ) : ℝ) < (((a.mid - (a.rad : ℤ)) * (v : ℤ) : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at this; rw [scaleInt_cast] at this; exact this
  rw [div_lt_iff₀ hvR]; nlinarith

lemma RBall.lt_rat {a : RBall} {x : ℝ} (hx : a.Contains x) {u : ℤ} {v : ℕ} (hv : 0 < v)
    (hc : (a.mid + (a.rad : ℤ)) * (v : ℤ) < u * scaleInt) : x < (u : ℝ) / (v : ℝ) := by
  have hs := scale_pos
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hhi : (scale : ℝ) * x ≤ (a.mid : ℝ) + (a.rad : ℝ) := by linarith [(abs_le.mp hx).2]
  have hcR : ((a.mid : ℝ) + (a.rad : ℝ)) * (v : ℝ) < (u : ℝ) * (scale : ℝ) := by
    have : (((a.mid + (a.rad : ℤ)) * (v : ℤ) : ℤ) : ℝ) < ((u * scaleInt : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at this; rw [scaleInt_cast] at this; exact this
  rw [lt_div_iff₀ hvR]; nlinarith

-- Complex ball with unified radius!
structure CBall where
  re : ℤ
  im : ℤ
  rad : ℕ
  deriving DecidableEq, Repr

def CBall.reBall (a : CBall) : RBall := ⟨a.re, a.rad⟩
def CBall.imBall (a : CBall) : RBall := ⟨a.im, a.rad⟩

def CBall.Contains (a : CBall) (z : ℂ) : Prop :=
  a.reBall.Contains z.re ∧ a.imBall.Contains z.im

lemma CBall.contains_re {a : CBall} {z : ℂ} (h : a.Contains z) : a.reBall.Contains z.re := h.1
lemma CBall.contains_im {a : CBall} {z : ℂ} (h : a.Contains z) : a.imBall.Contains z.im := h.2

def CBall.ofRBall (r i : RBall) : CBall := ⟨r.mid, i.mid, max r.rad i.rad⟩
lemma CBall.contains_ofRBall {r i : RBall} {z : ℂ} (hr : r.Contains z.re) (hi : i.Contains z.im) :
    (CBall.ofRBall r i).Contains z := by
  refine ⟨hr.trans ?_, hi.trans ?_⟩ <;> exact_mod_cast (by first | exact le_max_left _ _ | exact le_max_right _ _)

def CBall.zero : CBall := ⟨0, 0, 0⟩
def CBall.one : CBall := ⟨scaleInt, 0, 0⟩
lemma CBall.contains_zero : CBall.zero.Contains 0 := by
  simp [CBall.Contains, CBall.reBall, CBall.imBall, RBall.Contains, CBall.zero]
lemma CBall.contains_one : CBall.one.Contains 1 := by
  simp [CBall.Contains, CBall.reBall, CBall.imBall, RBall.Contains, CBall.one, scaleInt_cast]

def CBall.add (a b : CBall) : CBall := ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩
def CBall.sub (a b : CBall) : CBall := ⟨a.re - b.re, a.im - b.im, a.rad + b.rad⟩
def CBall.neg (a : CBall) : CBall := ⟨-a.re, -a.im, a.rad⟩
def CBall.conj (a : CBall) : CBall := ⟨a.re, -a.im, a.rad⟩

lemma CBall.contains_add {a b : CBall} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w) :
    (a.add b).Contains (z + w) := by
  exact ⟨RBall.contains_add hz.1 hw.1, RBall.contains_add hz.2 hw.2⟩
lemma CBall.contains_neg {a : CBall} {z : ℂ} (hz : a.Contains z) : a.neg.Contains (-z) := by
  exact ⟨RBall.contains_neg hz.1, RBall.contains_neg hz.2⟩
lemma CBall.contains_sub {a b : CBall} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w) :
    (a.sub b).Contains (z - w) := by
  exact ⟨by simpa only [CBall.sub, CBall.reBall, RBall.sub, Complex.sub_re] using RBall.contains_sub hz.1 hw.1,
         by simpa only [CBall.sub, CBall.imBall, RBall.sub, Complex.sub_im] using RBall.contains_sub hz.2 hw.2⟩
lemma CBall.contains_conj {a : CBall} {z : ℂ} (hz : a.Contains z) : a.conj.Contains (starRingEnd ℂ z) := by
  exact ⟨hz.1, RBall.contains_neg hz.2⟩

def CBall.scaleRat (a : CBall) (num : ℤ) (den : ℕ) : CBall :=
  ⟨Int.ediv (a.re * num) (den : ℤ), Int.ediv (a.im * num) (den : ℤ),
   (num.natAbs * a.rad + den - 1) / den + 1⟩

lemma CBall.contains_scaleRat {a : CBall} {z : ℂ} (hz : a.Contains z) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (a.scaleRat num den).Contains ((((num : ℝ) / (den : ℝ) : ℝ) : ℂ) * z) := by
  constructor
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      CBall.scaleRat, CBall.reBall, RBall.scaleRat] using RBall.contains_scaleRat hz.1 num hd
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      CBall.scaleRat, CBall.imBall, RBall.scaleRat] using RBall.contains_scaleRat hz.2 num hd

def CBall.mul (a b : CBall) : CBall :=
  let aa := a.re.natAbs + a.im.natAbs
  let bb := b.re.natAbs + b.im.natAbs
  let err := aa * b.rad + bb * a.rad + 2 * (a.rad * b.rad)
  ⟨Int.ediv (a.re * b.re - a.im * b.im) scaleInt,
   Int.ediv (a.re * b.im + a.im * b.re) scaleInt,
   (err + scale - 1) / scale + 1⟩

lemma CBall.contains_mul {a b : CBall} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w) :
    (a.mul b).Contains (z * w) := by
  have hs := scale_pos
  have h1 := abs_ediv_sub_le_one (a.re * b.re - a.im * b.im) (d := scaleInt) scaleInt_pos.ne'
  have h2 := abs_ediv_sub_le_one (a.re * b.im + a.im * b.re) (d := scaleInt) scaleInt_pos.ne'
  set δxr := (scale : ℝ) * z.re - a.re; set δxi := (scale : ℝ) * z.im - a.im
  set δyr := (scale : ℝ) * w.re - b.re; set δyi := (scale : ℝ) * w.im - b.im
  have har := abs_int_cast_natAbs a.re
  have hai := abs_int_cast_natAbs a.im
  have hbr := abs_int_cast_natAbs b.re
  have hbi := abs_int_cast_natAbs b.im
  have hceil := ceil_div_le
    ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad))
    (by norm_num [scale] : (0 : ℕ) < scale)
  constructor
  · unfold CBall.mul CBall.reBall RBall.Contains; dsimp only; simp only [Complex.mul_re]
    have hmul_id : (scale : ℝ) ^ 2 * (z.re * w.re - z.im * w.im) - ((a.re : ℝ) * b.re - a.im * b.im) =
        (a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi) := by
      dsimp [δxr, δxi, δyr, δyi]; ring
    have heq : (scale : ℝ) * (z.re * w.re - z.im * w.im) - ((Int.ediv (a.re * b.re - a.im * b.im) scaleInt : ℤ) : ℝ) =
        ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / (scale : ℝ) +
        (((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.re * b.re - a.im * b.im) scaleInt : ℤ) : ℝ)) := by
      rw [← hmul_id]; push_cast; rw [scaleInt_cast]; field_simp [hs.ne']; ring
    rw [heq]
    have hnum : |(a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
      have s1 : |(a.re : ℝ) * δyr| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg _)
      have s2 : |(b.re : ℝ) * δxr| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg _)
      have s3 : |δxr * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.1 hw.1 (abs_nonneg _) (Nat.cast_nonneg _)
      have s4 : |(a.im : ℝ) * δyi| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg _)
      have s5 : |(b.im : ℝ) * δxi| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg _)
      have s6 : |δxi * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.2 hw.2 (abs_nonneg _) (Nat.cast_nonneg _)
      have t := (abs_sub ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr) ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
      push_cast; linarith
    have hdiv : |((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / (scale : ℝ)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) / (scale : ℝ) := by
      rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hnum hs.le
    have htri := abs_add_le
      (((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / (scale : ℝ))
      (((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.re * b.re - a.im * b.im) scaleInt : ℤ) : ℝ))
    push_cast at h1 hdiv hceil htri ⊢; linarith
  · unfold CBall.mul CBall.imBall RBall.Contains; dsimp only; simp only [Complex.mul_im]
    have hmul_id : (scale : ℝ) ^ 2 * (z.re * w.im + z.im * w.re) - ((a.re : ℝ) * b.im + a.im * b.re) =
        (a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr) := by
      dsimp [δxr, δxi, δyr, δyi]; ring
    have heq : (scale : ℝ) * (z.re * w.im + z.im * w.re) - ((Int.ediv (a.re * b.im + a.im * b.re) scaleInt : ℤ) : ℝ) =
        ((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / (scale : ℝ) +
        (((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.re * b.im + a.im * b.re) scaleInt : ℤ) : ℝ)) := by
      rw [← hmul_id]; push_cast; rw [scaleInt_cast]; field_simp [hs.ne']; ring
    rw [heq]
    have hnum : |(a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
      have s1 : |(a.re : ℝ) * δyi| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg _)
      have s2 : |(b.im : ℝ) * δxr| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg _)
      have s3 : |δxr * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.1 hw.2 (abs_nonneg _) (Nat.cast_nonneg _)
      have s4 : |(a.im : ℝ) * δyr| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg _)
      have s5 : |(b.re : ℝ) * δxi| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg _)
      have s6 : |δxi * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.2 hw.1 (abs_nonneg _) (Nat.cast_nonneg _)
      have t := (abs_add_le ((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi) ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
      push_cast; linarith
    have hdiv : |((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / (scale : ℝ)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) / (scale : ℝ) := by
      rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hnum hs.le
    have htri := abs_add_le
      (((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / (scale : ℝ))
      (((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (scaleInt : ℝ) - ((Int.ediv (a.re * b.im + a.im * b.re) scaleInt : ℤ) : ℝ))
    push_cast at h2 hdiv hceil htri ⊢; linarith

def CBall.mulReal (a : CBall) (r : RBall) : CBall :=
  CBall.ofRBall (a.reBall.mul r) (a.imBall.mul r)

-- Fused (a * b) / den with precomputed scD = scale * den (1 division instead of 2!)
def CBall.mulDivScaled (a b : CBall) (scD : Nat) (scDI : Int) : CBall :=
  let aa := a.re.natAbs + a.im.natAbs
  let bb := b.re.natAbs + b.im.natAbs
  let err := aa * b.rad + bb * a.rad + 2 * (a.rad * b.rad)
  ⟨Int.ediv (a.re * b.re - a.im * b.im) scDI,
   Int.ediv (a.re * b.im + a.im * b.re) scDI,
   (err + scD - 1) / scD + 1⟩

lemma CBall.contains_mulDivScaled {a b : CBall} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w)
    {den : ℕ} (hden : 0 < den) :
    (CBall.mulDivScaled a b (scale * den) ((scale * den : ℕ) : ℤ)).Contains
      ((z * w) / (den : ℂ)) := by
  have hs := scale_pos
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hsd_pos : 0 < scale * den := Nat.mul_pos (by norm_num [scale]) hden
  have hsdR : (0 : ℝ) < ((scale * den : ℕ) : ℝ) := by exact_mod_cast hsd_pos
  have hsdI_ne : ((scale * den : ℕ) : ℤ) ≠ 0 := by omega
  have h1 := abs_ediv_sub_le_one (a.re * b.re - a.im * b.im) (d := ((scale * den : ℕ) : ℤ)) hsdI_ne
  have h2 := abs_ediv_sub_le_one (a.re * b.im + a.im * b.re) (d := ((scale * den : ℕ) : ℤ)) hsdI_ne
  set δxr := (scale : ℝ) * z.re - a.re; set δxi := (scale : ℝ) * z.im - a.im
  set δyr := (scale : ℝ) * w.re - b.re; set δyi := (scale : ℝ) * w.im - b.im
  have har := abs_int_cast_natAbs a.re
  have hai := abs_int_cast_natAbs a.im
  have hbr := abs_int_cast_natAbs b.re
  have hbi := abs_int_cast_natAbs b.im
  have hceil := ceil_div_le
    ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) hsd_pos
  constructor
  · unfold CBall.mulDivScaled CBall.reBall RBall.Contains; dsimp only
    rw [show (z * w) / (den : ℂ) = (z * w) / ((den : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.mul_re]
    have hmul_id : (scale : ℝ) ^ 2 * (z.re * w.re - z.im * w.im) - ((a.re : ℝ) * b.re - a.im * b.im) =
        (a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi) := by
      dsimp [δxr, δxi, δyr, δyi]; ring
    have heq : (scale : ℝ) * ((z.re * w.re - z.im * w.im) / (den : ℝ)) -
          ((Int.ediv (a.re * b.re - a.im * b.im) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ) =
        ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / ((scale * den : ℕ) : ℝ) +
        (((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (((scale * den : ℕ) : ℤ) : ℝ) -
          ((Int.ediv (a.re * b.re - a.im * b.im) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ)) := by
      rw [← hmul_id]; push_cast; field_simp [hs.ne', hdR.ne']; ring
    rw [heq]
    have hnum : |(a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
      have s1 : |(a.re : ℝ) * δyr| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg _)
      have s2 : |(b.re : ℝ) * δxr| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg _)
      have s3 : |δxr * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.1 hw.1 (abs_nonneg _) (Nat.cast_nonneg _)
      have s4 : |(a.im : ℝ) * δyi| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg _)
      have s5 : |(b.im : ℝ) * δxi| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg _)
      have s6 : |δxi * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.2 hw.2 (abs_nonneg _) (Nat.cast_nonneg _)
      have t := (abs_sub ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr) ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
      push_cast; linarith
    have hdiv : |((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / ((scale * den : ℕ) : ℝ)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) / ((scale * den : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hsdR]; exact div_le_div_of_nonneg_right hnum hsdR.le
    have htri := abs_add_le
      (((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)) / ((scale * den : ℕ) : ℝ))
      (((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (((scale * den : ℕ) : ℤ) : ℝ) -
        ((Int.ediv (a.re * b.re - a.im * b.im) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ))
    push_cast at h1 hdiv hceil htri ⊢; linarith
  · unfold CBall.mulDivScaled CBall.imBall RBall.Contains; dsimp only
    rw [show (z * w) / (den : ℂ) = (z * w) / ((den : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.mul_im]
    have hmul_id : (scale : ℝ) ^ 2 * (z.re * w.im + z.im * w.re) - ((a.re : ℝ) * b.im + a.im * b.re) =
        (a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr) := by
      dsimp [δxr, δxi, δyr, δyi]; ring
    have heq : (scale : ℝ) * ((z.re * w.im + z.im * w.re) / (den : ℝ)) -
          ((Int.ediv (a.re * b.im + a.im * b.re) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ) =
        ((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / ((scale * den : ℕ) : ℝ) +
        (((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (((scale * den : ℕ) : ℤ) : ℝ) -
          ((Int.ediv (a.re * b.im + a.im * b.re) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ)) := by
      rw [← hmul_id]; push_cast; field_simp [hs.ne', hdR.ne']; ring
    rw [heq]
    have hnum : |(a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
      have s1 : |(a.re : ℝ) * δyi| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg _)
      have s2 : |(b.im : ℝ) * δxr| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg _)
      have s3 : |δxr * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.1 hw.2 (abs_nonneg _) (Nat.cast_nonneg _)
      have s4 : |(a.im : ℝ) * δyr| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg _)
      have s5 : |(b.re : ℝ) * δxi| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg _)
      have s6 : |δxi * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul hz.2 hw.1 (abs_nonneg _) (Nat.cast_nonneg _)
      have t := (abs_add_le ((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi) ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
      push_cast; linarith
    have hdiv : |((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / ((scale * den : ℕ) : ℝ)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) / ((scale * den : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hsdR]; exact div_le_div_of_nonneg_right hnum hsdR.le
    have htri := abs_add_le
      (((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)) / ((scale * den : ℕ) : ℝ))
      (((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (((scale * den : ℕ) : ℤ) : ℝ) -
        ((Int.ediv (a.re * b.im + a.im * b.re) ((scale * den : ℕ) : ℤ) : ℤ) : ℝ))
    push_cast at h2 hdiv hceil htri ⊢; linarith

lemma CBall.contains_mulReal {a : CBall} {r : RBall} {z : ℂ} {t : ℝ} (hz : a.Contains z) (hr : r.Contains t) :
    (a.mulReal r).Contains (z * (t : ℂ)) := by
  apply CBall.contains_ofRBall
  · simpa [Complex.mul_re] using RBall.contains_mul hz.1 hr
  · simpa [Complex.mul_im] using RBall.contains_mul hz.2 hr

-- Strict forcing helpers (match first so `a` is reduced ONCE to constructor, then fields forced!)
def forceRBall (a : RBall) (k : RBall → α) : α :=
  match a with
  | ⟨m, r⟩ => forceInt m fun m' => forceNat r fun r' => k ⟨m', r'⟩

def forceCBall (a : CBall) (k : CBall → α) : α :=
  match a with
  | ⟨re, im, rad⟩ => forceInt re fun r => forceInt im fun i => forceNat rad fun d => k ⟨r, i, d⟩

def forceCBallPair (p : CBall × CBall) (k : CBall × CBall → α) : α :=
  match p with
  | (a, b) => forceCBall a fun a' => forceCBall b fun b' => k (a', b')

def forceRBallList : List RBall → (List RBall → α) → α
  | [], k => k []
  | a :: as, k => forceRBall a fun a' => forceRBallList as fun as' => k (a' :: as')

def forceCBallList : List CBall → (List CBall → α) → α
  | [], k => k []
  | a :: as, k => forceCBall a fun a' => forceCBallList as fun as' => k (a' :: as')

def forceCBallPairList : List (CBall × CBall) → (List (CBall × CBall) → α) → α
  | [], k => k []
  | p :: ps, k => forceCBallPair p fun p' => forceCBallPairList ps fun ps' => k (p' :: ps')

lemma forceRBall_eq (a : RBall) (k : RBall → α) : forceRBall a k = k a := by
  cases a; simp only [forceRBall, forceInt_eq, forceNat_eq]

lemma forceCBall_eq (a : CBall) (k : CBall → α) : forceCBall a k = k a := by
  cases a; simp only [forceCBall, forceInt_eq, forceNat_eq]

lemma forceCBallPair_eq (p : CBall × CBall) (k : CBall × CBall → α) : forceCBallPair p k = k p := by
  cases p; simp only [forceCBallPair, forceCBall_eq]

lemma forceRBallList_eq (xs : List RBall) (k : List RBall → α) : forceRBallList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih => simp only [forceRBallList, forceRBall_eq, ih]

lemma forceCBallList_eq (xs : List CBall) (k : List CBall → α) : forceCBallList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih => simp only [forceCBallList, forceCBall_eq, ih]

lemma forceCBallPairList_eq (ps : List (CBall × CBall)) (k : List (CBall × CBall) → α) : forceCBallPairList ps k = k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih => simp only [forceCBallPairList, forceCBallPair_eq, ih]

lemma of_force {α : Type*} {f : α → (α → Bool) → Bool} (heq : ∀ x k, f x k = k x)
    {x : α} {k : α → Bool} (h : f x k = true) {P : Prop}
    (hk : ∀ y, y = x → k y = true → P) : P :=
  hk x rfl (by rwa [heq] at h)

def CBall.sqIter : Nat → CBall → CBall
  | 0, a => a
  | k + 1, a => forceCBall (a.mul a) fun a2 => CBall.sqIter k a2

lemma CBall.contains_sqIter : ∀ (k : ℕ) {a : CBall} {z : ℂ}, a.Contains z →
    (CBall.sqIter k a).Contains (z ^ (2 ^ k))
  | 0, _, _, hz => by simpa [CBall.sqIter] using hz
  | k + 1, a, z, hz => by
    simp only [CBall.sqIter, forceCBall_eq]
    have ih := CBall.contains_sqIter k (CBall.contains_mul hz hz)
    convert ih using 1
    rw [← sq, ← pow_mul, mul_comm 2, pow_succ]

def CBall.powBin : CBall → Nat → CBall
  | _, 0 => CBall.one
  | a, n + 1 =>
    forceCBall (CBall.powBin a ((n + 1) / 2)) fun half =>
    forceCBall (half.mul half) fun sq =>
      if (n + 1) % 2 = 0 then sq else sq.mul a
termination_by _ n => n

lemma CBall.contains_powBin {a : CBall} {z : ℂ} (hz : a.Contains z) :
    ∀ n : ℕ, (a.powBin n).Contains (z ^ n)
  | 0 => by simpa [CBall.powBin] using CBall.contains_one
  | n + 1 => by
    rw [CBall.powBin]
    simp only [forceCBall_eq]
    have ih := CBall.contains_powBin hz ((n + 1) / 2)
    have hsq := CBall.contains_mul ih ih
    split_ifs with hev
    · have hk : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      simpa [← pow_add, hk] using hsq
    · have hk : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      have hmul := CBall.contains_mul hsq hz
      simpa [← pow_add, ← pow_succ, hk] using hmul
termination_by n => n

-- Verified complex exponential via scaling by 2^k and M-term Taylor sum (strictly forced!)
def CBall.taylorExpAux (u : CBall) : Nat → Nat → CBall → CBall → CBall
  | 0, _, acc, _ => acc
  | rem + 1, step, acc, term =>
    forceCBall ((term.mul u).scaleRat 1 step) fun term1 =>
    forceCBall (acc.add term1) fun acc1 =>
      CBall.taylorExpAux u rem (step + 1) acc1 term1

lemma CBall.taylorExpAux_contains {u : CBall} {w : ℂ} (hu : u.Contains w) :
    ∀ (rem step : ℕ) (acc term : CBall),
      acc.Contains (∑ k ∈ Finset.range step, w ^ k / (k.factorial : ℂ)) →
      term.Contains (w ^ (step - 1) / ((step - 1).factorial : ℂ)) →
      1 ≤ step →
      (CBall.taylorExpAux u rem step acc term).Contains
        (∑ k ∈ Finset.range (step + rem), w ^ k / (k.factorial : ℂ))
  | 0, step, acc, _, hacc, _, _ => by simpa [CBall.taylorExpAux] using hacc
  | rem + 1, step, acc, term, hacc, hterm, hstep => by
    unfold CBall.taylorExpAux
    simp only [forceCBall_eq]
    have hterm1 : ((term.mul u).scaleRat 1 step).Contains (w ^ step / (step.factorial : ℂ)) := by
      have hm := CBall.contains_scaleRat (CBall.contains_mul hterm hu) 1 (by omega : 0 < step)
      convert hm using 1
      cases step with
      | zero => omega
      | succ s =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul, Complex.ofReal_div,
          Complex.ofReal_natCast, Int.cast_one, Complex.ofReal_one]
        ring
    have hacc1 : (acc.add ((term.mul u).scaleRat 1 step)).Contains
        (∑ k ∈ Finset.range (step + 1), w ^ k / (k.factorial : ℂ)) := by
      rw [Finset.sum_range_succ]
      exact CBall.contains_add hacc hterm1
    have ih := CBall.taylorExpAux_contains hu rem (step + 1) _ _ hacc1
      (by simpa only [Nat.add_sub_cancel] using hterm1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

def CBall.normBound (u : CBall) : Nat :=
  u.re.natAbs + u.im.natAbs + 2 * u.rad

lemma CBall.norm_le_normBound {u : CBall} {w : ℂ} (hu : u.Contains w) :
    ‖w‖ ≤ (u.normBound : ℝ) / (scale : ℝ) := by
  have hs := scale_pos
  rw [le_div_iff₀ hs]
  have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have har := abs_int_cast_natAbs u.re
  have hai := abs_int_cast_natAbs u.im
  have hre0 : |(scale : ℝ) * w.re - (u.re : ℝ)| ≤ (u.rad : ℝ) := hu.1
  have him0 : |(scale : ℝ) * w.im - (u.im : ℝ)| ≤ (u.rad : ℝ) := hu.2
  have hre : (scale : ℝ) * |w.re| ≤ (u.re.natAbs : ℝ) + (u.rad : ℝ) := by
    have := abs_sub_abs_le_abs_sub ((scale : ℝ) * w.re) (u.re : ℝ)
    rw [abs_mul, abs_of_pos hs, har] at this; linarith
  have him : (scale : ℝ) * |w.im| ≤ (u.im.natAbs : ℝ) + (u.rad : ℝ) := by
    have := abs_sub_abs_le_abs_sub ((scale : ℝ) * w.im) (u.im : ℝ)
    rw [abs_mul, abs_of_pos hs, hai] at this; linarith
  unfold CBall.normBound; push_cast
  nlinarith

def CBall.exp (w : CBall) (kHalves nTerms : Nat) : CBall :=
  forceCBall (w.scaleRat 1 (2 ^ kHalves)) fun u =>
  forceCBall (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one) fun taylor =>
  let r := u.normBound
  let num := 2 * r ^ nTerms
  let den := scale ^ (nTerms - 1) * nTerms.factorial
  let tailRad := (num + den - 1) / den
  forceNat (taylor.rad + tailRad) fun rad1 =>
    (⟨taylor.re, taylor.im, rad1⟩ : CBall).powBin (2 ^ kHalves)

lemma CBall.contains_exp {w : CBall} {z : ℂ} (hw : w.Contains z) (kHalves nTerms : Nat)
    (hn : 1 ≤ nTerms) (hsmall : 2 * (w.scaleRat 1 (2 ^ kHalves)).normBound ≤ scale) :
    (w.exp kHalves nTerms).Contains (Complex.exp z) := by
  unfold CBall.exp
  simp only [forceCBall_eq, forceNat_eq]
  set u := w.scaleRat 1 (2 ^ kHalves)
  set ζ : ℂ := (((1 : ℝ) / ((2 ^ kHalves : ℕ) : ℝ) : ℝ) : ℂ) * z
  have hu : u.Contains ζ := by
    simpa [u, ζ] using CBall.contains_scaleRat hw 1 (by positivity : (0 : ℕ) < 2 ^ kHalves)
  have ht0 : CBall.one.Contains (∑ k ∈ Finset.range 1, ζ ^ k / (k.factorial : ℂ)) := by
    simpa using CBall.contains_one
  have ht1 : CBall.one.Contains (ζ ^ (1 - 1) / ((1 - 1).factorial : ℂ)) := by
    simpa using CBall.contains_one
  have htay := CBall.taylorExpAux_contains hu (nTerms - 1) 1 CBall.one CBall.one ht0 ht1 le_rfl
  rw [show 1 + (nTerms - 1) = nTerms by omega] at htay
  have hnorm : ‖ζ‖ ≤ (u.normBound : ℝ) / (scale : ℝ) := CBall.norm_le_normBound hu
  have hhalf : ‖ζ‖ ≤ 1 / 2 := by
    have hsmR : 2 * (u.normBound : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hsmall
    have hs := scale_pos
    exact hnorm.trans ((div_le_iff₀ hs).mpr (by linarith))
  have hexp_err := Complex.exp_bound (x := ζ) (n := nTerms) (by linarith : ‖ζ‖ ≤ 1) hn
  -- Actually exp_bound gives ‖exp ζ - ∑_{k<n} ζ^k/k!‖ ≤ ‖ζ‖^n * ((n+1)/(n! * n)) ≤ 2 * ‖ζ‖^n / n!
  have herr2 : ‖Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)‖ ≤
      2 * ((u.normBound : ℝ) / (scale : ℝ)) ^ nTerms / (nTerms.factorial : ℝ) := by
    have hfrac : ((nTerms.succ : ℝ) / ((nTerms.factorial : ℝ) * (nTerms : ℝ))) ≤ 2 / (nTerms.factorial : ℝ) := by
      have hn1 : (1 : ℝ) ≤ nTerms := by exact_mod_cast hn
      have hfpos : (0 : ℝ) < nTerms.factorial := by positivity
      rw [div_le_div_iff₀ (by positivity) hfpos]
      push_cast; nlinarith
    calc _ ≤ ‖ζ‖ ^ nTerms * ((nTerms.succ : ℝ) / ((nTerms.factorial : ℝ) * (nTerms : ℝ))) := hexp_err
      _ ≤ ((u.normBound : ℝ) / (scale : ℝ)) ^ nTerms * (2 / (nTerms.factorial : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm nTerms) hfrac (by positivity) (by positivity)
      _ = _ := by ring
  have hbase : (⟨(CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).re,
      (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).im,
      (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).rad +
        (2 * u.normBound ^ nTerms + scale ^ (nTerms - 1) * nTerms.factorial - 1) /
          (scale ^ (nTerms - 1) * nTerms.factorial)⟩ : CBall).Contains (Complex.exp ζ) := by
    have hs := scale_pos
    have hden_pos : 0 < scale ^ (nTerms - 1) * nTerms.factorial := by
      exact Nat.mul_pos (pow_pos (by norm_num [scale]) _) (Nat.factorial_pos _)
    have hceil := ceil_div_le (2 * u.normBound ^ nTerms) hden_pos
    have hsc_err : (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)‖ ≤
        (((2 * u.normBound ^ nTerms + scale ^ (nTerms - 1) * nTerms.factorial - 1) /
          (scale ^ (nTerms - 1) * nTerms.factorial) : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left herr2 hs.le
      have hrew : (scale : ℝ) * (2 * ((u.normBound : ℝ) / (scale : ℝ)) ^ nTerms / (nTerms.factorial : ℝ)) =
          ((2 * u.normBound ^ nTerms : ℕ) : ℝ) / ((scale ^ (nTerms - 1) * nTerms.factorial : ℕ) : ℝ) := by
        rw [div_pow]
        have hp : (scale : ℝ) ^ nTerms = (scale : ℝ) * (scale : ℝ) ^ (nTerms - 1) := by
          conv_lhs => rw [show nTerms = (nTerms - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hp]; push_cast; field_simp [hs.ne']
      exact (hmul.trans_eq hrew).trans hceil
    constructor
    · unfold CBall.reBall RBall.Contains; dsimp only
      have hre := (Complex.abs_re_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)))
      rw [Complex.sub_re] at hre
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re))
        ((scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re -
          (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).re)
      have heq : (scale : ℝ) * (Complex.exp ζ).re - (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).re =
          (scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re) +
          ((scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re -
            (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).re) := by ring
      rw [heq]; push_cast
      have hre' : |(scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hre hs.le
      have ht1' : |(scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).re -
          (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).re| ≤
          ((CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).rad : ℝ) := htay.1
      linarith
    · unfold CBall.imBall RBall.Contains; dsimp only
      have him := (Complex.abs_im_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)))
      rw [Complex.sub_im] at him
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im))
        ((scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im -
          (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).im)
      have heq : (scale : ℝ) * (Complex.exp ζ).im - (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).im =
          (scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im) +
          ((scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im -
            (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).im) := by ring
      rw [heq]; push_cast
      have him' : |(scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left him hs.le
      have ht2' : |(scale : ℝ) * (∑ k ∈ Finset.range nTerms, ζ ^ k / (k.factorial : ℂ)).im -
          (CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).im| ≤
          ((CBall.taylorExpAux u (nTerms - 1) 1 CBall.one CBall.one).rad : ℝ) := htay.2
      linarith
  have hpow := CBall.contains_powBin hbase (2 ^ kHalves)
  rw [← Complex.exp_nat_mul] at hpow
  convert hpow using 2
  dsimp [ζ]; push_cast
  have h2ne : ((2 : ℂ) ^ kHalves) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2ne]

-- Ultra-fast complex exponential: 15-term Taylor + structural sqIter + constant tailRad = 1 (when |u| <= 1/5)!
def CBall.expFast (w : CBall) (kHalves : Nat) : CBall :=
  forceCBall (w.scaleRat 1 (2 ^ kHalves)) fun u =>
  forceCBall (CBall.taylorExpAux u 14 1 CBall.one CBall.one) fun taylor =>
    CBall.sqIter kHalves ⟨taylor.re, taylor.im, taylor.rad + 1⟩

lemma CBall.contains_expFast {w : CBall} {z : ℂ} (hw : w.Contains z) (kHalves : Nat)
    (hsmall : 5 * (w.scaleRat 1 (2 ^ kHalves)).normBound ≤ scale) :
    (w.expFast kHalves).Contains (Complex.exp z) := by
  unfold CBall.expFast
  simp only [forceCBall_eq]
  set u := w.scaleRat 1 (2 ^ kHalves)
  set ζ : ℂ := (((1 : ℝ) / ((2 ^ kHalves : ℕ) : ℝ) : ℝ) : ℂ) * z
  have hu : u.Contains ζ := by
    simpa [u, ζ] using CBall.contains_scaleRat hw 1 (by positivity : (0 : ℕ) < 2 ^ kHalves)
  have ht0 : CBall.one.Contains (∑ k ∈ Finset.range 1, ζ ^ k / (k.factorial : ℂ)) := by
    simpa using CBall.contains_one
  have ht1 : CBall.one.Contains (ζ ^ (1 - 1) / ((1 - 1).factorial : ℂ)) := by
    simpa using CBall.contains_one
  have htay := CBall.taylorExpAux_contains hu 14 1 CBall.one CBall.one ht0 ht1 le_rfl
  have hnorm : ‖ζ‖ ≤ (u.normBound : ℝ) / (scale : ℝ) := CBall.norm_le_normBound hu
  have h5 : ‖ζ‖ ≤ 1 / 5 := by
    have hsmR : 5 * (u.normBound : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hsmall
    have hs := scale_pos
    exact hnorm.trans ((div_le_iff₀ hs).mpr (by linarith))
  have hexp_err := Complex.exp_bound (x := ζ) (n := 15) (by linarith : ‖ζ‖ ≤ 1) (by norm_num)
  have hsc_err : (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)‖ ≤ 1 := by
    have hs := scale_pos
    have h1 : ‖Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)‖ ≤
        (1 / 5 : ℝ) ^ 15 * ((15 + 1 : ℕ) / ((15 : ℕ).factorial * (15 : ℕ))) :=
      hexp_err.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h5 15) (by positivity))
    calc (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)‖
        ≤ (scale : ℝ) * ((1 / 5 : ℝ) ^ 15 * ((15 + 1 : ℕ) / ((15 : ℕ).factorial * (15 : ℕ)))) :=
          mul_le_mul_of_nonneg_left h1 hs.le
      _ ≤ 1 := by norm_num [scale, Nat.factorial]
  have hbase : (⟨(CBall.taylorExpAux u 14 1 CBall.one CBall.one).re,
      (CBall.taylorExpAux u 14 1 CBall.one CBall.one).im,
      (CBall.taylorExpAux u 14 1 CBall.one CBall.one).rad + 1⟩ : CBall).Contains (Complex.exp ζ) := by
    have hs := scale_pos
    constructor
    · unfold CBall.reBall RBall.Contains; dsimp only
      have hre := Complex.abs_re_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ))
      rw [Complex.sub_re] at hre
      have heq : (scale : ℝ) * (Complex.exp ζ).re - (CBall.taylorExpAux u 14 1 CBall.one CBall.one).re =
          (scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re) +
          ((scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re -
            (CBall.taylorExpAux u 14 1 CBall.one CBall.one).re) := by ring
      rw [heq]; push_cast
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re))
        ((scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re -
          (CBall.taylorExpAux u 14 1 CBall.one CBall.one).re)
      have hre' : |(scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hre hs.le
      have ht1' : |(scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).re -
          (CBall.taylorExpAux u 14 1 CBall.one CBall.one).re| ≤
          ((CBall.taylorExpAux u 14 1 CBall.one CBall.one).rad : ℝ) := htay.1
      linarith
    · unfold CBall.imBall RBall.Contains; dsimp only
      have him := Complex.abs_im_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ))
      rw [Complex.sub_im] at him
      have heq : (scale : ℝ) * (Complex.exp ζ).im - (CBall.taylorExpAux u 14 1 CBall.one CBall.one).im =
          (scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im) +
          ((scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im -
            (CBall.taylorExpAux u 14 1 CBall.one CBall.one).im) := by ring
      rw [heq]; push_cast
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im))
        ((scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im -
          (CBall.taylorExpAux u 14 1 CBall.one CBall.one).im)
      have him' : |(scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left him hs.le
      have ht2' : |(scale : ℝ) * (∑ k ∈ Finset.range 15, ζ ^ k / (k.factorial : ℂ)).im -
          (CBall.taylorExpAux u 14 1 CBall.one CBall.one).im| ≤
          ((CBall.taylorExpAux u 14 1 CBall.one CBall.one).rad : ℝ) := htay.2
      linarith
  have hpow := CBall.contains_sqIter kHalves hbase
  rw [← Complex.exp_nat_mul] at hpow
  convert hpow using 2
  dsimp [ζ]; push_cast
  have h2ne : ((2 : ℂ) ^ kHalves) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2ne]

-- STRICT O(1)-MEMORY REAL-PART DOT PRODUCT (pattern-match without per-step force -> 18% faster!)
def dotReAux : List CBall → List CBall → Int → Nat → RBall
  | ⟨ar, ai, ad⟩ :: as, ⟨br, bi, bd⟩ :: bs, acc, err =>
    dotReAux as bs (acc + (ar * br - ai * bi))
      (err + ((ar.natAbs + ai.natAbs) * bd + (br.natAbs + bi.natAbs) * ad + 2 * (ad * bd)))
  | _, _, acc, err => ⟨Int.ediv acc scaleInt, (err + scale - 1) / scale + 1⟩

def dotRe (xs ys : List CBall) : RBall := dotReAux xs ys 0 0

lemma dotReAux_spec : ∀ (xs ys : List CBall) (zs ws : List ℂ) (acc : Int) (err : Nat)
    (hl1 : xs.length = zs.length) (hl2 : ys.length = ws.length) (hl3 : xs.length = ys.length),
    (∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega))) →
    (∀ i (h : i < ys.length), (ys[i]).Contains (ws[i]'(by omega))) →
    let res := dotReAux xs ys acc err
    ∀ (prev : ℝ), |(scale : ℝ) ^ 2 * prev - (acc : ℝ)| ≤ (err : ℝ) →
      res.Contains (prev + (List.zipWith (fun z w => (z * w).re) zs ws).sum)
  | [], [], [], [], acc, err, _, _, _, _, _, prev, hprev => by
    simp only [dotReAux, List.zipWith_nil_left, List.sum_nil, add_zero, RBall.Contains]
    have hs := scale_pos
    have h1 := abs_ediv_sub_le_one acc (d := scaleInt) scaleInt_pos.ne'
    have heq : (scale : ℝ) * prev - ((Int.ediv acc scaleInt : ℤ) : ℝ) =
        ((scale : ℝ) ^ 2 * prev - (acc : ℝ)) / (scale : ℝ) +
        ((acc : ℝ) / (scaleInt : ℝ) - ((Int.ediv acc scaleInt : ℤ) : ℝ)) := by
      rw [scaleInt_cast]; field_simp [hs.ne']; ring
    rw [heq]
    have h2 : |((scale : ℝ) ^ 2 * prev - (acc : ℝ)) / (scale : ℝ)| ≤ (err : ℝ) / (scale : ℝ) := by
      rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hprev hs.le
    have h3 := ceil_div_le err (by norm_num [scale] : (0 : ℕ) < scale)
    have htri := abs_add_le (((scale : ℝ) ^ 2 * prev - (acc : ℝ)) / (scale : ℝ))
      ((acc : ℝ) / (scaleInt : ℝ) - ((Int.ediv acc scaleInt : ℤ) : ℝ))
    push_cast at h3 ⊢; linarith
  | a :: as, b :: bs, z :: zs, w :: ws, acc, err, hlen1, hlen2, hlen3, hxs, hys, prev, hprev => by
    simp only [dotReAux, List.zipWith_cons_cons, List.sum_cons]
    have ha : a.Contains z := hxs 0 (by simp)
    have hb : b.Contains w := hys 0 (by simp)
    have hs := scale_pos
    set δxr := (scale : ℝ) * z.re - a.re; set δxi := (scale : ℝ) * z.im - a.im
    set δyr := (scale : ℝ) * w.re - b.re; set δyi := (scale : ℝ) * w.im - b.im
    have har := abs_int_cast_natAbs a.re
    have hai := abs_int_cast_natAbs a.im
    have hbr := abs_int_cast_natAbs b.re
    have hbi := abs_int_cast_natAbs b.im
    have hterm : |(scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ)| ≤
        (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ) =
          (a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi) := by
        simp only [Complex.mul_re]; dsimp [δxr, δxi, δyr, δyi]; push_cast; ring
      rw [heq]
      have s1 : |(a.re : ℝ) * δyr| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _)
      have s2 : |(b.re : ℝ) * δxr| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _)
      have s3 : |δxr * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.1 hb.1 (abs_nonneg _) (Nat.cast_nonneg _)
      have s4 : |(a.im : ℝ) * δyi| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)
      have s5 : |(b.im : ℝ) * δxi| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)
      have s6 : |δxi * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (Nat.cast_nonneg _)
      have t := (abs_sub ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr) ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
      push_cast; linarith
    have hprev1 : |(scale : ℝ) ^ 2 * (prev + (z * w).re) - ((acc + (a.re * b.re - a.im * b.im) : ℤ) : ℝ)| ≤
        ((err + ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (prev + (z * w).re) - ((acc + (a.re * b.re - a.im * b.im) : ℤ) : ℝ) =
          ((scale : ℝ) ^ 2 * prev - (acc : ℝ)) +
          ((scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ)) := by
        push_cast; ring
      rw [heq]
      have htri := (abs_add_le _ _).trans (add_le_add hprev hterm)
      push_cast at htri ⊢; linarith
    simp only [List.length_cons, Nat.succ_inj] at hlen1 hlen2 hlen3
    have ih := dotReAux_spec as bs zs ws _ _ hlen1 hlen2 hlen3
      (fun i hi => hxs (i + 1) (by simpa using hi))
      (fun i hi => hys (i + 1) (by simpa using hi))
      (prev + (z * w).re) hprev1
    simpa [add_assoc] using ih
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _, _, _, _ => by simp at h

lemma dotRe_contains {xs ys : List CBall} {zs ws : List ℂ}
    (hl1 : xs.length = zs.length) (hl2 : ys.length = ws.length) (hl3 : xs.length = ys.length)
    (hxs : ∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega)))
    (hys : ∀ i (h : i < ys.length), (ys[i]).Contains (ws[i]'(by omega))) :
    (dotRe xs ys).Contains ((List.zipWith (fun z w => (z * w).re) zs ws).sum) := by
  have h := dotReAux_spec xs ys zs ws 0 0 hl1 hl2 hl3 hxs hys 0 (by simp)
  simpa [dotRe] using h

-- Verified b = sqrt(3)/2 at 10^20!
def bBall : RBall := ⟨86602540378443864676, 1⟩
lemma bBall_contains : bBall.Contains (Real.sqrt 3 / 2) := by
  unfold RBall.Contains bBall
  dsimp only
  push_cast
  rw [abs_le]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hpos : 0 ≤ (scale : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hsq2 : ((scale : ℝ) * (Real.sqrt 3 / 2)) ^ 2 = (scale : ℝ) ^ 2 * (3 / 4) := by rw [mul_pow, hsq]
  constructor <;> nlinarith [hsq2, hpos,
    show (86602540378443864675 : ℝ) ^ 2 ≤ (scale : ℝ) ^ 2 * (3 / 4) by norm_num [scale],
    show (scale : ℝ) ^ 2 * (3 / 4) ≤ (86602540378443864677 : ℝ) ^ 2 by norm_num [scale]]

-- Verified pi at 10^20 via Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)!
lemma arctan_taylor_error {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1 / 2) (N : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)| ≤
      x ^ (2 * N + 1) / (2 * N + 1) := by
  -- Alternating integral remainder: arctan x = ∫_0^x 1/(1+t^2) dt
  have hgeom : ∀ t : ℝ, 1 / (1 + t ^ 2) - ∑ k ∈ Finset.range N, (-t ^ 2) ^ k =
      (-t ^ 2) ^ N / (1 + t ^ 2) := by
    intro t
    have h1 : 1 + t ^ 2 ≠ 0 := by positivity
    have hsum := geom_sum_mul (-t ^ 2) N
    field_simp [h1]
    nlinarith [hsum]
  have hcont_inv : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hint1 : (∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2)) = Real.arctan x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_arctan t)
      (hcont_inv.intervalIntegrable 0 x)
    simp only [Real.arctan_zero, sub_zero, one_div] at h ⊢
    exact h
  have hint_pow : ∀ n : ℕ, (∫ t in (0 : ℝ)..x, t ^ n) = x ^ (n + 1) / (n + 1 : ℝ) := fun n => by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ => u ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := fun t _ => by
      have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℝ))
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      have heq : ((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1) / ((n : ℝ) + 1) = t ^ n := by
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]
      rwa [heq] at h1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (continuous_pow n) 0 x)
    simp only [zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero] at h
    exact h
  have hint2 : (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-t ^ 2) ^ k) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) 0 x)]
    apply Finset.sum_congr rfl; intro k _
    have hpow : ∀ t : ℝ, (-t ^ 2) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := fun t => by
      rw [show -t ^ 2 = (-1 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]
    simp_rw [hpow]
    rw [intervalIntegral.integral_const_mul, hint_pow]
    push_cast; ring
  have hsub : Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) =
      ∫ t in (0 : ℝ)..x, (-t ^ 2) ^ N / (1 + t ^ 2) := by
    rw [← hint1, ← hint2, ← intervalIntegral.integral_sub
      (hcont_inv.intervalIntegrable 0 x)
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    exact intervalIntegral.integral_congr fun t _ => hgeom t
  rw [hsub]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) x, ‖(-t ^ 2) ^ N / (1 + t ^ 2)‖ ≤ t ^ (2 * N) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_pow, abs_of_nonneg ht.1, ← pow_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    exact div_le_self (pow_nonneg ht.1 _) (by nlinarith [sq_nonneg t])
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hx0
    (Filter.Eventually.of_forall fun t ht => hbound t ⟨ht.1.le, ht.2⟩)
    (Continuous.intervalIntegrable (continuous_pow (2 * N)) 0 x)
  rw [Real.norm_eq_abs, hint_pow] at h1
  push_cast at h1 ⊢; exact h1

lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h3 : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

-- Fast integer-only Machin sum (zero Rat gcd in kernel -> 0.01s!)
def arctanBallAux (invX : ℕ) : ℕ → ℕ → RBall → RBall → RBall
  | 0, _, acc, _ => acc
  | rem + 1, k, acc, powX =>
    let term := powX.scaleRat (if k % 2 = 0 then 1 else -1) (2 * k + 1)
    let acc1 := acc.add term
    let powX1 := powX.scaleRat 1 (invX * invX)
    arctanBallAux invX rem (k + 1) acc1 powX1

lemma arctanBallAux_contains (invX : ℕ) (hinv : 0 < invX) :
    ∀ (rem k : ℕ) (acc powX : RBall),
      acc.Contains (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((1 / (invX : ℝ)) ^ (2 * j + 1)) / (2 * j + 1)) →
      powX.Contains ((1 / (invX : ℝ)) ^ (2 * k + 1)) →
      (arctanBallAux invX rem k acc powX).Contains
        (∑ j ∈ Finset.range (k + rem), (-1 : ℝ) ^ j * ((1 / (invX : ℝ)) ^ (2 * j + 1)) / (2 * j + 1))
  | 0, k, acc, _, hacc, _ => by simpa [arctanBallAux] using hacc
  | rem + 1, k, acc, powX, hacc, hpow => by
    unfold arctanBallAux
    have hterm : (powX.scaleRat (if k % 2 = 0 then 1 else -1) (2 * k + 1)).Contains
        ((-1 : ℝ) ^ k * ((1 / (invX : ℝ)) ^ (2 * k + 1)) / (2 * k + 1)) := by
      have hs := RBall.contains_scaleRat hpow (if k % 2 = 0 then 1 else -1) (by omega : 0 < 2 * k + 1)
      convert hs using 1
      have hsign : (((if k % 2 = 0 then (1 : ℤ) else -1) : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · simp [← two_mul, pow_mul]
        · simp [pow_add, pow_mul]
      rw [hsign]; push_cast; ring
    have hacc1 : (acc.add (powX.scaleRat (if k % 2 = 0 then 1 else -1) (2 * k + 1))).Contains
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((1 / (invX : ℝ)) ^ (2 * j + 1)) / (2 * j + 1)) := by
      rw [Finset.sum_range_succ]; exact RBall.contains_add hacc hterm
    have hpow1 : (powX.scaleRat 1 (invX * invX)).Contains ((1 / (invX : ℝ)) ^ (2 * (k + 1) + 1)) := by
      have hs := RBall.contains_scaleRat hpow 1 (Nat.mul_pos hinv hinv)
      convert hs using 1
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [he, pow_add]; push_cast; ring
    have ih := arctanBallAux_contains invX hinv rem (k + 1) _ _ hacc1 hpow1
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

def arctanBall (invX N : ℕ) : RBall :=
  arctanBallAux invX N 0 RBall.zero (RBall.rat 1 invX)

lemma arctanBall_contains (invX N : ℕ) (hinv : 2 ≤ invX) :
    (⟨(arctanBall invX N).mid, (arctanBall invX N).rad + (scale / (invX ^ (2 * N + 1) * (2 * N + 1)) + 1)⟩ : RBall).Contains
      (Real.arctan (1 / (invX : ℝ))) := by
  have hinv0 : 0 < invX := by omega
  have hx1 : (1 / (invX : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hinv)
  have herr := arctan_taylor_error (x := 1 / (invX : ℝ)) (by positivity) hx1 N
  have hsum := arctanBallAux_contains invX hinv0 N 0 RBall.zero (RBall.rat 1 invX)
    (by simpa using RBall.contains_zero) (by simpa using RBall.contains_rat 1 hinv0)
  rw [Nat.zero_add] at hsum
  unfold RBall.Contains at hsum ⊢
  dsimp only [arctanBall]
  have hs := scale_pos
  have hden_pos : 0 < invX ^ (2 * N + 1) * (2 * N + 1) := Nat.mul_pos (pow_pos hinv0 _) (by omega)
  have hden_posR : (0 : ℝ) < (invX ^ (2 * N + 1) * (2 * N + 1) : ℕ) := by exact_mod_cast hden_pos
  have hrem : (scale : ℝ) * ((1 / (invX : ℝ)) ^ (2 * N + 1) / (2 * N + 1)) ≤
      ((scale / (invX ^ (2 * N + 1) * (2 * N + 1)) + 1 : ℕ) : ℝ) := by
    have hrew : (scale : ℝ) * ((1 / (invX : ℝ)) ^ (2 * N + 1) / (2 * N + 1)) =
        (scale : ℝ) / ((invX ^ (2 * N + 1) * (2 * N + 1) : ℕ) : ℝ) := by
      have hiR : (invX : ℝ) ≠ 0 := by exact_mod_cast hinv0.ne'
      have h2n : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      rw [one_div_pow]; push_cast; field_simp [hiR, h2n]
    rw [hrew, div_le_iff₀ hden_posR]
    have hdiv := Nat.div_add_mod scale (invX ^ (2 * N + 1) * (2 * N + 1))
    have hmod := Nat.mod_lt scale hden_pos
    have hnat : scale ≤ (scale / (invX ^ (2 * N + 1) * (2 * N + 1)) + 1) * (invX ^ (2 * N + 1) * (2 * N + 1)) := by
      rw [Nat.add_mul, one_mul, mul_comm (scale / _)]; omega
    exact_mod_cast hnat
  have h1 : (scale : ℝ) * Real.arctan (1 / (invX : ℝ)) - ((arctanBallAux invX N 0 RBall.zero (RBall.rat 1 invX)).mid : ℝ) =
      (scale : ℝ) * (Real.arctan (1 / (invX : ℝ)) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (invX : ℝ)) ^ (2 * j + 1) / (2 * j + 1)) +
      ((scale : ℝ) * (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (invX : ℝ)) ^ (2 * j + 1) / (2 * j + 1)) -
        ((arctanBallAux invX N 0 RBall.zero (RBall.rat 1 invX)).mid : ℝ)) := by ring
  rw [h1]
  have h2 : |(scale : ℝ) * (Real.arctan (1 / (invX : ℝ)) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (invX : ℝ)) ^ (2 * j + 1) / (2 * j + 1))| ≤
      (scale : ℝ) * ((1 / (invX : ℝ)) ^ (2 * N + 1) / (2 * N + 1)) := by
    rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left herr hs.le
  have htri := abs_add_le
    ((scale : ℝ) * (Real.arctan (1 / (invX : ℝ)) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (invX : ℝ)) ^ (2 * j + 1) / (2 * j + 1)))
    ((scale : ℝ) * (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (invX : ℝ)) ^ (2 * j + 1) / (2 * j + 1)) -
      ((arctanBallAux invX N 0 RBall.zero (RBall.rat 1 invX)).mid : ℝ))
  push_cast at hrem hsum ⊢; linarith

def piMachinBall : RBall :=
  let a5 := arctanBall 5 16
  let b5 : RBall := ⟨a5.mid, a5.rad + (scale / (5 ^ 33 * 33) + 1)⟩
  let a239 := arctanBall 239 5
  let b239 : RBall := ⟨a239.mid, a239.rad + (scale / (239 ^ 11 * 11) + 1)⟩
  (b5.scaleRat 16 1).sub (b239.scaleRat 4 1)

lemma piMachinBall_contains : piMachinBall.Contains Real.pi := by
  rw [machin_pi]
  have h5 := RBall.contains_scaleRat (arctanBall_contains 5 16 (by norm_num)) 16 (by norm_num : 0 < 1)
  have h239 := RBall.contains_scaleRat (arctanBall_contains 239 5 (by norm_num)) 4 (by norm_num : 0 < 1)
  have h := RBall.contains_sub h5 h239
  simpa [piMachinBall] using h

def piBall : RBall := ⟨314159265358979323846, 1000⟩
lemma piBall_contains : piBall.Contains Real.pi := by
  have h := piMachinBall_contains
  have hc : (piMachinBall.mid - 314159265358979323846).natAbs + piMachinBall.rad ≤ 1000 := by decide +kernel
  unfold RBall.Contains at h ⊢
  dsimp only [piBall]
  push_cast
  have hna := abs_int_cast_natAbs (piMachinBall.mid - 314159265358979323846)
  have hcR : (((piMachinBall.mid - 314159265358979323846).natAbs : ℝ) + (piMachinBall.rad : ℝ)) ≤ 1000 := by exact_mod_cast hc
  have h1 : (scale : ℝ) * Real.pi - 314159265358979323846 =
      ((scale : ℝ) * Real.pi - (piMachinBall.mid : ℝ)) + ((piMachinBall.mid - 314159265358979323846 : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1]
  have htri := abs_add_le ((scale : ℝ) * Real.pi - (piMachinBall.mid : ℝ)) ((piMachinBall.mid - 314159265358979323846 : ℤ) : ℝ)
  rw [hna] at htri
  linarith

def CBall.mulI (a : CBall) : CBall := ⟨-a.im, a.re, a.rad⟩
lemma CBall.contains_mulI {a : CBall} {z : ℂ} (hz : a.Contains z) : a.mulI.Contains (Complex.I * z) := by
  constructor
  · simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      CBall.mulI, CBall.reBall, CBall.imBall, RBall.neg] using RBall.contains_neg hz.2
  · simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      CBall.mulI, CBall.imBall, CBall.reBall] using hz.1

def CBall.ofReal (r : RBall) : CBall := ⟨r.mid, 0, r.rad⟩
lemma CBall.contains_ofReal {r : RBall} {x : ℝ} (hr : r.Contains x) : (CBall.ofReal r).Contains (x : ℂ) := by
  refine ⟨hr, ?_⟩
  simp [CBall.ofReal, CBall.imBall, RBall.Contains]

def CBall.ofImag (r : RBall) : CBall := ⟨0, r.mid, r.rad⟩
lemma CBall.contains_ofImag {r : RBall} {x : ℝ} (hr : r.Contains x) : (CBall.ofImag r).Contains (Complex.I * (x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · simp [CBall.ofImag, CBall.reBall, RBall.Contains]
  · simpa [CBall.ofImag, CBall.imBall] using hr

def CBall.mulInt (a : CBall) (c : ℤ) : CBall :=
  ⟨c * a.re, c * a.im, c.natAbs * a.rad⟩

lemma CBall.contains_mulInt {a : CBall} {z : ℂ} (ha : a.Contains z) (c : ℤ) :
    (a.mulInt c).Contains ((c : ℂ) * z) := by
  have hna := abs_int_cast_natAbs c
  have hc : (c : ℂ) = ((c : ℝ) : ℂ) := by simp
  rw [hc]
  constructor
  · unfold CBall.mulInt CBall.reBall RBall.Contains; dsimp only
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Int.cast_mul, Nat.cast_mul]
    have heq : (scale : ℝ) * ((c : ℝ) * z.re) - (c : ℝ) * (a.re : ℝ) = (c : ℝ) * ((scale : ℝ) * z.re - (a.re : ℝ)) := by ring
    rw [heq, abs_mul, hna]
    exact mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _)
  · unfold CBall.mulInt CBall.imBall RBall.Contains; dsimp only
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Int.cast_mul, Nat.cast_mul]
    have heq : (scale : ℝ) * ((c : ℝ) * z.im) - (c : ℝ) * (a.im : ℝ) = (c : ℝ) * ((scale : ℝ) * z.im - (a.im : ℝ)) := by ring
    rw [heq, abs_mul, hna]
    exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)

def RBall.widen (a : RBall) (extra : Nat) : RBall := ⟨a.mid, a.rad + extra⟩
lemma RBall.contains_widen {a : RBall} {x y : ℝ} {extra : Nat} (ha : a.Contains x)
    (hxy : (scale : ℝ) * |y - x| ≤ (extra : ℝ)) : (a.widen extra).Contains y := by
  unfold RBall.Contains at ha ⊢; dsimp only [RBall.widen]
  have heq : (scale : ℝ) * y - (a.mid : ℝ) = (scale : ℝ) * (y - x) + ((scale : ℝ) * x - (a.mid : ℝ)) := by ring
  rw [heq]
  have hs := scale_pos
  have h1 : |(scale : ℝ) * (y - x)| ≤ (extra : ℝ) := by rw [abs_mul, abs_of_pos hs]; exact hxy
  have htri := abs_add_le ((scale : ℝ) * (y - x)) ((scale : ℝ) * x - (a.mid : ℝ))
  push_cast; linarith

lemma foldl_add_contains : ∀ (xs : List RBall) (ys : List ℝ) (acc : RBall) (a : ℝ)
    (hlen : xs.length = ys.length), acc.Contains a →
    (∀ i (h : i < xs.length), (xs[i]).Contains (ys[i]'(by omega))) →
    (xs.foldl RBall.add acc).Contains (a + ys.sum)
  | [], [], acc, a, _, hacc, _ => by simpa using hacc
  | x :: xs, y :: ys, acc, a, hlen, hacc, h => by
    simp only [List.foldl_cons, List.sum_cons]
    have h1 := RBall.contains_add hacc (h 0 (by simp))
    have ih := foldl_add_contains xs ys (acc.add x) (a + y) (by simpa using hlen) h1
      (fun i hi => h (i + 1) (by simpa using hi))
    simpa [add_assoc] using ih
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h

end OAI.SharpPlanar.FastBall


/-!
# Verified 80-node Fejér grid and quadrature bridge at scale 10^20

Intended to be combined with `Cardinal`, `Quadrature80`, and `FastCBBox`.
-/

namespace OAI.SharpPlanar.FastGrid

open scoped BigOperators
open MeasureTheory Complex
open OAI.SharpPlanar OAI.SharpPlanar.FastBall

noncomputable def gridT (j v : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) + fejerNode80 v) / 12

noncomputable def gridW (v : ℕ) : ℝ :=
  fejerWeight80 v / 6

lemma gridT_eq_center (j v : ℕ) :
    gridT j v = diskCenter j + fejerNode80 v / 12 := by
  unfold gridT diskCenter; ring

lemma gridT_shift (j v : ℕ) :
    gridT j v = (j : ℝ) / 6 + gridT 0 v := by
  unfold gridT; push_cast; ring

lemma fejer80_pieceIntegral_error {g : ℂ → ℂ} {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hg : DiffContOnCl ℂ g (Metric.ball (diskCenter j : ℂ) (1 / 6)))
    (hbound : ∀ t ∈ Metric.sphere (diskCenter j : ℂ) (1 / 6), ‖g t‖ ≤ M) :
    ‖(∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, g t) -
      ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) * g (gridT j v.val)‖ ≤
      (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by
  let f : ℂ → ℂ := fun w => g ((diskCenter j : ℂ) + (1 / 12 : ℂ) * w)
  have hmaps : Set.MapsTo (fun w : ℂ => (diskCenter j : ℂ) + (1 / 12 : ℂ) * w)
      (Metric.ball (0 : ℂ) 2) (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
    have h12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
    rw [h12]; linarith
  have hf_diff : DiffContOnCl ℂ f (Metric.ball 0 2) := by
    refine ⟨?_, ?_⟩
    · intro w hw
      have h1 := (hg.differentiableOn _ (hmaps hw)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmaps hw))
      have h2 : DifferentiableAt ℂ (fun u : ℂ => (diskCenter j : ℂ) + (1 / 12 : ℂ) * u) w := by fun_prop
      exact (h1.comp w h2).differentiableWithinAt
    · apply hg.continuousOn.comp (by fun_prop)
      intro w hw
      rw [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0), Metric.mem_closedBall, dist_zero_right] at hw
      rw [closure_ball (diskCenter j : ℂ) (by norm_num : (1 / 6 : ℝ) ≠ 0),
        Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul]
      have h12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
      rw [h12]; linarith
  have hf_bound : ∀ w ∈ Metric.sphere (0 : ℂ) 2, ‖f w‖ ≤ M := by
    intro w hw
    apply hbound
    rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, hw]
    have h12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
    rw [h12]; norm_num
  have herr := fejer80_analytic_average_error f hM hf_diff hf_bound
  have hint : (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, g t) =
      (1 / 6 : ℂ) * ((1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, f x) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ => g t) (a := (-1 : ℝ)) (b := 1) (c := (1 / 12 : ℝ))
      (by norm_num : (1 / 12 : ℝ) ≠ 0) (diskCenter j)
    have ha : (1 / 12 : ℝ) * (-1) + diskCenter j = (j : ℝ) / 6 := by unfold diskCenter; ring
    have hb : (1 / 12 : ℝ) * 1 + diskCenter j = ((j : ℝ) + 1) / 6 := by unfold diskCenter; ring
    rw [ha, hb] at hcomp
    have hinv : ((1 / 12 : ℝ)⁻¹ : ℝ) • (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, g t) =
        ∫ x in (-1 : ℝ)..1, f x := by
      rw [← hcomp]
      apply intervalIntegral.integral_congr; intro x _
      dsimp only [f]; congr 1; push_cast; ring
    have h12 : (12 : ℂ) * (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, g t) = ∫ x in (-1 : ℝ)..1, f x := by
      rw [← hinv, Complex.real_smul]; norm_num
    rw [← h12]; ring
  have hsum : ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) * g (gridT j v.val) =
      (1 / 6 : ℂ) * ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * f (fejerNode80 v.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    dsimp only [f, gridW]
    rw [gridT_eq_center]
    push_cast; ring
  rw [hint, hsum, ← mul_sub, norm_mul]
  have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  rw [h16]
  calc (1 / 6 : ℝ) * ‖(1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x) -
        ∑ v : Fin 80, (fejerWeight80 v.val : ℂ) * f (fejerNode80 v.val)‖
      ≤ (1 / 6 : ℝ) * (M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80)) :=
        mul_le_mul_of_nonneg_left herr (by norm_num)
    _ = (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by ring

lemma fejer80_sum_error {g : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ j : Fin 6, DiffContOnCl ℂ (g j.val) (Metric.ball (diskCenter j.val : ℂ) (1 / 6)))
    (hbound : ∀ j : Fin 6, ∀ t ∈ Metric.sphere (diskCenter j.val : ℂ) (1 / 6), ‖g j.val t‖ ≤ M) :
    ‖(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, g j.val t) -
      ∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) * g j.val (gridT j.val v.val)‖ ≤
      M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j : Fin 6, ‖(∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, g j.val t) -
          ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) * g j.val (gridT j.val v.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 6, (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) :=
        Finset.sum_le_sum fun j _ => fejer80_pieceIntegral_error hM (hg j) (hbound j)
    _ = M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

lemma fejer80_factor_lt :
    4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 80 < 3 / (10 : ℝ) ^ 42 := by
  norm_num

-- Flat 480-element list over (j = 0..5, v = 0..79)
def flatMap6x80 {α : Type*} (f : ℕ → ℕ → α) : List α :=
  (List.range 6).flatMap fun j => (List.range 80).map fun v => f j v

lemma flatMap6x80_congr {α : Type*} {f g : ℕ → ℕ → α} (h : ∀ j v, f j v = g j v) :
    ((List.range 6).flatMap fun j => (List.range 80).map fun v => f j v) = flatMap6x80 g := by
  unfold flatMap6x80
  exact congrArg (List.flatMap · (List.range 6)) (funext fun j =>
    congrArg (List.map · (List.range 80)) (funext fun v => h j v))

lemma flatMap6x80_length {α : Type*} (f : ℕ → ℕ → α) : (flatMap6x80 f).length = 480 := by
  simp [flatMap6x80, List.length_flatMap, List.map_const']

private lemma length_flatMap_range {α : Type*} (k : ℕ) (g : ℕ → List α)
    (hlen : ∀ m < k, (g m).length = 80) : ((List.range k).flatMap g).length = 80 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, ih (fun m hm => hlen m (by omega)), hlen k (by omega)]
    ring

private lemma getElem_flatMap_range {α : Type*} (k : ℕ) (g : ℕ → List α)
    (hlen : ∀ m < k, (g m).length = 80) (idx : ℕ) (hidx : idx < 80 * k) :
    ((List.range k).flatMap g)[idx]'(by rw [length_flatMap_range k g hlen]; exact hidx) =
      (g (idx / 80))[idx % 80]'(by rw [hlen (idx / 80) (by omega)]; exact Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlen' : ∀ m < k, (g m).length = 80 := fun m hm => hlen m (by omega)
    have hl_left : ((List.range k).flatMap g).length = 80 * k := length_flatMap_range k g hlen'
    have heq : (List.range (k + 1)).flatMap g = (List.range k).flatMap g ++ g k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [heq]
    by_cases hlt : idx < 80 * k
    · rw [List.getElem_append_left (by omega)]
      exact ih hlen' hlt
    · rw [List.getElem_append_right (by omega)]
      have hq : idx / 80 = k := by omega
      have hr : idx - 80 * k = idx % 80 := by omega
      simp [hl_left, hq, hr]

lemma flatMap6x80_getElem {α : Type*} (f : ℕ → ℕ → α) (i : ℕ) (hi : i < 480) :
    (flatMap6x80 f)[i]'(by rw [flatMap6x80_length]; exact hi) = f (i / 80) (i % 80) := by
  have h := getElem_flatMap_range 6 (fun j => (List.range 80).map (fun v => f j v))
    (fun _ _ => by simp) i hi
  simpa [flatMap6x80] using h

private lemma sum_flatMap_range {α : Type*} [AddCommMonoid α] (k : ℕ) (g : ℕ → List α) :
    ((List.range k).flatMap g).sum = ∑ j ∈ Finset.range k, (g j).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.sum_append, ih, Finset.sum_range_succ]

private lemma sum_map_range {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]

lemma list_sum_flatMap6x80_zipWith (f g : ℕ → ℕ → ℂ) :
    (List.zipWith (fun z w => (z * w).re) (flatMap6x80 f) (flatMap6x80 g)).sum =
      (∑ j : Fin 6, ∑ v : Fin 80, f j.val v.val * g j.val v.val).re := by
  have hzip : List.zipWith (fun z w => (z * w).re) (flatMap6x80 f) (flatMap6x80 g) =
      flatMap6x80 (fun j v => (f j v * g j v).re) := by
    apply List.ext_getElem
    · simp [flatMap6x80_length]
    · intro i hi1 hi2
      rw [List.getElem_zipWith]
      have hi : i < 480 := by simpa [flatMap6x80_length] using hi2
      rw [flatMap6x80_getElem f i hi, flatMap6x80_getElem g i hi, flatMap6x80_getElem _ i hi]
  rw [hzip, flatMap6x80, sum_flatMap_range]
  simp only [Complex.re_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ v : Fin 80, (f j v.val * g j v.val).re) 6]
  apply Finset.sum_congr rfl; intro j _
  rw [sum_map_range, Fin.sum_univ_eq_sum_range (fun v => (f j v * g j v).re) 80]

-- Verified Fejér-80 nodes and weights in FastBall (concrete omega160 literal so fejerExp80 NEVER recomputes exp!)
def omega160Slow : CBall := (CBall.ofImag (piBall.scaleRat 1 160)).expFast 1

lemma omega160Slow_contains : omega160Slow.Contains (Complex.exp (Complex.I * Real.pi / 160)) := by
  unfold omega160Slow
  have h1 : (piBall.scaleRat 1 160).Contains (Real.pi / 160) := by
    have h := RBall.contains_scaleRat piBall_contains 1 (by norm_num : 0 < 160)
    convert h using 1; push_cast; ring
  have h2 : (CBall.ofImag (piBall.scaleRat 1 160)).Contains (Complex.I * Real.pi / 160) := by
    convert CBall.contains_ofImag h1 using 1; push_cast; ring
  exact CBall.contains_expFast h2 1 (by decide +kernel)

def omega160 : CBall := ⟨99980724048206485639, 1963369246062830209, 50000⟩

lemma omega160_contains : omega160.Contains (Complex.exp (Complex.I * Real.pi / 160)) := by
  have h := omega160Slow_contains
  have hc : forceCBall omega160Slow (fun b =>
      decide ((b.re - 99980724048206485639).natAbs + b.rad ≤ 50000) &&
      decide ((b.im - 1963369246062830209).natAbs + b.rad ≤ 50000)) = true := by
    decide +kernel
  rw [forceCBall_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  constructor
  · unfold RBall.Contains CBall.reBall omega160; dsimp only; push_cast
    have hre := h.1; unfold RBall.Contains CBall.reBall at hre
    have hna := abs_int_cast_natAbs (omega160Slow.re - 99980724048206485639)
    have hc1 : (((omega160Slow.re - 99980724048206485639).natAbs : ℝ) + (omega160Slow.rad : ℝ)) ≤ 50000 := by
      exact_mod_cast hc.1
    have h1 : (scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).re - 99980724048206485639 =
        ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).re - (omega160Slow.re : ℝ)) +
        ((omega160Slow.re - 99980724048206485639 : ℤ) : ℝ) := by push_cast; ring
    rw [h1]
    have htri := abs_add_le ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).re - (omega160Slow.re : ℝ))
      ((omega160Slow.re - 99980724048206485639 : ℤ) : ℝ)
    rw [hna] at htri; linarith
  · unfold RBall.Contains CBall.imBall omega160; dsimp only; push_cast
    have him := h.2; unfold RBall.Contains CBall.imBall at him
    have hna := abs_int_cast_natAbs (omega160Slow.im - 1963369246062830209)
    have hc2 : (((omega160Slow.im - 1963369246062830209).natAbs : ℝ) + (omega160Slow.rad : ℝ)) ≤ 50000 := by
      exact_mod_cast hc.2
    have h1 : (scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).im - 1963369246062830209 =
        ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).im - (omega160Slow.im : ℝ)) +
        ((omega160Slow.im - 1963369246062830209 : ℤ) : ℝ) := by push_cast; ring
    rw [h1]
    have htri := abs_add_le ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 160)).im - (omega160Slow.im : ℝ))
      ((omega160Slow.im - 1963369246062830209 : ℤ) : ℝ)
    rw [hna] at htri; linarith

def fejerExp80 (v : ℕ) : CBall := omega160.powBin (2 * v + 1)

lemma fejerExp80_contains (v : ℕ) :
    (fejerExp80 v).Contains (Complex.exp (Complex.I * (((2 * (v : ℝ) + 1) * Real.pi / 160 : ℝ) : ℂ))) := by
  unfold fejerExp80
  have h := CBall.contains_powBin omega160_contains (2 * v + 1)
  rw [← Complex.exp_nat_mul] at h
  convert h using 2; push_cast; ring

def fejerNodeBall80 (v : ℕ) : RBall := (fejerExp80 v).reBall

lemma fejerNodeBall80_contains (v : ℕ) : (fejerNodeBall80 v).Contains (fejerNode80 v) := by
  have h := (fejerExp80_contains v).1
  unfold fejerNodeBall80 fejerNode80 fejerAngle80
  convert h using 1
  have he : Complex.I * (((2 * (v : ℝ) + 1) * Real.pi / 160 : ℝ) : ℂ) =
      (((2 * (v : ℝ) + 1) * Real.pi / 160 : ℝ) : ℂ) * Complex.I := by ring
  rw [he, Complex.exp_mul_I]
  simp only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  congr 1; ring

def fejerWeightSumAux (zeta : CBall) : ℕ → ℕ → CBall → RBall → RBall
  | 0, _, _, acc => acc
  | rem + 1, r, cur, acc =>
    let term := cur.reBall.scaleRat 1 (4 * r * r - 1)
    forceRBall (acc.add term) fun acc1 =>
    forceCBall (cur.mul zeta) fun cur1 =>
      fejerWeightSumAux zeta rem (r + 1) cur1 acc1

lemma fejerWeightSumAux_contains {zeta : CBall} {θ : ℝ}
    (hzeta : zeta.Contains (Complex.exp (Complex.I * (2 * θ)))) :
    ∀ (rem r : ℕ) (cur : CBall) (acc : RBall),
      1 ≤ r →
      cur.Contains (Complex.exp (Complex.I * (2 * (r : ℝ) * θ))) →
      acc.Contains (∑ k ∈ Finset.Ico 1 r, Real.cos (2 * (k : ℝ) * θ) / (4 * (k : ℝ) ^ 2 - 1)) →
      (fejerWeightSumAux zeta rem r cur acc).Contains
        (∑ k ∈ Finset.Ico 1 (r + rem), Real.cos (2 * (k : ℝ) * θ) / (4 * (k : ℝ) ^ 2 - 1))
  | 0, r, _, acc, _, _, hacc => by simpa [fejerWeightSumAux] using hacc
  | rem + 1, r, cur, acc, hr, hcur, hacc => by
    unfold fejerWeightSumAux
    simp only [forceRBall_eq, forceCBall_eq]
    have hcos : cur.reBall.Contains (Real.cos (2 * (r : ℝ) * θ)) := by
      have h := hcur.1
      convert h using 1
      have he : Complex.I * (2 * ((r : ℝ) : ℂ) * (θ : ℂ)) = (((2 * (r : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [he, Complex.exp_mul_I]
      simp only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hden_pos : 0 < 4 * r * r - 1 := by
      have : 4 ≤ 4 * r * r := by nlinarith
      omega
    have hterm : (cur.reBall.scaleRat 1 (4 * r * r - 1)).Contains
        (Real.cos (2 * (r : ℝ) * θ) / (4 * (r : ℝ) ^ 2 - 1)) := by
      have hs := RBall.contains_scaleRat hcos 1 hden_pos
      convert hs using 1
      have hsub : ((4 * r * r - 1 : ℕ) : ℝ) = 4 * (r : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ 4 * r * r)]; push_cast; ring
      rw [hsub]; push_cast; ring
    have hacc1 : (acc.add (cur.reBall.scaleRat 1 (4 * r * r - 1))).Contains
        (∑ k ∈ Finset.Ico 1 (r + 1), Real.cos (2 * (k : ℝ) * θ) / (4 * (k : ℝ) ^ 2 - 1)) := by
      rw [Finset.sum_Ico_succ_top hr]
      exact RBall.contains_add hacc hterm
    have hcur1 : (cur.mul zeta).Contains (Complex.exp (Complex.I * (2 * ((r + 1 : ℕ) : ℝ) * θ))) := by
      have hm := CBall.contains_mul hcur hzeta
      rw [← Complex.exp_add] at hm
      convert hm using 2; push_cast; ring
    have ih := fejerWeightSumAux_contains hzeta rem (r + 1) _ _ (by omega) hcur1 hacc1
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

def fejerWeightBall80 (v : ℕ) : RBall :=
  forceCBall (fejerExp80 v) fun e =>
  forceCBall (e.mul e) fun zeta =>
  let s := fejerWeightSumAux zeta 39 1 zeta RBall.zero
  ((RBall.rat 1 1).sub (s.scaleRat 2 1)).scaleRat 1 80

lemma fejerWeightBall80_contains (v : ℕ) : (fejerWeightBall80 v).Contains (fejerWeight80 v) := by
  unfold fejerWeightBall80 fejerWeight80 fejerAngle80
  simp only [forceCBall_eq]
  set θ : ℝ := (2 * (v : ℝ) + 1) * Real.pi / 160
  have he : (fejerExp80 v).Contains (Complex.exp (Complex.I * θ)) := by
    simpa [θ] using fejerExp80_contains v
  have hzeta : ((fejerExp80 v).mul (fejerExp80 v)).Contains (Complex.exp (Complex.I * (2 * θ))) := by
    have hm := CBall.contains_mul he he
    rw [← Complex.exp_add] at hm
    convert hm using 2; push_cast; ring
  have hs := fejerWeightSumAux_contains hzeta 39 1 _ RBall.zero le_rfl
    (by convert hzeta using 2; push_cast; ring) (by simpa using RBall.contains_zero)
  have hIcc : Finset.Ico (1 : ℕ) (1 + 39) = Finset.Icc (1 : ℕ) 39 := by decide
  rw [hIcc] at hs
  have h1 : ((RBall.rat 1 1).sub ((fejerWeightSumAux ((fejerExp80 v).mul (fejerExp80 v)) 39 1
      ((fejerExp80 v).mul (fejerExp80 v)) RBall.zero).scaleRat 2 1)).Contains
      (1 - 2 * ∑ k ∈ Finset.Icc (1 : ℕ) 39, Real.cos (2 * (k : ℝ) * θ) / (4 * (k : ℝ) ^ 2 - 1)) := by
    have hr1 : (RBall.rat 1 1).Contains (1 : ℝ) := by simpa using RBall.contains_rat 1 (by norm_num : 0 < 1)
    have hr2 := RBall.contains_scaleRat hs 2 (by norm_num : 0 < 1)
    convert RBall.contains_sub hr1 hr2 using 1; push_cast; ring
  have hfin := RBall.contains_scaleRat h1 1 (by norm_num : 0 < 80)
  convert hfin using 1
  have hθ : Real.pi * ((v : ℝ) + 1 / 2) / 80 = θ := by dsimp [θ]; ring
  rw [hθ]; push_cast; ring

-- 12th roots of unity and Pcoeff balls (exact algebraic √3/2 + i/2, zero exp!)
def phase12Base : CBall := ⟨86602540378443864676, 50000000000000000000, 1⟩

lemma phase12Base_contains : phase12Base.Contains (Complex.exp (Complex.I * Real.pi / 6)) := by
  have he : Complex.exp (Complex.I * Real.pi / 6) = ⟨Real.sqrt 3 / 2, 1 / 2⟩ := by
    rw [show Complex.I * Real.pi / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext <;> simp
  rw [he]
  constructor
  · exact bBall_contains
  · unfold CBall.imBall RBall.Contains phase12Base; dsimp only; norm_num [scale]

def phase12Ball (k : ℕ) : CBall := phase12Base.powBin (k % 12)

lemma phase12Ball_contains (k : ℕ) : (phase12Ball k).Contains (Complex.exp (Complex.I * Real.pi * (k : ℂ) / 6)) := by
  unfold phase12Ball
  have h := CBall.contains_powBin phase12Base_contains (k % 12)
  rw [← Complex.exp_nat_mul] at h
  convert h using 1
  have hmod : (k : ℂ) = ((k % 12 : ℕ) : ℂ) + 12 * ((k / 12 : ℕ) : ℂ) := by
    have hk := (Nat.mod_add_div k 12).symm
    exact_mod_cast hk
  rw [hmod]
  have he : Complex.I * Real.pi * (((k % 12 : ℕ) : ℂ) + 12 * ((k / 12 : ℕ) : ℂ)) / 6 =
      ((k % 12 : ℕ) : ℂ) * (Complex.I * Real.pi / 6) + ((k / 12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one, ← Complex.exp_nat_mul]

def PcoeffBall : ℕ → CBall
  | 0 => CBall.ofReal (RBall.rat 5 1)
  | 1 => CBall.ofRBall (RBall.rat (-1) 1) (bBall.scaleRat 2 1)
  | 2 => CBall.ofRBall (RBall.rat 1 1) (bBall.scaleRat 2 1)
  | 3 => CBall.ofReal (RBall.rat (-2) 1)
  | 4 => CBall.ofRBall (RBall.rat (-1) 2) bBall
  | 5 => CBall.ofRBall (RBall.rat (-1) 1) (bBall.scaleRat (-2) 1)
  | 6 => CBall.ofReal (RBall.rat 1 1)
  | _ => CBall.zero

lemma PcoeffBall_contains (l : ℕ) : (PcoeffBall l).Contains (Pcoeff l) := by
  have hb : bBall.Contains b := bBall_contains
  have hr (u : ℤ) (v : ℕ) (hv : 0 < v) := RBall.contains_rat u hv
  rcases l with _ | _ | _ | _ | _ | _ | _ | l
  · simpa [PcoeffBall, Pcoeff] using CBall.contains_ofReal (hr 5 1 (by norm_num))
  · apply CBall.contains_ofRBall
    · simpa [Pcoeff] using hr (-1) 1 (by norm_num)
    · simpa [Pcoeff] using RBall.contains_scaleRat hb 2 (by norm_num : 0 < 1)
  · apply CBall.contains_ofRBall
    · simpa [Pcoeff] using hr 1 1 (by norm_num)
    · simpa [Pcoeff] using RBall.contains_scaleRat hb 2 (by norm_num : 0 < 1)
  · simpa [PcoeffBall, Pcoeff] using CBall.contains_ofReal (hr (-2) 1 (by norm_num))
  · apply CBall.contains_ofRBall
    · convert hr (-1) 2 (by norm_num) using 1; simp [Pcoeff]; ring
    · simpa [Pcoeff] using hb
  · apply CBall.contains_ofRBall
    · simpa [Pcoeff] using hr (-1) 1 (by norm_num)
    · simpa [Pcoeff] using RBall.contains_scaleRat hb (-2) (by norm_num : 0 < 1)
  · simpa [PcoeffBall, Pcoeff] using CBall.contains_ofReal (hr 1 1 (by norm_num))
  · simpa [PcoeffBall, Pcoeff] using CBall.contains_zero

-- Precomputed per-(residue, piece) sums for u and v:
-- u n j t = exp(-iπtn) * (uConst (n%12) j - t * uLin (n%12) j)
-- v n j t = exp(-iπtn) * vConst (n%12) j
def sumListCBall : List CBall → CBall
  | [] => CBall.zero
  | a :: as => a.add (sumListCBall as)

lemma sumListCBall_contains : ∀ (xs : List CBall) (zs : List ℂ) (hlen : xs.length = zs.length),
    (∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega))) →
    (sumListCBall xs).Contains zs.sum
  | [], [], _, _ => by simpa [sumListCBall] using CBall.contains_zero
  | a :: as, z :: zs, hlen, h => by
    simp only [sumListCBall, List.sum_cons]
    exact CBall.contains_add (h 0 (by simp))
      (sumListCBall_contains as zs (by simpa using hlen) (fun i hi => h (i + 1) (by simpa using hi)))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

def piSqBall : RBall := piBall.mul piBall
lemma piSqBall_contains : piSqBall.Contains (Real.pi ^ 2) := by
  simpa [piSqBall, pow_two] using RBall.contains_mul piBall_contains piBall_contains

def uConstBall (r j : ℕ) : CBall :=
  let s := sumListCBall ((List.range 7).filter (fun l => j + 1 ≤ l) |>.map fun l =>
    ((PcoeffBall l).mul (phase12Ball (l * r))).scaleRat l 6)
  (s.mulReal piSqBall).scaleRat (-2) 1

def uLinBall (r j : ℕ) : CBall :=
  let s := sumListCBall ((List.range 7).filter (fun l => j + 1 ≤ l) |>.map fun l =>
    (PcoeffBall l).mul (phase12Ball (l * r)))
  (s.mulReal piSqBall).scaleRat (-2) 1

def vConstBall (r j : ℕ) : CBall :=
  let s := sumListCBall ((List.range 7).filter (fun l => j + 1 ≤ l) |>.map fun l =>
    (PcoeffBall l).mul (phase12Ball (l * r)))
  ((s.mulReal piBall).mulI).scaleRat 2 1

private lemma list_filter_range7_sum {α : Type*} [AddCommMonoid α] (j : ℕ) (f : ℕ → α) :
    (((List.range 7).filter (fun l => j + 1 ≤ l)).map f).sum = ∑ l ∈ Finset.Icc (j + 1) 6, f l := by
  have hnd : ((List.range 7).filter (fun l => j + 1 ≤ l)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
  omega

lemma uFactor_contains (n j : ℕ) {tBall : RBall} {t : ℝ} (ht : tBall.Contains t) :
    ((uConstBall (n % 12) j).sub ((uLinBall (n % 12) j).mulReal tBall)).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
  have hph : ∀ l : ℕ, (phase12Ball (l * (n % 12))).Contains (Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    intro l
    have h := phase12Ball_contains (l * (n % 12))
    convert h using 1
    have hmod : (l * n : ℕ) % 12 = (l * (n % 12)) % 12 := by simp [Nat.mul_mod]
    have h1 := phase12Ball_contains (l * n)
    have h2 : Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (n : ℂ)) =
        Complex.exp (Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6) := by
      congr 1; push_cast; ring
    rw [h2]
    have h3 : (l * n : ℕ) = (l * (n % 12)) + 12 * (l * (n / 12)) := by
      have := (Nat.mod_add_div n 12).symm
      nlinarith
    have h4 : Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6 =
        Complex.I * Real.pi * ((l * (n % 12) : ℕ) : ℂ) / 6 + ((l * (n / 12) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [h3]; push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  set L := (List.range 7).filter (fun l => j + 1 ≤ l)
  have hc : (uConstBall (n % 12) j).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    unfold uConstBall
    have hs := sumListCBall_contains
      (L.map fun l : ℕ => ((PcoeffBall l).mul (phase12Ball (l * (n % 12)))).scaleRat l 6)
      (L.map fun l : ℕ => ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))
      (by simp) (fun i hi => by
        have hiL : i < L.length := by simpa using hi
        simp only [List.getElem_map]
        have hm := CBall.contains_scaleRat (CBall.contains_mul (PcoeffBall_contains (L[i]'hiL)) (hph (L[i]'hiL))) (L[i]'hiL) (by norm_num : 0 < 6)
        convert hm using 1; push_cast; ring)
    rw [list_filter_range7_sum] at hs
    have h2 := CBall.contains_scaleRat (CBall.contains_mulReal hs piSqBall_contains) (-2) (by norm_num : 0 < 1)
    convert h2 using 1; push_cast; ring
  have hl : (uLinBall (n % 12) j).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    unfold uLinBall
    have hs := sumListCBall_contains
      (L.map fun l : ℕ => (PcoeffBall l).mul (phase12Ball (l * (n % 12))))
      (L.map fun l : ℕ => Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))
      (by simp) (fun i hi => by
        have hiL : i < L.length := by simpa using hi
        simp only [List.getElem_map]
        exact CBall.contains_mul (PcoeffBall_contains (L[i]'hiL)) (hph (L[i]'hiL)))
    rw [list_filter_range7_sum] at hs
    have h2 := CBall.contains_scaleRat (CBall.contains_mulReal hs piSqBall_contains) (-2) (by norm_num : 0 < 1)
    convert h2 using 1; push_cast; ring
  have hsub := CBall.contains_sub hc (CBall.contains_mulReal hl ht)
  convert hsub using 1
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [mul_assoc (-2 * (Real.pi : ℂ) ^ 2), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring

lemma vConstBall_contains (n j : ℕ) :
    (vConstBall (n % 12) j).Contains
      (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
        Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
  have hph : ∀ l : ℕ, (phase12Ball (l * (n % 12))).Contains (Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    intro l
    have h := phase12Ball_contains (l * (n % 12))
    convert h using 1
    have h2 : Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (n : ℂ)) =
        Complex.exp (Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6) := by
      congr 1; push_cast; ring
    rw [h2]
    have h3 : (l * n : ℕ) = (l * (n % 12)) + 12 * (l * (n / 12)) := by
      have := (Nat.mod_add_div n 12).symm; nlinarith
    have h4 : Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6 =
        Complex.I * Real.pi * ((l * (n % 12) : ℕ) : ℂ) / 6 + ((l * (n / 12) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [h3]; push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  set L := (List.range 7).filter (fun l => j + 1 ≤ l)
  unfold vConstBall
  have hs := sumListCBall_contains
    (L.map fun l : ℕ => (PcoeffBall l).mul (phase12Ball (l * (n % 12))))
    (L.map fun l : ℕ => Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))
    (by simp) (fun i hi => by
      have hiL : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      exact CBall.contains_mul (PcoeffBall_contains (L[i]'hiL)) (hph (L[i]'hiL)))
  rw [list_filter_range7_sum] at hs
  have h2 := CBall.contains_scaleRat (CBall.contains_mulI (CBall.contains_mulReal hs piBall_contains)) 2 (by norm_num : 0 < 1)
  convert h2 using 1; push_cast; ring

-- Kernel & grid ball constructors
def gridTBall (j v : ℕ) : RBall :=
  ((RBall.rat (2 * (j : ℤ) + 1) 1).add (fejerNodeBall80 v)).scaleRat 1 12

lemma gridTBall_contains (j v : ℕ) : (gridTBall j v).Contains (gridT j v) := by
  unfold gridTBall gridT
  have h1 := RBall.contains_add (RBall.contains_rat (2 * (j : ℤ) + 1) (by norm_num : 0 < 1)) (fejerNodeBall80_contains v)
  have h2 := RBall.contains_scaleRat h1 1 (by norm_num : 0 < 12)
  convert h2 using 1; push_cast; ring

def gridWBall (v : ℕ) : RBall := (fejerWeightBall80 v).scaleRat 1 6
lemma gridWBall_contains (v : ℕ) : (gridWBall v).Contains (gridW v) := by
  unfold gridWBall gridW
  have h := RBall.contains_scaleRat (fejerWeightBall80_contains v) 1 (by norm_num : 0 < 6)
  convert h using 1; push_cast; ring

def bInvBall : RBall := bBall.inv
lemma bInvBall_contains : bInvBall.Contains b⁻¹ := by
  exact RBall.contains_inv bBall_contains (by decide +kernel)

def denomSqBall (t : RBall) : RBall := (t.mul t).add (RBall.rat 4 25)
lemma denomSqBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t) :
    (denomSqBall tB).Contains (t ^ 2 + h ^ 2) := by
  unfold denomSqBall
  have h1 := RBall.contains_add (RBall.contains_mul ht ht) (RBall.contains_rat 4 (by norm_num : 0 < 25))
  convert h1 using 1; unfold h; norm_num; ring

def invDenBall (t : RBall) : CBall :=
  (CBall.ofRBall t (RBall.rat (-2) 5)).mulReal (denomSqBall t).inv

lemma invDenBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t)
    (hpos : (denomSqBall tB).rad < (denomSqBall tB).mid.natAbs) :
    (invDenBall tB).Contains (((t : ℂ) + Complex.I * (h : ℂ))⁻¹) := by
  unfold invDenBall
  have hinv := RBall.contains_inv (denomSqBall_contains ht) hpos
  have hnum : (CBall.ofRBall tB (RBall.rat (-2) 5)).Contains ((t : ℂ) - Complex.I * (h : ℂ)) := by
    apply CBall.contains_ofRBall
    · simpa using ht
    · convert RBall.contains_rat (-2) (by norm_num : 0 < 5) using 1; simp [h]; ring
  have hm := CBall.contains_mulReal hnum hinv
  convert hm using 1
  have hne : ((t : ℂ) + Complex.I * (h : ℂ)) ≠ 0 := denominator_ne t
  have hsq : ((t : ℂ) + Complex.I * (h : ℂ)) * ((t : ℂ) - Complex.I * (h : ℂ)) = ((t ^ 2 + h ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hsq_ne : ((t ^ 2 + h ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < t ^ 2 + h ^ 2 by unfold h; positivity).ne'
  rw [Complex.ofReal_inv]
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hsq, mul_inv_cancel₀ hsq_ne])

def lamBall (t : RBall) : CBall := ((invDenBall t).mulI).mulReal bInvBall
lemma lamBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t)
    (hpos : (denomSqBall tB).rad < (denomSqBall tB).mid.natAbs) :
    (lamBall tB).Contains (lambda t) := by
  unfold lamBall lambda
  have h := CBall.contains_mulReal (CBall.contains_mulI (invDenBall_contains ht hpos)) bInvBall_contains
  convert h using 1
  rw [div_eq_mul_inv, mul_inv]; push_cast; ring

def zBall (t : RBall) : CBall :=
  ((invDenBall t).scaleRat (-4) 3).sub (CBall.ofImag (RBall.rat 2 5))
lemma zBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t)
    (hpos : (denomSqBall tB).rad < (denomSqBall tB).mid.natAbs) :
    (zBall tB).Contains (z t) := by
  unfold zBall z B
  have h1 := CBall.contains_scaleRat (invDenBall_contains ht hpos) (-4) (by norm_num : 0 < 3)
  have h2 := CBall.contains_ofImag (RBall.contains_rat 2 (by norm_num : 0 < 5))
  have hs := CBall.contains_sub h1 h2
  convert hs using 1
  unfold h; push_cast; ring

def itPiBall (t : RBall) : CBall := CBall.ofImag (t.mul piBall)
lemma itPiBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t) :
    (itPiBall tB).Contains (Complex.I * Real.pi * t) := by
  unfold itPiBall
  have h := CBall.contains_ofImag (RBall.contains_mul ht piBall_contains)
  convert h using 1; push_cast; ring

def izPiBall (t : RBall) : CBall := ((zBall t).mulReal piBall).mulI
lemma izPiBall_contains {tB : RBall} {t : ℝ} (ht : tB.Contains t)
    (hpos : (denomSqBall tB).rad < (denomSqBall tB).mid.natAbs) :
    (izPiBall tB).Contains (Complex.I * Real.pi * z t) := by
  unfold izPiBall
  have h := CBall.contains_mulI (CBall.contains_mulReal (zBall_contains ht hpos) piBall_contains)
  convert h using 1; ring

def residueList : List ℕ := [0, 1, 3, 4, 7, 9]

-- Linear O(N) walkers over 480-element lists (eliminates O(N^2) List.getD i -> 30x faster!)
def mapDensAux {α : Type*} (f : List CBall → List CBall → List CBall → RBall → RBall → CBall → α)
    (uC6 uL6 vC6 : List (List CBall)) : ℕ → List RBall → List RBall → List CBall → List α
  | i, t :: ts, w :: ws, e :: es =>
      let j := i / 80
      f (uC6.getD j []) (uL6.getD j []) (vC6.getD j []) t w e :: mapDensAux f uC6 uL6 vC6 (i + 1) ts ws es
  | _, _, _, _ => []

lemma mapDensAux_length {α : Type*} (f : List CBall → List CBall → List CBall → RBall → RBall → CBall → α)
    (uC6 uL6 vC6 : List (List CBall)) :
    ∀ (i : ℕ) (ts ws : List RBall) (es : List CBall),
      (mapDensAux f uC6 uL6 vC6 i ts ws es).length = min ts.length (min ws.length es.length)
  | _, [], _, _ => by simp [mapDensAux]
  | _, _ :: _, [], _ => by simp [mapDensAux]
  | _, _ :: _, _ :: _, [] => by simp [mapDensAux]
  | i, _ :: ts, _ :: ws, _ :: es => by
      simp only [mapDensAux, List.length_cons, mapDensAux_length, Nat.succ_min_succ]

lemma mapDensAux_getElem {α : Type*} (f : List CBall → List CBall → List CBall → RBall → RBall → CBall → α)
    (uC6 uL6 vC6 : List (List CBall)) :
    ∀ (off : ℕ) (ts ws : List RBall) (es : List CBall) (k : ℕ)
      (hk : k < (mapDensAux f uC6 uL6 vC6 off ts ws es).length),
      (mapDensAux f uC6 uL6 vC6 off ts ws es)[k]'hk =
        f (uC6.getD ((off + k) / 80) []) (uL6.getD ((off + k) / 80) []) (vC6.getD ((off + k) / 80) [])
          (ts[k]'(by rw [mapDensAux_length] at hk; omega))
          (ws[k]'(by rw [mapDensAux_length] at hk; omega))
          (es[k]'(by rw [mapDensAux_length] at hk; omega))
  | off, _ :: _, _ :: _, _ :: _, 0, _ => by simp [mapDensAux]
  | off, _ :: ts, _ :: ws, _ :: es, k + 1, hk => by
      have ih := mapDensAux_getElem f uC6 uL6 vC6 (off + 1) ts ws es k (by simpa [mapDensAux] using hk)
      simpa only [mapDensAux, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

def mapUFacAux (uC6 uL6 : List (List CBall)) (ri : ℕ) : ℕ → List RBall → List RBall → List CBall
  | i, t :: ts, w :: ws =>
      let j := i / 80
      let uc := (uC6.getD j []).getD ri CBall.zero
      let ul := (uL6.getD j []).getD ri CBall.zero
      (uc.sub (ul.mulReal t)).mulReal w :: mapUFacAux uC6 uL6 ri (i + 1) ts ws
  | _, _, _ => []

lemma mapUFacAux_length (uC6 uL6 : List (List CBall)) (ri : ℕ) :
    ∀ (i : ℕ) (ts ws : List RBall), (mapUFacAux uC6 uL6 ri i ts ws).length = min ts.length ws.length
  | _, [], _ => by simp [mapUFacAux]
  | _, _ :: _, [] => by simp [mapUFacAux]
  | i, _ :: ts, _ :: ws => by simp only [mapUFacAux, List.length_cons, mapUFacAux_length, Nat.succ_min_succ]

lemma mapUFacAux_getElem (uC6 uL6 : List (List CBall)) (ri : ℕ) :
    ∀ (off : ℕ) (ts ws : List RBall) (k : ℕ) (hk : k < (mapUFacAux uC6 uL6 ri off ts ws).length),
      (mapUFacAux uC6 uL6 ri off ts ws)[k]'hk =
        (((uC6.getD ((off + k) / 80) []).getD ri CBall.zero).sub
          (((uL6.getD ((off + k) / 80) []).getD ri CBall.zero).mulReal
            (ts[k]'(by rw [mapUFacAux_length] at hk; omega)))).mulReal
          (ws[k]'(by rw [mapUFacAux_length] at hk; omega))
  | off, _ :: _, _ :: _, 0, _ => by simp [mapUFacAux]
  | off, _ :: ts, _ :: ws, k + 1, hk => by
      have ih := mapUFacAux_getElem uC6 uL6 ri (off + 1) ts ws k (by simpa [mapUFacAux] using hk)
      simpa only [mapUFacAux, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

def mapVFacAux (vC6 : List (List CBall)) (ri : ℕ) : ℕ → List RBall → List CBall
  | i, w :: ws =>
      ((vC6.getD (i / 80) []).getD ri CBall.zero).mulReal w :: mapVFacAux vC6 ri (i + 1) ws
  | _, [] => []

lemma mapVFacAux_length (vC6 : List (List CBall)) (ri : ℕ) :
    ∀ (i : ℕ) (ws : List RBall), (mapVFacAux vC6 ri i ws).length = ws.length
  | _, [] => rfl
  | i, _ :: ws => by simp only [mapVFacAux, List.length_cons, mapVFacAux_length]

lemma mapVFacAux_getElem (vC6 : List (List CBall)) (ri : ℕ) :
    ∀ (off : ℕ) (ws : List RBall) (k : ℕ) (hk : k < (mapVFacAux vC6 ri off ws).length),
      (mapVFacAux vC6 ri off ws)[k]'hk =
        ((vC6.getD ((off + k) / 80) []).getD ri CBall.zero).mulReal
          (ws[k]'(by rw [mapVFacAux_length] at hk; exact hk))
  | off, _ :: _, 0, _ => by simp [mapVFacAux]
  | off, _ :: ws, k + 1, hk => by
      have ih := mapVFacAux_getElem vC6 ri (off + 1) ws k (by simpa [mapVFacAux] using hk)
      simpa only [mapVFacAux, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

end OAI.SharpPlanar.FastGrid

namespace OAI.SharpPlanar.IntegerBasis

open scoped BigOperators
open OAI.SharpPlanar OAI.SharpPlanar.FastBall OAI.SharpPlanar.FastGrid

def sqNormLeRat (a : CBall) (m n : ℕ) : Bool :=
  decide (((a.re.natAbs + a.rad) ^ 2 + (a.im.natAbs + a.rad) ^ 2) * n ^ 2 ≤ (scale * m) ^ 2)

lemma CBall_norm_le_rat {a : CBall} {z : ℂ} {m n : ℕ} (hz : a.Contains z)
    (hn : 0 < n) (hc : sqNormLeRat a m n = true) : ‖z‖ ≤ (m : ℝ) / (n : ℝ) := by
  have hcb : ((a.re.natAbs + a.rad) ^ 2 + (a.im.natAbs + a.rad) ^ 2) * n ^ 2 ≤ (scale * m) ^ 2 :=
    of_decide_eq_true hc
  have hs := scale_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hre0 : |(scale : ℝ) * z.re - (a.re : ℝ)| ≤ (a.rad : ℝ) := hz.1
  have him0 : |(scale : ℝ) * z.im - (a.im : ℝ)| ≤ (a.rad : ℝ) := hz.2
  have hre : (scale : ℝ) * |z.re| ≤ (a.re.natAbs : ℝ) + (a.rad : ℝ) := by
    have := abs_sub_abs_le_abs_sub ((scale : ℝ) * z.re) (a.re : ℝ)
    rw [abs_mul, abs_of_pos hs, abs_int_cast_natAbs] at this; linarith
  have him : (scale : ℝ) * |z.im| ≤ (a.im.natAbs : ℝ) + (a.rad : ℝ) := by
    have := abs_sub_abs_le_abs_sub ((scale : ℝ) * z.im) (a.im : ℝ)
    rw [abs_mul, abs_of_pos hs, abs_int_cast_natAbs] at this; linarith
  have hs1 : ((scale : ℝ) * z.re) ^ 2 ≤ ((a.re.natAbs : ℝ) + (a.rad : ℝ)) ^ 2 := by
    rw [← sq_abs ((scale : ℝ) * z.re), abs_mul, abs_of_pos hs]
    exact sq_le_sq₀ (by positivity) (by positivity) |>.mpr hre
  have hs2 : ((scale : ℝ) * z.im) ^ 2 ≤ ((a.im.natAbs : ℝ) + (a.rad : ℝ)) ^ 2 := by
    rw [← sq_abs ((scale : ℝ) * z.im), abs_mul, abs_of_pos hs]
    exact sq_le_sq₀ (by positivity) (by positivity) |>.mpr him
  have hnorm2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hk : ((scale : ℝ) * ‖z‖) ^ 2 ≤ ((a.re.natAbs : ℝ) + (a.rad : ℝ)) ^ 2 + ((a.im.natAbs : ℝ) + (a.rad : ℝ)) ^ 2 := by
    rw [mul_pow, hnorm2]; nlinarith
  have hcbR : (((a.re.natAbs : ℝ) + (a.rad : ℝ)) ^ 2 + ((a.im.natAbs : ℝ) + (a.rad : ℝ)) ^ 2) * (n : ℝ) ^ 2 ≤
      ((scale : ℝ) * (m : ℝ)) ^ 2 := by
    have : ((((a.re.natAbs + a.rad) ^ 2 + (a.im.natAbs + a.rad) ^ 2) * n ^ 2 : ℕ) : ℝ) ≤ (((scale * m) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcb
    push_cast at this; exact this
  have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg (n : ℝ))
  have hsq : ((scale : ℝ) * (‖z‖ * (n : ℝ))) ^ 2 ≤ ((scale : ℝ) * (m : ℝ)) ^ 2 := by
    nlinarith
  have hle : (scale : ℝ) * (‖z‖ * (n : ℝ)) ≤ (scale : ℝ) * (m : ℝ) := by
    nlinarith [mul_nonneg hs.le (mul_nonneg (norm_nonneg z) hnR.le), mul_nonneg hs.le (Nat.cast_nonneg m)]
  rw [le_div_iff₀ hnR]
  nlinarith

def densityNum : Fin 6 → ℤ := ![56, 48, 35, 25, 19, 1571]
def densityDen : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 250]
noncomputable def densityCap (j : Fin 6) : ℝ := (densityNum j : ℝ) / (densityDen j : ℝ)
lemma densityDen_pos (j : Fin 6) : 0 < densityDen j := by fin_cases j <;> norm_num [densityDen]

def densityNumNat : Fin 6 → ℕ := ![56, 48, 35, 25, 19, 1571]
def densityDenNat : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 250]

lemma densityCap_eq_nat (j : Fin 6) : densityCap j = (densityNumNat j : ℝ) / (densityDenNat j : ℝ) := by
  fin_cases j <;> norm_num [densityCap, densityNum, densityDen, densityNumNat, densityDenNat]

def densityCheckAll : Bool :=
  residueList.all fun r =>
    (List.range 6).all fun j =>
      if hj : j < 6 then
        let jf : Fin 6 := ⟨j, hj⟩
        let m := densityNumNat jf
        let d := densityDenNat jf
        sqNormLeRat ((uConstBall r j).sub ((uLinBall r j).mulReal (RBall.rat (j : ℤ) 6))) m d &&
        sqNormLeRat ((uConstBall r j).sub ((uLinBall r j).mulReal (RBall.rat ((j : ℤ) + 1) 6))) m d &&
        sqNormLeRat (vConstBall r j) m d
      else true

lemma densityCheckAll_true : densityCheckAll = true := by decide +kernel

noncomputable def uAmplitude (n j : ℕ) (t : ℝ) : ℂ :=
  -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
    ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

noncomputable def vAmplitude (n j : ℕ) : ℂ :=
  2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
    Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

lemma amplitude_endpoints (n : ℕ) (hn : n % 12 ∈ residues) (j : Fin 6) :
    ‖uAmplitude n j.val ((j.val : ℝ) / 6)‖ ≤ densityCap j ∧
    ‖uAmplitude n j.val (((j.val : ℝ) + 1) / 6)‖ ≤ densityCap j ∧
    ‖vAmplitude n j.val‖ ≤ densityCap j := by
  have hrmem : n % 12 ∈ residueList := by
    simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [residueList, List.mem_cons, List.not_mem_nil, or_false]; exact hn
  have hall := List.all_eq_true.mp densityCheckAll_true (n % 12) hrmem
  have hjmem : j.val ∈ List.range 6 := List.mem_range.mpr j.isLt
  have hchk := List.all_eq_true.mp hall j.val hjmem
  simp only [j.isLt, dite_true, Bool.and_eq_true] at hchk
  have hden_pos : 0 < densityDenNat j := by fin_cases j <;> norm_num [densityDenNat]
  rw [densityCap_eq_nat]
  refine ⟨?_, ?_, ?_⟩
  · have ht : (RBall.rat (j.val : ℤ) 6).Contains ((j.val : ℝ) / 6) := by
      simpa using RBall.contains_rat (j.val : ℤ) (by norm_num : 0 < 6)
    exact CBall_norm_le_rat (uFactor_contains n j.val ht) hden_pos hchk.1.1
  · have ht : (RBall.rat ((j.val : ℤ) + 1) 6).Contains (((j.val : ℝ) + 1) / 6) := by
      convert RBall.contains_rat ((j.val : ℤ) + 1) (by norm_num : 0 < 6) using 1; push_cast; ring
    exact CBall_norm_le_rat (uFactor_contains n j.val ht) hden_pos hchk.1.2
  · exact CBall_norm_le_rat (vConstBall_contains n j.val) hden_pos hchk.2

lemma uAmplitude_bound (n : ℕ) (hn : n % 12 ∈ residues) (j : Fin 6) {t : ℝ}
    (ht : (j.val : ℝ) / 6 ≤ t ∧ t ≤ ((j.val : ℝ) + 1) / 6) : ‖uAmplitude n j.val t‖ ≤ densityCap j := by
  obtain ⟨h0, h1, _⟩ := amplitude_endpoints n hn j
  let θ : ℝ := 6 * t - j.val
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith [ht.1]
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [ht.2]
  have hid : uAmplitude n j.val t = ((1 - θ : ℝ) : ℂ) * uAmplitude n j.val ((j.val : ℝ) / 6) +
      (θ : ℂ) * uAmplitude n j.val (((j.val : ℝ) + 1) / 6) := by
    unfold uAmplitude
    have hmul : ∀ (c s : ℂ), c * (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
        ((l : ℂ) / 6 - s) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) =
        -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
          c * (((l : ℂ) / 6 - s) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
      intro c s; rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
    rw [hmul, hmul, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro l _
    dsimp [θ]; push_cast; ring
  rw [hid]
  calc
    _ ≤ ‖((1 - θ : ℝ) : ℂ) * uAmplitude n j.val ((j.val : ℝ) / 6)‖ +
        ‖(θ : ℂ) * uAmplitude n j.val (((j.val : ℝ) + 1) / 6)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖uAmplitude n j.val ((j.val : ℝ) / 6)‖ +
        θ * ‖uAmplitude n j.val (((j.val : ℝ) + 1) / 6)‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ0,
        abs_of_nonneg (sub_nonneg.mpr hθ1)]
    _ ≤ (1 - θ) * densityCap j + θ * densityCap j := by gcongr
    _ = densityCap j := by ring

lemma basis_density_bounds (n : ℕ) (hn : n % 12 ∈ residues) (j : Fin 6) {t : ℝ}
    (ht : (j.val : ℝ) / 6 ≤ t ∧ t ≤ ((j.val : ℝ) + 1) / 6) :
    ‖u n j.val t‖ ≤ densityCap j ∧ ‖v n j.val t‖ ≤ densityCap j := by
  have hu_eq : u n j.val t = Complex.exp (-Complex.I * Real.pi * t * n) * uAmplitude n j.val t := by
    unfold u uAmplitude; ring
  have hv_eq : v n j.val t = Complex.exp (-Complex.I * Real.pi * t * n) * vAmplitude n j.val := by
    unfold v vAmplitude; ring
  rw [hu_eq, hv_eq, norm_mul, norm_mul, phase_norm, one_mul, one_mul]
  exact ⟨uAmplitude_bound n hn j ht, (amplitude_endpoints n hn j).2.2⟩

end OAI.SharpPlanar.IntegerBasis


namespace OAI.SharpPlanar
open MeasureTheory
noncomputable def basisFunction (d : Bool) (n j : ℕ) (t : ℝ) : ℂ :=
  if d then v n j t else u n j t
noncomputable def columnVector (n : Node) (d : Bool) : X := lp.single 1 (n, d) 1

lemma density_column (n : Node) (d : Bool) (j : ℕ) (t : ℝ) :
    density (positiveData (columnVector n d)) j t = basisFunction d n.val j t := by
  classical
  unfold density positiveData columnVector
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  rw [tsum_eq_single n]
  · cases d <;> simp [basisFunction, lp.single_apply]
  · intro k hk
    have hf : (k, false) ≠ (n, d) := fun h => hk (congrArg Prod.fst h)
    have ht : (k, true) ≠ (n, d) := fun h => hk (congrArg Prod.fst h)
    simp [Pi.single_eq_of_ne hf, Pi.single_eq_of_ne ht]

lemma S_column_value (n m : Node) (d : Bool) :
    S (columnVector n d) (m, false) = -K (positiveData (columnVector n d)) 0 m.val / Q m.val := by
  simp [S_apply, Scoords]

lemma S_column_derivative (n m : Node) (d : Bool) :
    S (columnVector n d) (m, true) =
      (D m.val * K (positiveData (columnVector n d)) 0 m.val -
        K (positiveData (columnVector n d)) 1 m.val) / Q m.val := by
  simp [S_apply, Scoords]
end OAI.SharpPlanar



namespace OAI

/-!
# Contact data for cardinal interpolation

The prescribed contacts and their Gaussian transforms give summable right hand sides for the interpolation equations.
-/

namespace SharpPlanar
noncomputable def transformedJets (p : CardinalData) (ni : Node×Bool) : ℝ :=
  if ni.2 then (D ni.1.val*K p 0 ni.1.val-K p 1 ni.1.val)/Q ni.1.val
  else -K p 0 ni.1.val/Q ni.1.val
noncomputable def dataMass (p : CardinalData) : ℝ :=
  25*|p.C|+densityBound*(|p.c₀|+|p.d₀|+‖p.x‖)
lemma dataMass_nonneg (p : CardinalData) : 0 ≤ dataMass p := by
  unfold dataMass
  exact add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
    (mul_nonneg densityBound_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)))
lemma transformedJets_bound (p : CardinalData) (ni : Node×Bool) :
    |transformedJets p ni| ≤ allNodeWeight*dataMass p*
      (kernelEnvelope 0 ni.1.val+kernelEnvelope 1 ni.1.val) := by
  have he0 := kernelEnvelope_nonneg 0 (ni.1.val:ℝ)
  have he1 := kernelEnvelope_nonneg 1 (ni.1.val:ℝ)
  have hd := dataMass_nonneg p
  have hq := Q_pos ni.1.val
  have h0 := K_bound p 0 (Nat.cast_nonneg ni.1.val)
  have h1 := K_bound p 1 (Nat.cast_nonneg ni.1.val)
  change |K p 0 ni.1.val| ≤ dataMass p*kernelEnvelope 0 ni.1.val at h0
  change |K p 1 ni.1.val| ≤ dataMass p*kernelEnvelope 1 ni.1.val at h1
  have hlocal : |transformedJets p ni| ≤ nodeWeight ni.1.val*dataMass p*
      (kernelEnvelope 0 ni.1.val+kernelEnvelope 1 ni.1.val) := by
    unfold transformedJets nodeWeight
    split
    · rw [abs_div,abs_of_pos hq]
      calc
        _ ≤ (|D ni.1.val| *|K p 0 ni.1.val|+|K p 1 ni.1.val|)/Q ni.1.val := by
          apply div_le_div_of_nonneg_right _ hq.le
          exact (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ (|D ni.1.val| *(dataMass p*kernelEnvelope 0 ni.1.val)+dataMass p*kernelEnvelope 1 ni.1.val)/Q ni.1.val := by gcongr
        _ ≤ _ := by
          apply (div_le_iff₀ hq).mpr
          field_simp
          nlinarith [mul_nonneg (abs_nonneg (D ni.1.val)) (mul_nonneg hd he1),mul_nonneg hd he0]
    · rw [abs_div,abs_neg,abs_of_pos hq]
      calc
        _ ≤ (dataMass p*kernelEnvelope 0 ni.1.val)/Q ni.1.val := by gcongr
        _ ≤ _ := by
          apply (div_le_iff₀ hq).mpr
          field_simp
          nlinarith [mul_nonneg (abs_nonneg (D ni.1.val)) (mul_nonneg hd (add_nonneg he0 he1)),mul_nonneg hd he1]
  exact hlocal.trans (by gcongr; exact nodeWeight_le ni.1)
lemma transformedJets_summable (p : CardinalData) : Summable (fun ni => |transformedJets p ni|) := by
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ni => transformedJets_bound p ni)
    (pairEnvelope_summable.mul_left _)
noncomputable def transformedJetList (p : CardinalData) : X :=
  ⟨transformedJets p,memℓp_gen (by simpa using transformedJets_summable p)⟩
noncomputable def firstNode : Node := ⟨1,by norm_num [residues]⟩
noncomputable def contactList : X := columnVector firstNode true
noncomputable def g₁ : X := transformedJetList (fixed₂ 0)-contactList
noncomputable def g₂ : X := transformedJetList (fixed₁ 0)

end SharpPlanar

end OAI


namespace OAI

/-!
# Fixed and summable parts of cardinal data

Splitting cardinal data separates the fixed coefficients from the absolutely summable interpolation unknowns.
-/

namespace SharpPlanar
open MeasureTheory
noncomputable def fixedPart (p : CardinalData) : CardinalData := ⟨p.C,p.c₀,p.d₀,0⟩
lemma density_split (p : CardinalData) (j : ℕ) (t : ℝ) :
    density p j t = density (fixedPart p) j t+density (positiveData p.x) j t := by
  simp only [density,fixedPart,positiveData,lp.coeFn_zero,Pi.zero_apply,
    Complex.ofReal_zero,zero_mul,zero_add,tsum_zero,add_zero]
lemma K_split (p : CardinalData) (ell : ℕ) (s : ℝ) :
    K p ell s = K (fixedPart p) ell s+K (positiveData p.x) ell s := by
  have hp (j : ℕ) (hj : j<6) :
      (∫t in (j:ℝ)/6..((j:ℝ)+1)/6, density p j t*kernelMoment ell s t) =
      (∫t in (j:ℝ)/6..((j:ℝ)+1)/6, density (fixedPart p) j t*kernelMoment ell s t)+
      (∫t in (j:ℝ)/6..((j:ℝ)+1)/6, density (positiveData p.x) j t*kernelMoment ell s t) := by
    rw [← intervalIntegral.integral_add (piece_integrable _ ell j hj s) (piece_integrable _ ell j hj s)]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [density_split,add_mul]
  unfold K
  simp only [fixedPart,positiveData,Complex.ofReal_zero,zero_mul,zero_add]
  rw [← Complex.add_re,add_assoc,← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact hp j (Finset.mem_range.mp hj)
lemma K_fixed₁ (x : X) (ell : ℕ) (s : ℝ) :
    K (fixed₁ x) ell s=K (fixed₁ 0) ell s+K (positiveData x) ell s := K_split _ _ _
lemma K_fixed₂ (x : X) (ell : ℕ) (s : ℝ) :
    K (fixed₂ x) ell s=K (fixed₂ 0) ell s+K (positiveData x) ell s := K_split _ _ _
lemma transformedJets_fixed₁ (x : X) (ni : Node×Bool) :
    transformedJets (fixed₁ x) ni=transformedJets (fixed₁ 0) ni + S x ni := by
  change _=transformedJets (fixed₁ 0) ni+Scoords x ni
  simp only [transformedJets,Scoords]
  split
  · rw [K_fixed₁ x 0 _,K_fixed₁ x 1 _]; ring
  · rw [K_fixed₁ x 0 _]; ring
lemma transformedJets_fixed₂ (x : X) (ni : Node×Bool) :
    transformedJets (fixed₂ x) ni=transformedJets (fixed₂ 0) ni + S x ni := by
  change _=transformedJets (fixed₂ 0) ni+Scoords x ni
  simp only [transformedJets,Scoords]
  split
  · rw [K_fixed₂ x 0 _,K_fixed₂ x 1 _]; ring
  · rw [K_fixed₂ x 0 _]; ring
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open scoped BigOperators
abbrev L1Finite (ι : Type*) := PiLp 1 (fun _ : ι => ℝ)

section
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

noncomputable def matrixL1 (A : Matrix ι κ ℝ) : L1Finite κ →L[ℝ] L1Finite ι :=
  (Matrix.toLpLin 1 1 A).toContinuousLinearMap
omit [DecidableEq ι] in
lemma matrixL1_apply (A : Matrix ι κ ℝ) (x : L1Finite κ) (i : ι) :
    matrixL1 A x i = ∑ j, A i j*x j := rfl
omit [DecidableEq ι] in
lemma l1Finite_norm (x : L1Finite ι) : ‖x‖ = ∑ i, |x i| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 x

omit [DecidableEq ι] in
lemma matrixL1_mul (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    matrixL1 (A*B) = (matrixL1 A).comp (matrixL1 B) := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toLpLin 1 1 (A*B) x = Matrix.toLpLin 1 1 A (Matrix.toLpLin 1 1 B x)
  rw [Matrix.toLpLin_mul (q:=1)]
  rfl
omit [DecidableEq ι] in
lemma matrixL1_sub (A B : Matrix ι κ ℝ) :
    matrixL1 (A-B) = matrixL1 A-matrixL1 B := by
  ext x i
  simp [matrixL1_apply,sub_mul,Finset.sum_sub_distrib]
lemma matrixL1_one : matrixL1 (1:Matrix ι ι ℝ) = 1 := by
  ext x i
  simp [matrixL1_apply,Matrix.one_apply]

omit [DecidableEq ι] in
lemma matrixL1_norm_le {A : Matrix ι κ ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ j, ∑ i, |A i j| ≤ b) : ‖matrixL1 A‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  rw [l1Finite_norm,l1Finite_norm,Finset.mul_sum]
  calc
    ∑ i, |matrixL1 A x i| ≤ ∑ i, ∑ j, |A i j| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      rw [matrixL1_apply]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => A i j*x j) Finset.univ
    _ = ∑ j, (∑ i, |A i j|)* |x j| := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, b* |x j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)

omit [DecidableEq ι] in
lemma matrixL1_norm_lt [Nonempty κ] {A : Matrix ι κ ℝ} {b : ℝ}
    (hA : ∀ j, ∑ i, |A i j| < b) : ‖matrixL1 A‖ < b := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j : κ => ∑ i, |A i j|) Finset.univ_nonempty
  exact (matrixL1_norm_le (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    (fun k => hj k (Finset.mem_univ _))).trans_lt (hA j)
end

section Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

lemma approximate_inverse_bijective (A W : E →L[ℝ] E) (h : ‖1-W*A‖ < 1) :
    Function.Bijective A := by
  have hu : IsUnit (W*A) := by
    convert isUnit_one_sub_of_norm_lt_one h using 1
    abel
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
  have hai : Function.Injective A := by
    intro x y hxy
    apply hi
    change W (A x) = W (A y)
    rw [hxy]
  exact ⟨hai,LinearMap.injective_iff_surjective.mp hai⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma approximate_inverse_estimate (A W : E →L[ℝ] E) {δ : ℝ}
    (hd : δ < 1) (h : ‖1-W*A‖ ≤ δ) (x : E) :
    ‖x‖ ≤ ‖W (A x)‖/(1-δ) := by
  have he : x = W (A x)+(1-W*A) x := by simp
  have hx : ‖x‖ ≤ ‖W (A x)‖+δ*‖x‖ := calc
    _ = ‖W (A x)+(1-W*A) x‖ := congrArg norm he
    _ ≤ ‖W (A x)‖+‖(1-W*A) x‖ := norm_add_le _ _
    _ ≤ ‖W (A x)‖+δ*‖x‖ := add_le_add le_rfl ((1-W*A).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  apply (le_div_iff₀ (by linarith : 0 < 1-δ)).mpr
  nlinarith
end Inverse
end SharpPlanar

end OAI


namespace OAI

/-!
# Finite node coordinates

These coordinates enumerate the value and derivative data on the first
triangular shell nodes in the planar Fourier interpolation problem.
-/

namespace SharpPlanar.Numerical

def node1 : Node := ⟨1,by norm_num [residues]⟩
def node3 : Node := ⟨3,by norm_num [residues]⟩
def node4 : Node := ⟨4,by norm_num [residues]⟩
def jNode : Fin 6 → Node := ![node1,node3,node4,node1,node3,node4]
def jDeriv : Fin 6 → Bool := ![false,false,false,true,true,true]
def node7 : Node := ⟨7,by norm_num [residues]⟩
def node9 : Node := ⟨9,by norm_num [residues]⟩
def node12 : Node := ⟨12,by norm_num [residues]⟩
def node13 : Node := ⟨13,by norm_num [residues]⟩
def node15 : Node := ⟨15,by norm_num [residues]⟩
def node16 : Node := ⟨16,by norm_num [residues]⟩
def lNode : Fin 12 → Node := ![node7,node9,node12,node13,node15,node16,node7,node9,node12,node13,node15,node16]
def lDeriv : Fin 12 → Bool := ![false,false,false,false,false,false,true,true,true,true,true,true]
open scoped BigOperators
def eNode : Fin 48 → Node := ![⟨7,by norm_num [residues]⟩,⟨9,by norm_num [residues]⟩,⟨12,by norm_num [residues]⟩,⟨13,by norm_num [residues]⟩,⟨15,by norm_num [residues]⟩,⟨16,by norm_num [residues]⟩,⟨19,by norm_num [residues]⟩,⟨21,by norm_num [residues]⟩,⟨24,by norm_num [residues]⟩,⟨25,by norm_num [residues]⟩,⟨27,by norm_num [residues]⟩,⟨28,by norm_num [residues]⟩,⟨31,by norm_num [residues]⟩,⟨33,by norm_num [residues]⟩,⟨36,by norm_num [residues]⟩,⟨37,by norm_num [residues]⟩,⟨39,by norm_num [residues]⟩,⟨40,by norm_num [residues]⟩,⟨43,by norm_num [residues]⟩,⟨45,by norm_num [residues]⟩,⟨48,by norm_num [residues]⟩,⟨49,by norm_num [residues]⟩,⟨51,by norm_num [residues]⟩,⟨52,by norm_num [residues]⟩,⟨55,by norm_num [residues]⟩,⟨57,by norm_num [residues]⟩,⟨60,by norm_num [residues]⟩,⟨61,by norm_num [residues]⟩,⟨63,by norm_num [residues]⟩,⟨64,by norm_num [residues]⟩,⟨67,by norm_num [residues]⟩,⟨69,by norm_num [residues]⟩,⟨72,by norm_num [residues]⟩,⟨73,by norm_num [residues]⟩,⟨75,by norm_num [residues]⟩,⟨76,by norm_num [residues]⟩,⟨79,by norm_num [residues]⟩,⟨81,by norm_num [residues]⟩,⟨84,by norm_num [residues]⟩,⟨85,by norm_num [residues]⟩,⟨87,by norm_num [residues]⟩,⟨88,by norm_num [residues]⟩,⟨91,by norm_num [residues]⟩,⟨93,by norm_num [residues]⟩,⟨96,by norm_num [residues]⟩,⟨97,by norm_num [residues]⟩,⟨99,by norm_num [residues]⟩,⟨100,by norm_num [residues]⟩]
def centralIndex (i : Fin 6) : Node × Bool := (jNode i,jDeriv i)
def exteriorIndex (i : Fin 48 × Fin 2) : Node × Bool := (eNode i.1,decide (i.2.val=1))
abbrev FiniteIndex := Fin 6 ⊕ (Fin 48 × Fin 2)
def finiteIndex : FiniteIndex → Node × Bool := Sum.elim centralIndex exteriorIndex
def lowExteriorIndex (i : Fin 12) : Node × Bool := (lNode i,lDeriv i)
lemma centralIndex_injective : Function.Injective centralIndex := by decide +kernel
lemma exteriorIndex_injective : Function.Injective exteriorIndex := by decide +kernel
lemma finiteIndex_injective : Function.Injective finiteIndex := by decide +kernel
lemma lowExteriorIndex_injective : Function.Injective lowExteriorIndex := by decide +kernel
lemma centralIndex_bound (i : Fin 6) : (centralIndex i).1.val ≤ 4 := by revert i; decide +kernel
lemma exteriorIndex_bound (i : Fin 48 × Fin 2) : 4 < (exteriorIndex i).1.val ∧ (exteriorIndex i).1.val ≤ 100 := by revert i; decide +kernel
lemma finiteIndex_bound (i : FiniteIndex) : (finiteIndex i).1.val ≤ 100 := by revert i; decide +kernel
lemma lowExteriorIndex_bound (i : Fin 12) : 4 < (lowExteriorIndex i).1.val ∧ (lowExteriorIndex i).1.val ≤ 16 := by revert i; decide +kernel
lemma finiteIndex_cover_check : ∀ n : Fin 101, 0<n.val ∧ n.val%12∈residues → ∀ d : Bool,
    ∃ i : FiniteIndex, (finiteIndex i).1.val=n.val ∧ (finiteIndex i).2=d := by decide +kernel
lemma finiteIndex_range (n : Node) (d : Bool) : (∃ i, finiteIndex i = (n,d)) ↔ n.val ≤ 100 := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := finiteIndex_bound i
    simpa only [hi] using hh
  · intro hn
    obtain ⟨i,hin,hid⟩ := finiteIndex_cover_check ⟨n.val,Nat.lt_succ_of_le hn⟩ n.prop d
    exact ⟨i,Prod.ext (Subtype.ext hin) hid⟩
lemma exteriorIndex_cover_check : ∀ n : Fin 101, 4<n.val ∧ n.val%12∈residues → ∀ d : Bool,
    ∃ i : Fin 48 × Fin 2, (exteriorIndex i).1.val=n.val ∧ (exteriorIndex i).2=d := by decide +kernel
lemma exteriorIndex_range (n : Node) (d : Bool) : (∃ i, exteriorIndex i = (n,d)) ↔ 4<n.val ∧ n.val ≤ 100 := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := exteriorIndex_bound i
    simpa only [hi] using hh
  · rintro ⟨hn,hm⟩
    obtain ⟨i,hin,hid⟩ := exteriorIndex_cover_check ⟨n.val,Nat.lt_succ_of_le hm⟩ ⟨hn,n.prop.2⟩ d
    exact ⟨i,Prod.ext (Subtype.ext hin) hid⟩
lemma lowExteriorIndex_cover_check : ∀ n : Fin 17, 4<n.val ∧ n.val%12∈residues → ∀ d : Bool,
    ∃ i : Fin 12, (lowExteriorIndex i).1.val=n.val ∧ (lowExteriorIndex i).2=d := by decide +kernel
lemma lowExteriorIndex_range (n : Node) (d : Bool) : (∃ i, lowExteriorIndex i = (n,d)) ↔ 4<n.val ∧ n.val ≤ 16 := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := lowExteriorIndex_bound i
    simpa only [hi] using hh
  · rintro ⟨hn,hm⟩
    obtain ⟨i,hin,hid⟩ := lowExteriorIndex_cover_check ⟨n.val,Nat.lt_succ_of_le hm⟩ ⟨hn,n.prop.2⟩ d
    exact ⟨i,Prod.ext (Subtype.ext hin) hid⟩
end SharpPlanar.Numerical

end OAI


namespace OAI

open scoped BigOperators ENNReal
namespace SharpPlanar
lemma X_norm_scalar (x : X) : ‖x‖ = ∑' i : Node × Bool, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one,Real.rpow_one,one_div_one,Real.norm_eq_abs]
section
variable {ι : Type*} [Fintype ι]
  (e : ι → Node × Bool) (he : Function.Injective e)
noncomputable def finiteRestrictionLinear : X →ₗ[ℝ] L1Finite ι where
  toFun x := WithLp.toLp 1 (fun i => x (e i))
  map_add' := by intro x y; ext i; rfl
  map_smul' := by intro r x; ext i; rfl
include he in
lemma finiteRestriction_bound (x : X) : ‖finiteRestrictionLinear e x‖ ≤ 1*‖x‖ := by
  rw [l1Finite_norm,X_norm_scalar,one_mul]
  change (∑ i, |x (e i)|) ≤ _
  simpa only [tsum_fintype, Function.comp_apply] using tsum_comp_le_tsum_of_inj (X_summable x) (fun _ => abs_nonneg _) he
noncomputable def finiteRestriction : X →L[ℝ] L1Finite ι :=
  (finiteRestrictionLinear e).mkContinuous 1 (finiteRestriction_bound e he)
lemma finiteRestriction_apply (x : X) (i : ι) : finiteRestriction e he x i = x (e i) := rfl
noncomputable def finiteEmbeddingLinear : L1Finite ι →ₗ[ℝ] X where
  toFun x := ∑ i, lp.single 1 (e i) (x i)
  map_add' := by intro x y; simp only [PiLp.add_apply,lp.single_add,Finset.sum_add_distrib]
  map_smul' := by intro r x; simp only [PiLp.smul_apply,lp.single_smul,Finset.smul_sum]; rfl
lemma finiteEmbedding_bound (x : L1Finite ι) : ‖finiteEmbeddingLinear e x‖ ≤ 1*‖x‖ := by
  rw [one_mul,l1Finite_norm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => by simp [lp.norm_single]))
noncomputable def finiteEmbedding : L1Finite ι →L[ℝ] X :=
  (finiteEmbeddingLinear e).mkContinuous 1 (finiteEmbedding_bound e)
lemma finiteEmbedding_apply (x : L1Finite ι) (i : Node × Bool) :
    finiteEmbedding e x i = ∑ j, if e j=i then x j else 0 := by
  change (∑ j, lp.single 1 (e j) (x j) : X) i = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.single_apply, Pi.single_apply, eq_comm]
lemma finiteRestriction_embedding (x : L1Finite ι) :
    finiteRestriction e he (finiteEmbedding e x) = x := by
  classical
  ext i
  rw [finiteRestriction_apply,finiteEmbedding_apply]
  simp only [he.eq_iff]
  simp
include he in
lemma finiteEmbedding_norm (x : L1Finite ι) : ‖finiteEmbedding e x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (finiteEmbedding_bound e x).trans_eq (one_mul _)
  · have hh := finiteRestriction_bound e he (finiteEmbedding e x)
    change ‖finiteRestriction e he (finiteEmbedding e x)‖ ≤ _ at hh
    simpa only [finiteRestriction_embedding,one_mul] using hh
lemma finiteRestriction_norm : ‖finiteRestriction e he‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (finiteRestriction_bound e he)
lemma finiteEmbedding_norm_le : ‖finiteEmbedding e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (finiteEmbedding_bound e)
end
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (e : ι → Node × Bool) (he : Function.Injective e)
  (f : κ → Node × Bool)
lemma compressed_S_matrix :
    (finiteRestriction e he).comp (S.comp (finiteEmbedding f)) =
      matrixL1 (fun i j => S (lp.single 1 (f j) 1) (e i)) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply,finiteRestriction_apply]
  change S (∑ j, lp.single 1 (f j) (x j)) (e i) = _
  rw [map_sum]
  simp only [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (lp.single 1 (f j) (x j) : X) = (x j) • (lp.single 1 (f j) 1 : X) := by
    rw [← lp.single_smul]; simp
  rw [hs,map_smul]
  change x j * S (lp.single 1 (f j) 1) (e i) = S (lp.single 1 (f j) 1) (e i) * x j
  ring
end
end SharpPlanar

end OAI


namespace OAI

/-!
# Finite coordinate projections

Restriction and extension identify the first shell coordinates with a finite
subspace of the absolutely summable interpolation space.
-/

namespace SharpPlanar
open scoped BigOperators
section
variable {ι : Type*} [Fintype ι]
  (e : ι → Node × Bool) (he : Function.Injective e)
lemma finiteProjection_apply (x : X) (k : Node × Bool) :
    finiteEmbedding e (finiteRestriction e he x) k = if ∃ i, e i=k then x k else 0 := by
  classical
  rw [finiteEmbedding_apply]
  split_ifs with h
  · obtain ⟨i,rfl⟩ := h
    simp only [he.eq_iff, finiteRestriction_apply]
    simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (fun hh => h ⟨i,hh⟩)]
end
end SharpPlanar

namespace SharpPlanar.Numerical
open scoped BigOperators
noncomputable abbrev RJ := finiteRestriction centralIndex centralIndex_injective
noncomputable abbrev IJ := finiteEmbedding centralIndex
noncomputable abbrev RE := finiteRestriction exteriorIndex exteriorIndex_injective
noncomputable abbrev IE := finiteEmbedding exteriorIndex
noncomputable abbrev RF := finiteRestriction finiteIndex finiteIndex_injective
noncomputable abbrev IF := finiteEmbedding finiteIndex
noncomputable abbrev RL := finiteRestriction lowExteriorIndex lowExteriorIndex_injective
noncomputable abbrev IL := finiteEmbedding lowExteriorIndex
end SharpPlanar.Numerical

end OAI


namespace OAI

/-!
# Finite decompositions of ℓ¹ coordinates

The central and exterior coordinate blocks give an additive decomposition of the ℓ¹ norm.
-/

namespace SharpPlanar
open scoped BigOperators
section
variable {ι κ : Type*}
noncomputable def l1Left (x : L1Finite (ι ⊕ κ)) : L1Finite ι :=
  WithLp.toLp 1 (fun i => x (Sum.inl i))
noncomputable def l1Right (x : L1Finite (ι ⊕ κ)) : L1Finite κ :=
  WithLp.toLp 1 (fun i => x (Sum.inr i))
lemma l1Left_apply (x : L1Finite (ι ⊕ κ)) (i : ι) : l1Left x i = x (Sum.inl i) := rfl
lemma l1Right_apply (x : L1Finite (ι ⊕ κ)) (i : κ) : l1Right x i = x (Sum.inr i) := rfl
lemma l1Split_norm [Fintype ι] [Fintype κ] (x : L1Finite (ι ⊕ κ)) :
    ‖x‖ = ‖l1Left x‖+‖l1Right x‖ := by
  classical
  rw [l1Finite_norm, l1Finite_norm, l1Finite_norm, Fintype.sum_sum_type]
  rfl
end
end SharpPlanar
namespace SharpPlanar.Numerical
lemma finiteEmbedding_split (x : L1Finite FiniteIndex) :
    finiteEmbedding finiteIndex x = finiteEmbedding centralIndex (l1Left x) +
      finiteEmbedding exteriorIndex (l1Right x) := by
  ext k
  change finiteEmbedding finiteIndex x k = finiteEmbedding centralIndex (l1Left x) k + finiteEmbedding exteriorIndex (l1Right x) k
  simp only [finiteEmbedding_apply]
  change (∑ j, if finiteIndex j=k then x j else 0) =
    (∑ j, if centralIndex j=k then l1Left x j else 0)+
    (∑ j, if exteriorIndex j=k then l1Right x j else 0)
  rw [Fintype.sum_sum_type]
  rfl
lemma finiteRestriction_left (x : X) :
    l1Left (finiteRestriction finiteIndex finiteIndex_injective x) =
      finiteRestriction centralIndex centralIndex_injective x := by ext i; rfl
lemma finiteRestriction_right (x : X) :
    l1Right (finiteRestriction finiteIndex finiteIndex_injective x) =
      finiteRestriction exteriorIndex exteriorIndex_injective x := by ext i; rfl
end SharpPlanar.Numerical

end OAI


namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

open scoped BigOperators
namespace SharpPlanar


def tableRaw : ℕ → ℤ × ℤ × ℤ × ℤ
  | 1 => (-670689128, -6398628799, -250018302, 4107732082)
  | 3 => (93524468, 564897270, -186215974, -65204793)
  | 4 => (-64146977, 121133118, 82882809, -327822296)
  | 7 => (-1358193, -16329465, 1979670, 21637038)
  | 9 => (-2932910, -940875, 3636920, 2145806)
  | 12 => (3646952, -34846939, -6005382, 34369042)
  | 13 => (3183411, 63030995, -574123, -75237042)
  | 15 => (11390977, 27049982, -11312377, -34985096)
  | 16 => (-5593246, 13405071, 5915710, -10980954)
  | 19 => (54905, -1515007, -120136, 1498351)
  | 21 => (-210208, -634307, 177992, 747946)
  | 24 => (976077, -804949, -1037705, 105643)
  | 25 => (-824472, 7003719, 1011732, -6510015)
  | 27 => (611891, 4536095, -428528, -4440927)
  | 28 => (-472882, -107613, 399655, 403751)
  | 31 => (30744, -112653, -31773, 90515)
  | 33 => (-4974, -105568, 1240, 99081)
  | 36 => (128313, 246018, -114876, -267388)
  | 37 => (-176685, 505187, 166591, -396209)
  | 39 => (-21638, 472037, 32128, -402283)
  | 40 => (-18461, -165597, 10836, 164974)
  | 43 => (4565, -2296, -4050, 547)
  | 45 => (1477, -10734, -1524, 8978)
  | 48 => (10748, 50050, -8611, -45048)
  | 49 => (-20506, 7495, 17354, -266)
  | 51 => (-10361, 29035, 9641, -21534)
  | 52 => (2121, -26523, -2269, 23159)
  | 55 => (425, 858, -344, -839)
  | 57 => (302, -632, -266, 463)
  | 60 => (382, 5658, -231, -4688)
  | 61 => (-1481, -4320, 1140, 4098)
  | 63 => (-1494, -352, 1265, 647)
  | 64 => (558, -2609, -491, 2114)
  | 67 => (21, 169, -14, -145)
  | 69 => (34, 13, -28, -18)
  | 72 => (-55, 394, 53, -301)
  | 73 => (-21, -805, 5, 685)
  | 75 => (-136, -379, 108, 338)
  | 76 => (70, -144, -58, 104)
  | 79 => (-1, 19, 1, -15)
  | 81 => (2, 9, -2, -8)
  | 84 => (-13, 3, 11, 0)
  | 85 => (13, -87, -11, 70)
  | 87 => (-6, -60, 4, 49)
  | 88 => (6, 5, -4, -5)
  | 91 => (0, 1, 0, -1)
  | 93 => (0, 1, 0, -1)
  | 96 => (-2, -4, 1, 3)
  | 97 => (2, -6, -2, 4)
  | 99 => (0, -6, 0, 5)
  | 100 => (0, 2, 0, -2)
  | _ => (0,0,0,0)

def tableC (i : Bool) (n : ℕ) : ℚ :=
  if n = 0 then (if i then 0 else 1)
  else (if i then (tableRaw n).2.2.1 else (tableRaw n).1)/10000000000

def tableD (i : Bool) (n : ℕ) : ℚ :=
  if n = 0 then (if i then -46/125 else 11/25)
  else (if i then (tableRaw n).2.2.2 else (tableRaw n).2.1)/10000000000

def tableConstant (i : Bool) : ℚ := if i then 17/1000 else -13/1000

def tableNodes : Finset ℕ := {1, 3, 4, 7, 9, 12, 13, 15, 16, 19, 21, 24, 25, 27, 28, 31, 33, 36, 37, 39, 40, 43, 45, 48, 49, 51, 52, 55, 57, 60, 61, 63, 64, 67, 69, 72, 73, 75, 76, 79, 81, 84, 85, 87, 88, 91, 93, 96, 97, 99, 100}

def tableAllNodes : Finset ℕ := insert 0 tableNodes

end SharpPlanar
end OAI


namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar
open Numerical
lemma tableRaw_large {n : ℕ} (hn : 100<n) : tableRaw n=(0,0,0,0) := by
  unfold tableRaw
  split <;> first | omega | rfl
lemma tableC_large (a : Bool) {n : ℕ} (hn : 100<n) : tableC a n=0 := by
  simp [tableC,tableRaw_large hn,show n≠0 by omega]
lemma tableD_large (a : Bool) {n : ℕ} (hn : 100<n) : tableD a n=0 := by
  simp [tableD,tableRaw_large hn,show n≠0 by omega]
noncomputable def tableCoords (a : Bool) (ni : Node×Bool) : ℝ :=
  if ni.2 then (tableD a ni.1.val:ℝ) else (tableC a ni.1.val:ℝ)
lemma tableCoords_mem (a : Bool) : Memℓp (tableCoords a) 1 := by
  classical
  apply memℓp_gen
  have hs : (Function.support (fun ni => |tableCoords a ni|)).Finite := by
    apply (Set.finite_range finiteIndex).subset
    intro ni hni
    change (∃ i, finiteIndex i=ni)
    have hindex : (∃ i, finiteIndex i=ni) ↔ ni.1.val≤100 := by
      rcases ni with ⟨n,d⟩
      exact finiteIndex_range n d
    rw [hindex]
    by_contra hn
    have hn' : 100<ni.1.val := by omega
    have hz : tableCoords a ni=0 := by
      simp [tableCoords,tableD_large a hn',tableC_large a hn']
    exact hni (by simp [hz])
  simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using summable_of_hasFiniteSupport hs
noncomputable def tableList (a : Bool) : X := ⟨tableCoords a,tableCoords_mem a⟩
lemma tableList_apply (a : Bool) (ni : Node×Bool) :
    tableList a ni = if ni.2 then (tableD a ni.1.val:ℝ) else (tableC a ni.1.val:ℝ) := rfl
noncomputable def tableData (a : Bool) : CardinalData :=
  ⟨(tableConstant a:ℝ),(tableC a 0:ℝ),(tableD a 0:ℝ),tableList a⟩
lemma tableData_false : tableData false=fixed₁ (tableList false) := by
  simp [tableData,tableConstant,tableC,tableD,fixed₁]
lemma tableData_true : tableData true=fixed₂ (tableList true) := by
  simp [tableData,tableConstant,tableC,tableD,fixed₂]
lemma tableList_discard (a : Bool) : tableList a-IF (RF (tableList a))=0 := by
  apply lp.ext; funext ni
  have hh := finiteProjection_apply finiteIndex finiteIndex_injective (tableList a) ni
  change IF (RF (tableList a)) ni = _ at hh
  rw [lp.coeFn_sub,Pi.sub_apply,hh]
  rcases ni with ⟨n,d⟩
  simp only [finiteIndex_range]
  split
  · simp
  · have hn : 100<n.val := by omega
    simp [tableList_apply,tableD_large a hn,tableC_large a hn]
end SharpPlanar

end OAI


namespace OAI.SharpPlanar
open Numerical
lemma contactList_apply (n : Node) (d : Bool) :
    contactList (n, d) = if n.val = 1 ∧ d = true then 1 else 0 := by
  classical
  unfold contactList columnVector
  rw [lp.single_apply]
  by_cases hn : n.val = 1
  · have he : n = firstNode := Subtype.ext hn
    subst n; cases d <;> simp [firstNode]
  · have he : n ≠ firstNode := fun hh => hn (congrArg Subtype.val hh)
    simp [hn, he]

noncomputable def tableResidual (a : Bool) : X :=
  if a then tableList true - S (tableList false) - g₂
  else tableList false - S (tableList true) - g₁

lemma tableResidual_apply (a : Bool) (n : Node) (d : Bool) :
    tableResidual a (n, d) =
      (if d then (tableD a n.val : ℝ) else (tableC a n.val : ℝ)) -
      transformedJets (tableData (!a)) (n, d) +
      (if a = false ∧ n.val = 1 ∧ d = true then 1 else 0) := by
  cases a
  · have h := transformedJets_fixed₂ (tableList true) (n, d)
    rw [← tableData_true] at h
    change tableList false (n, d) - S (tableList true) (n, d) -
      (transformedJets (fixed₂ 0) (n, d) - contactList (n, d)) = _
    rw [tableList_apply, contactList_apply]
    simp only [Bool.not_false, true_and]
    rw [h]; ring
  · have h := transformedJets_fixed₁ (tableList false) (n, d)
    rw [← tableData_false] at h
    change tableList true (n, d) - S (tableList false) (n, d) -
      transformedJets (fixed₁ 0) (n, d) = _
    rw [tableList_apply]
    simp only [Bool.not_true, Bool.true_eq_false, false_and, ite_false, add_zero]
    rw [h]; ring

noncomputable def tableH (a : Bool) (s : ℝ) : ℝ :=
  cardinal (tableData a) s + K (tableData (!a)) 0 s
noncomputable def tableHJet (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (tableData a) ell s + K (tableData (!a)) ell s
lemma tableHJet_zero (a : Bool) : tableHJet a 0 = tableH a := by
  funext s; rw [tableHJet, ← cardinal_eq_cardinalSeries]; rfl
end OAI.SharpPlanar


namespace OAI.SharpPlanar.OpFast

open scoped BigOperators
open MeasureTheory Complex
open OAI.SharpPlanar OAI.SharpPlanar.Numerical OAI.SharpPlanar.IntegerBasis
  OAI.SharpPlanar.FastBall OAI.SharpPlanar.FastGrid

-- Exact integer Wplus and Wminus matrices (scaled by 10000)
def WplusInt : Fin 6 → Fin 6 → ℤ := ![
  ![4159, 4452, -2003, -10467, -2421, -1683],
  ![2714, 6573, 1689, 8258, 104, -335],
  ![-4675, 4785, 7003, -13100, -1355, -1163],
  ![36853, -37142, 27514, 105973, 1100, 2012],
  ![57838, -56941, 36296, 158623, 29097, 17293],
  ![-4705, 3589, -3311, -11932, -2562, 6919]
]

def WminusInt : Fin 6 → Fin 6 → ℤ := ![
  ![13265, -1358, -385, -381, 815, -164],
  ![616, 10426, 686, -484, 182, 775],
  ![-146, 4, 9842, 215, 267, 179],
  ![-2761, 2483, -958, 5174, -328, 206],
  ![-615, -861, 730, -1388, 5619, -4370],
  ![874, 820, 1148, -431, 905, 11927]
]

-- Exponential bounds on the quadrature disks
lemma exp_pi_div_six_le : Real.exp (Real.pi / 6) ≤ (169 : ℝ) / 100 := by
  have hx0 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hx1 : Real.pi / 6 ≤ (5236 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hb := Real.exp_bound (x := Real.pi / 6) (n := 5) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have hsum : ∑ m ∈ Finset.range 5, (Real.pi / 6) ^ m / (m.factorial : ℝ) ≤
      ∑ m ∈ Finset.range 5, ((5236 : ℝ) / 10000) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_le_sum; intro m _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 m) (Nat.cast_nonneg _)
  have hrem : |Real.pi / 6| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤
      ((5236 : ℝ) / 10000) ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) := by
    rw [abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 5) (by positivity)
  have hnum : (∑ m ∈ Finset.range 5, ((5236 : ℝ) / 10000) ^ m / (m.factorial : ℝ)) +
      ((5236 : ℝ) / 10000) ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤ 169 / 100 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_81pi_div_1000_le : Real.exp (81 * Real.pi / 1000) ≤ (129 : ℝ) / 100 := by
  have hx0 : (0 : ℝ) ≤ 81 * Real.pi / 1000 := by positivity
  have hx1 : 81 * Real.pi / 1000 ≤ (2545 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hb := Real.exp_bound (x := 81 * Real.pi / 1000) (n := 4) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have hsum : ∑ m ∈ Finset.range 4, (81 * Real.pi / 1000) ^ m / (m.factorial : ℝ) ≤
      ∑ m ∈ Finset.range 4, ((2545 : ℝ) / 10000) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_le_sum; intro m _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 m) (Nat.cast_nonneg _)
  have hrem : |81 * Real.pi / 1000| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤
      ((2545 : ℝ) / 10000) ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) := by
    rw [abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 4) (by positivity)
  have hnum : (∑ m ∈ Finset.range 4, ((2545 : ℝ) / 10000) ^ m / (m.factorial : ℝ)) +
      ((2545 : ℝ) / 10000) ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤ 129 / 100 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

-- Analytic disk bounds for general n and ell <= 1
noncomputable def complexU (n j : ℕ) (t : ℂ) : ℂ :=
  -2 * (Real.pi : ℂ) ^ 2 * Complex.exp (-Complex.I * Real.pi * t * n) *
    ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

noncomputable def complexV (n j : ℕ) (t : ℂ) : ℂ :=
  2 * Complex.I * Real.pi * Complex.exp (-Complex.I * Real.pi * t * n) *
    ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)

noncomputable def complexBasis (d : Bool) (n j : ℕ) (t : ℂ) : ℂ :=
  if d then complexV n j t else complexU n j t

lemma complexU_real (n j : ℕ) (t : ℝ) : complexU n j t = u n j t := rfl
lemma complexV_real (n j : ℕ) (t : ℝ) : complexV n j t = v n j t := rfl
lemma complexBasis_real (d : Bool) (n j : ℕ) (t : ℝ) : complexBasis d n j t = basisFunction d n j t := by
  cases d <;> rfl

lemma complexU_diff (n j : ℕ) : Differentiable ℂ (complexU n j) := by unfold complexU; fun_prop
lemma complexV_diff (n j : ℕ) : Differentiable ℂ (complexV n j) := by unfold complexV; fun_prop
lemma complexBasis_diff (d : Bool) (n j : ℕ) : Differentiable ℂ (complexBasis d n j) := by
  cases d; exact complexU_diff n j; exact complexV_diff n j

lemma disk_phase_bound_gen {j n : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖Complex.exp (-Complex.I * Real.pi * t * n)‖ ≤ ((169 : ℝ) / 100) ^ n := by
  have h1 : ‖Complex.exp (-Complex.I * Real.pi * t * n)‖ ≤ Real.exp ((n : ℝ) * (Real.pi / 6)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have ht' := (disk_coordinate_bounds hj ht).2.2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      mul_zero, sub_zero, neg_zero, Complex.mul_im, zero_add]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hn0]
  rw [Real.exp_nat_mul] at h1
  exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_pi_div_six_le n)

lemma complexU_disk_bound_gen {j n : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexU n j t‖ ≤ 250 * ((169 : ℝ) / 100) ^ n := by
  have hs : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)‖ ≤ (13 / 12) * 10 := by
    calc _ ≤ ∑ l ∈ Finset.Icc (j + 1) 6,
          ‖((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.Icc (j + 1) 6, (13 / 12) * ‖Pcoeff l‖ := by
        apply Finset.sum_le_sum; intro l hl
        rw [norm_mul, norm_mul, atom_phase_norm, mul_one]
        exact mul_le_mul_of_nonneg_right (disk_frequency_distance hj hl ht) (norm_nonneg _)
      _ ≤ (13 / 12) * 10 := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (positive_coeff_mass_le j) (by norm_num)
  unfold complexU
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc _ ≤ 2 * Real.pi ^ 2 * ((169 : ℝ) / 100) ^ n * ((13 / 12) * 10) := by
        gcongr; exact disk_phase_bound_gen hj ht
    _ ≤ _ := by
      have hp := Real.pi_lt_d2; have hp0 := Real.pi_pos
      have hp2 : Real.pi ^ 2 < 10 := by nlinarith
      have he : (0 : ℝ) ≤ ((169 : ℝ) / 100) ^ n := by positivity
      nlinarith

lemma complexV_disk_bound_gen {j n : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexV n j t‖ ≤ 250 * ((169 : ℝ) / 100) ^ n := by
  have hs : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)‖ ≤ 10 := by
    calc _ ≤ ∑ l ∈ Finset.Icc (j + 1) 6, ‖Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.Icc (j + 1) 6, ‖Pcoeff l‖ := by simp only [norm_mul, atom_phase_norm, mul_one]
      _ ≤ 10 := positive_coeff_mass_le j
  unfold complexV
  simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc _ ≤ 2 * Real.pi * ((169 : ℝ) / 100) ^ n * 10 := by
        gcongr; exact disk_phase_bound_gen hj ht
    _ ≤ _ := by
      have hpi := Real.pi_lt_d2; have he : (0 : ℝ) ≤ ((169 : ℝ) / 100) ^ n := by positivity
      nlinarith

lemma complexBasis_disk_bound_gen (d : Bool) {j n : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexBasis d n j t‖ ≤ 250 * ((169 : ℝ) / 100) ^ n := by
  cases d
  · exact complexU_disk_bound_gen hj ht
  · exact complexV_disk_bound_gen hj ht

noncomputable def complexKernelMom (ell : ℕ) (m : ℝ) (t : ℂ) : ℂ :=
  complexLambda t * (Complex.I * Real.pi * complexZ t) ^ ell *
    Complex.exp (Complex.I * Real.pi * complexZ t * m)

lemma complexKernelMom_real (ell : ℕ) (m t : ℝ) : complexKernelMom ell m t = kernelMoment ell m t := by
  unfold complexKernelMom kernelMoment
  rw [complexLambda_real, complexZ_real]

lemma complexLambda_diffContOnCl {j : ℕ} (hj : j < 6) :
    DiffContOnCl ℂ complexLambda (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
  have hne : ∀ t ∈ Metric.closedBall (diskCenter j : ℂ) (1 / 6), ((b : ℂ) * (t + Complex.I * (h : ℂ))) ≠ 0 := by
    intro t ht; rw [Metric.mem_closedBall, dist_eq_norm] at ht
    exact mul_ne_zero (by exact_mod_cast b_pos.ne') (disk_denominator_ne hj ht)
  refine ⟨?_, ?_⟩
  · intro t ht
    exact ((differentiableAt_const (Complex.I)).div
      ((differentiableAt_const (b : ℂ)).mul (differentiableAt_id.add (differentiableAt_const (Complex.I * (h : ℂ)))))
      (hne t (Metric.ball_subset_closedBall ht))).differentiableWithinAt
  · rw [closure_ball (diskCenter j : ℂ) (by norm_num : (1 / 6 : ℝ) ≠ 0)]
    intro t ht
    exact (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) (hne t ht)).continuousWithinAt

lemma complexZ_diffContOnCl {j : ℕ} (hj : j < 6) :
    DiffContOnCl ℂ complexZ (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
  have hne : ∀ t ∈ Metric.closedBall (diskCenter j : ℂ) (1 / 6), (t + Complex.I * (h : ℂ)) ≠ 0 := by
    intro t ht; rw [Metric.mem_closedBall, dist_eq_norm] at ht; exact disk_denominator_ne hj ht
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (((differentiableAt_const (-(B : ℂ))).div
      (differentiableAt_id.add (differentiableAt_const (Complex.I * (h : ℂ)))) (hne t (Metric.ball_subset_closedBall ht))).sub
      (differentiableAt_const (Complex.I * (h : ℂ)))).differentiableWithinAt
  · rw [closure_ball (diskCenter j : ℂ) (by norm_num : (1 / 6 : ℝ) ≠ 0)]
    intro t ht
    exact ((continuousAt_const.div
      (continuousAt_id.add continuousAt_const) (hne t ht)).sub continuousAt_const).continuousWithinAt

lemma complexKernelMom_diffContOnCl {j : ℕ} (hj : j < 6) (ell : ℕ) (m : ℝ) :
    DiffContOnCl ℂ (complexKernelMom ell m) (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
  have hL := complexLambda_diffContOnCl hj
  have hZ := complexZ_diffContOnCl hj
  unfold complexKernelMom
  have h1 : DiffContOnCl ℂ (fun t => (Complex.I * Real.pi * complexZ t) ^ ell)
      (Metric.ball (diskCenter j : ℂ) (1 / 6)) :=
    ⟨fun t ht => (((differentiableAt_const (Complex.I * (Real.pi : ℂ))).mul (hZ.differentiableOn t ht |>.differentiableAt
        (Metric.isOpen_ball.mem_nhds ht))).pow ell).differentiableWithinAt,
     (continuousOn_const.mul hZ.continuousOn).pow ell⟩
  have h2 : DiffContOnCl ℂ (fun t => Complex.exp (Complex.I * Real.pi * complexZ t * m))
      (Metric.ball (diskCenter j : ℂ) (1 / 6)) :=
    ⟨fun t ht => (Complex.differentiableAt_exp.comp t
        (((differentiableAt_const (Complex.I * (Real.pi : ℂ))).mul (hZ.differentiableOn t ht |>.differentiableAt
          (Metric.isOpen_ball.mem_nhds ht))).mul (differentiableAt_const (m : ℂ)))).differentiableWithinAt,
     Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hZ.continuousOn).mul continuousOn_const)⟩
  exact ⟨fun t ht => ((hL.differentiableOn t ht).mul (h1.differentiableOn t ht)).mul (h2.differentiableOn t ht),
    (hL.continuousOn.mul h1.continuousOn).mul h2.continuousOn⟩

lemma complexKernelMom_disk_bound {j m ell : ℕ} (hj : j < 6) (hell : ell ≤ 1) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexKernelMom ell m t‖ ≤ 100 * ((129 : ℝ) / 100) ^ m := by
  have htn := (disk_z_bound hj ht).le
  have hti := (disk_z_imaginary_simple hj ht).le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have he : ‖Complex.exp (Complex.I * Real.pi * complexZ t * m)‖ ≤ ((129 : ℝ) / 100) ^ m := by
    calc ‖Complex.exp (Complex.I * Real.pi * complexZ t * m)‖
        ≤ Real.exp (Real.pi * (m : ℝ) * (81 / 1000)) := phase_exp_norm_bound hm0 hti
      _ = (Real.exp (81 * Real.pi / 1000)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((129 : ℝ) / 100) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le exp_81pi_div_1000_le m
  have hp : ‖(Complex.I * Real.pi * complexZ t) ^ ell‖ ≤ 20 := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_lt_d2
    have hz20 : Real.pi * ‖complexZ t‖ ≤ 20 := by nlinarith [Real.pi_pos]
    interval_cases ell
    · norm_num
    · simpa using hz20
  unfold complexKernelMom
  rw [norm_mul, norm_mul]
  calc _ ≤ (5 * 20) * ((129 : ℝ) / 100) ^ m :=
        mul_le_mul (mul_le_mul (disk_lambda_bound hj ht).le hp (norm_nonneg _) (by norm_num))
          he (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num


-- Table complex density + weighted disk bound (m <= 100, ell <= 1)
def tableNodeList : List ℕ :=
  [1, 3, 4, 7, 9, 12, 13, 15, 16, 19, 21, 24, 25, 27, 28, 31, 33, 36, 37, 39, 40,
   43, 45, 48, 49, 51, 52, 55, 57, 60, 61, 63, 64, 67, 69, 72, 73, 75, 76, 79, 81,
   84, 85, 87, 88, 91, 93, 96, 97, 99, 100]

def tableCInt (a : Bool) (n : ℕ) : ℤ :=
  if a then (tableRaw n).2.2.1 else (tableRaw n).1

def tableDInt (a : Bool) (n : ℕ) : ℤ :=
  if a then (tableRaw n).2.2.2 else (tableRaw n).2.1

lemma tableNodeList_sorted : List.Pairwise (· ≤ ·) (0 :: tableNodeList) := by decide +kernel
lemma tableNodeList_nodup : tableNodeList.Nodup := by decide +kernel
lemma tableNodeList_mem_node (n : ℕ) (hn : n ∈ tableNodeList) : 0 < n ∧ n % 12 ∈ residues := by
  have h : ∀ k ∈ tableNodeList, 0 < k ∧ k % 12 ∈ residues := by decide +kernel
  exact h n hn
lemma tableNodeList_eq_finset : tableNodeList.toFinset = tableNodes := by decide +kernel

noncomputable def tableComplexDensity (a : Bool) (j : ℕ) (t : ℂ) : ℂ :=
  ((tableC a 0 : ℝ) : ℂ) * complexU 0 j t + ((tableD a 0 : ℝ) : ℂ) * complexV 0 j t +
    ∑ n ∈ tableNodes, (((tableC a n : ℝ) : ℂ) * complexU n j t + ((tableD a n : ℝ) : ℂ) * complexV n j t)

lemma tableComplexDensity_diff (a : Bool) (j : ℕ) : Differentiable ℂ (tableComplexDensity a j) := by
  unfold tableComplexDensity
  refine ((differentiable_const _).mul (complexU_diff 0 j) |>.add
    ((differentiable_const _).mul (complexV_diff 0 j))).add ?_
  exact Differentiable.fun_sum fun n _ =>
    ((differentiable_const _).mul (complexU_diff n j)).add ((differentiable_const _).mul (complexV_diff n j))

lemma tableComplexDensity_real (a : Bool) (j : ℕ) (t : ℝ) :
    tableComplexDensity a j t = density (tableData a) j t := by
  let S : Finset Node := (tableNodeList.attach.map fun x => (⟨x.val, tableNodeList_mem_node x.val x.prop⟩ : Node)).toFinset
  have hsum : (∑ n ∈ tableNodes, (((tableC a n : ℝ) : ℂ) * u n j t + ((tableD a n : ℝ) : ℂ) * v n j t)) =
      ∑' n : Node, ((((tableData a).x (n, false) : ℝ) : ℂ) * u n.val j t +
        (((tableData a).x (n, true) : ℝ) : ℂ) * v n.val j t) := by
    rw [tsum_eq_sum (s := S)]
    · symm
      apply Finset.sum_nbij (fun n : Node => n.val)
      · intro n hn
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hn
        rcases hn with ⟨⟨k, hk⟩, hkn⟩
        have : n.val = k := congrArg Subtype.val hkn.symm
        rw [← tableNodeList_eq_finset]; simpa [this] using hk
      · intro n1 _ n2 _ heq; exact Subtype.ext heq
      · intro m hm
        rw [← tableNodeList_eq_finset] at hm
        have hm' : m ∈ tableNodeList := List.mem_toFinset.mp hm
        refine ⟨⟨m, tableNodeList_mem_node m hm'⟩, ?_, rfl⟩
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨⟨m, hm'⟩, List.mem_attach _ _, rfl⟩
      · intro n _; simp only [tableData, tableList_apply, Bool.false_eq_true, ite_false, ite_true]
    · intro n hn
      have hnot : n.val ∉ tableNodeList := by
        intro hmem; apply hn
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
        exact ⟨⟨n.val, hmem⟩, Subtype.ext rfl⟩
      have hraw : tableRaw n.val = (0, 0, 0, 0) := by
        by_cases h100 : 100 < n.val
        · exact tableRaw_large h100
        · have : ∀ k : Fin 101, 0 < k.val ∧ k.val % 12 ∈ residues → k.val ∈ tableNodeList := by decide +kernel
          exact absurd (this ⟨n.val, by omega⟩ n.prop) hnot
      have hne : n.val ≠ 0 := n.prop.1.ne'
      simp [tableData, tableList_apply, tableC, tableD, hne, hraw]
  unfold tableComplexDensity density
  simp only [complexU_real, complexV_real, hsum]
  rfl

def pow169Scaled : ℕ → ℕ
  | 0 => 10000
  | n + 1 => (pow169Scaled n * 169 + 99) / 100

lemma pow169_le_scaled (n : ℕ) : ((169 : ℝ) / 100) ^ n ≤ (pow169Scaled n : ℝ) / 10000 := by
  induction n with
  | zero => norm_num [pow169Scaled]
  | succ n ih =>
    rw [pow_succ]
    have hmul : ((169 : ℝ) / 100) ^ n * (169 / 100) ≤ ((pow169Scaled n : ℝ) / 10000) * (169 / 100) :=
      mul_le_mul_of_nonneg_right ih (by norm_num)
    have hceil : pow169Scaled n * 169 ≤ ((pow169Scaled n * 169 + 99) / 100) * 100 := by omega
    have hceilR : ((pow169Scaled n * 169 : ℕ) : ℝ) ≤ (((pow169Scaled n * 169 + 99) / 100 * 100 : ℕ) : ℝ) := by
      exact_mod_cast hceil
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hceilR
    change (pow169Scaled n : ℝ) * 169 ≤ (pow169Scaled (n + 1) : ℝ) * 100 at hceilR
    linarith

def tableWeightedMassNat (a : Bool) : ℕ :=
  (tableNodeList.map fun n => ((tableCInt a n).natAbs + (tableDInt a n).natAbs) * pow169Scaled n).sum

lemma tableWeightedMassNat_lt (a : Bool) : tableWeightedMassNat a < 4999 * 10 ^ 24 := by
  cases a <;> decide +kernel

lemma tableComplexDensity_disk_bound (a : Bool) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖tableComplexDensity a j t‖ ≤ 250 * (5 * (10 : ℝ) ^ 13) := by
  unfold tableComplexDensity
  have h0 : ‖((tableC a 0 : ℝ) : ℂ) * complexU 0 j t + ((tableD a 0 : ℝ) : ℂ) * complexV 0 j t‖ ≤
      250 * (|(tableC a 0 : ℝ)| + |(tableD a 0 : ℝ)|) := by
    calc _ ≤ ‖((tableC a 0 : ℝ) : ℂ) * complexU 0 j t‖ + ‖((tableD a 0 : ℝ) : ℂ) * complexV 0 j t‖ := norm_add_le _ _
      _ ≤ |(tableC a 0 : ℝ)| * (250 * ((169 : ℝ) / 100) ^ 0) + |(tableD a 0 : ℝ)| * (250 * ((169 : ℝ) / 100) ^ 0) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
        · exact complexU_disk_bound_gen hj ht
        · exact complexV_disk_bound_gen hj ht
      _ = _ := by ring
  have hs : ‖∑ n ∈ tableNodes, (((tableC a n : ℝ) : ℂ) * complexU n j t + ((tableD a n : ℝ) : ℂ) * complexV n j t)‖ ≤
      250 * ∑ n ∈ tableNodes, (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ n ∈ tableNodes, ‖((tableC a n : ℝ) : ℂ) * complexU n j t + ((tableD a n : ℝ) : ℂ) * complexV n j t‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro n _
        calc _ ≤ ‖((tableC a n : ℝ) : ℂ) * complexU n j t‖ + ‖((tableD a n : ℝ) : ℂ) * complexV n j t‖ := norm_add_le _ _
          _ ≤ |(tableC a n : ℝ)| * (250 * ((169 : ℝ) / 100) ^ n) + |(tableD a n : ℝ)| * (250 * ((169 : ℝ) / 100) ^ n) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
            · exact complexU_disk_bound_gen hj ht
            · exact complexV_disk_bound_gen hj ht
          _ = _ := by ring
  have hsum_le : ∑ n ∈ tableNodes, (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n ≤
      (tableWeightedMassNat a : ℝ) / (10 : ℝ) ^ 14 := by
    rw [← tableNodeList_eq_finset, List.sum_toFinset _ tableNodeList_nodup]
    unfold tableWeightedMassNat
    have hlist_le : ∀ (L : List ℕ), (∀ n ∈ L, n ≠ 0) →
        (L.map fun n => (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n).sum ≤
        ((L.map fun n => ((tableCInt a n).natAbs + (tableDInt a n).natAbs) * pow169Scaled n).sum : ℝ) / (10 : ℝ) ^ 14 := by
      intro L hL
      induction L with
      | nil => simp
      | cons n ns ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        have hne : n ≠ 0 := hL n (List.mem_cons_self ..)
        have hterm : (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n ≤
            ((((tableCInt a n).natAbs + (tableDInt a n).natAbs) * pow169Scaled n : ℕ) : ℝ) / (10 : ℝ) ^ 14 := by
          have hc : (tableC a n : ℝ) = (tableCInt a n : ℝ) / (10 : ℝ) ^ 10 := by cases a <;> (simp [tableC, tableCInt, hne]; norm_num)
          have hd : (tableD a n : ℝ) = (tableDInt a n : ℝ) / (10 : ℝ) ^ 10 := by cases a <;> (simp [tableD, tableDInt, hne]; norm_num)
          have h1 : |(tableC a n : ℝ)| + |(tableD a n : ℝ)| = (((tableCInt a n).natAbs + (tableDInt a n).natAbs : ℕ) : ℝ) / (10 : ℝ) ^ 10 := by
            rw [hc, hd, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 10),
              abs_int_cast_natAbs, abs_int_cast_natAbs, Nat.cast_add, add_div]
          rw [h1]
          calc _ ≤ ((((tableCInt a n).natAbs + (tableDInt a n).natAbs : ℕ) : ℝ) / (10 : ℝ) ^ 10) * ((pow169Scaled n : ℝ) / 10000) :=
                mul_le_mul_of_nonneg_left (pow169_le_scaled n) (by positivity)
            _ = _ := by push_cast; ring
        exact add_le_add hterm (ih fun k hk => hL k (List.mem_cons_of_mem _ hk))
    exact hlist_le tableNodeList (fun n hn => (tableNodeList_mem_node n hn).1.ne')
  have hnatR : (tableWeightedMassNat a : ℝ) < (4999 : ℝ) * (10 : ℝ) ^ 24 := by
    exact_mod_cast tableWeightedMassNat_lt a
  have h0le : |(tableC a 0 : ℝ)| + |(tableD a 0 : ℝ)| ≤ 2 := by cases a <;> norm_num [tableC, tableD]
  have hqR : |(tableC a 0 : ℝ)| + |(tableD a 0 : ℝ)| +
      ∑ n ∈ tableNodes, (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n ≤ 5 * (10 : ℝ) ^ 13 := by
    have hdiv : (tableWeightedMassNat a : ℝ) / (10 : ℝ) ^ 14 < 4999 * (10 : ℝ) ^ 10 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  calc _ ≤ 250 * (|(tableC a 0 : ℝ)| + |(tableD a 0 : ℝ)| +
          ∑ n ∈ tableNodes, (|(tableC a n : ℝ)| + |(tableD a n : ℝ)|) * ((169 : ℝ) / 100) ^ n) := by
        have := (norm_add_le _ _).trans (add_le_add h0 hs); linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hqR (by norm_num)

lemma tableIntegrand_disk_bound (a : Bool) {j m ell : ℕ} (hj : j < 6)
    (hm : m ≤ 100) (hell : ell ≤ 1) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖tableComplexDensity a j t * complexKernelMom ell m t‖ ≤ (10 : ℝ) ^ 30 := by
  rw [norm_mul]
  have h1 := tableComplexDensity_disk_bound a hj ht
  have h2 := (complexKernelMom_disk_bound hj hell ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 129 / 100) hm) (by norm_num))
  have h129 : ((129 : ℝ) / 100) ^ 100 ≤ ((36 : ℝ) / 10) ^ 20 := by
    rw [show (100 : ℕ) = 5 * 20 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 20
  calc _ ≤ (250 * (5 * (10 : ℝ) ^ 13)) * (100 * ((129 : ℝ) / 100) ^ 100) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (250 * (5 * (10 : ℝ) ^ 13)) * (100 * ((36 : ℝ) / 10) ^ 20) := by gcongr
    _ ≤ _ := by norm_num

-- Q, invQ, D balls
def QBall (r : ℕ) : RBall :=
  let pi2 := piBall.mul piBall
  match r % 12 with
  | 0 | 4 => pi2.scaleRat 1 3
  | 1 | 3 => (pi2.scaleRat 2 3).mul ((RBall.rat 2 1).sub (bBall.scaleRat 2 1))
  | 7 | 9 => (pi2.scaleRat 2 3).mul ((RBall.rat 2 1).add (bBall.scaleRat 2 1))
  | _ => RBall.one

def invQBall (r : ℕ) : RBall := (QBall r).inv

def DBall (r : ℕ) : RBall :=
  match r % 12 with
  | 0 => (piBall.mul bBall).scaleRat (-7) 9
  | 1 => (piBall.mul ((RBall.rat 3 1).add (bBall.scaleRat 2 1))).scaleRat 1 18
  | 3 => (piBall.mul ((RBall.rat 3 1).add (bBall.scaleRat 2 1))).scaleRat (-1) 18
  | 4 => (piBall.mul bBall).scaleRat 7 9
  | 7 => (piBall.mul ((RBall.rat 3 1).sub (bBall.scaleRat 2 1))).scaleRat (-1) 18
  | 9 => (piBall.mul ((RBall.rat 3 1).sub (bBall.scaleRat 2 1))).scaleRat 1 18
  | _ => RBall.zero

def qOk : Bool :=
  residueList.all fun r => decide ((QBall r).rad < (QBall r).mid.natAbs)

lemma QBall_contains {n : ℕ} (hn : n % 12 ∈ residues) : (QBall n).Contains (Q n) := by
  rw [← Q_mod]
  have hpi2 : (piBall.mul piBall).Contains (Real.pi ^ 2) := by
    simpa [sq] using RBall.contains_mul piBall_contains piBall_contains
  have h2 : (RBall.rat 2 1).Contains (2 : ℝ) := by simpa using RBall.contains_rat 2 (by norm_num : 0 < 1)
  have h2b : (bBall.scaleRat 2 1).Contains (2 * b) := by
    have h := RBall.contains_scaleRat bBall_contains 2 (by norm_num : 0 < 1)
    rwa [show ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (√3 / 2) = 2 * b by unfold b; push_cast; ring] at h
  have hp13 : ((piBall.mul piBall).scaleRat 1 3).Contains (Real.pi ^ 2 / 3) := by
    have h := RBall.contains_scaleRat hpi2 1 (by norm_num : 0 < 3)
    rwa [show ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) * Real.pi ^ 2 = Real.pi ^ 2 / 3 by norm_num; ring] at h
  have hp23 : ((piBall.mul piBall).scaleRat 2 3).Contains (2 * Real.pi ^ 2 / 3) := by
    have h := RBall.contains_scaleRat hpi2 2 (by norm_num : 0 < 3)
    rwa [show ((2 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) * Real.pi ^ 2 = 2 * Real.pi ^ 2 / 3 by norm_num; ring] at h
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  unfold QBall
  rcases hn with hr | hr | hr | hr | hr | hr <;> rw [hr]
  · rw [Q_0]; exact hp13
  · rw [Q_1]; exact RBall.contains_mul hp23 (RBall.contains_sub h2 h2b)
  · rw [Q_3]; exact RBall.contains_mul hp23 (RBall.contains_sub h2 h2b)
  · rw [Q_4]; exact hp13
  · rw [Q_7]; exact RBall.contains_mul hp23 (RBall.contains_add h2 h2b)
  · rw [Q_9]; exact RBall.contains_mul hp23 (RBall.contains_add h2 h2b)

lemma invQBall_contains (hq : qOk = true) {n : ℕ} (hn : n % 12 ∈ residues) :
    (invQBall n).Contains (Q n)⁻¹ := by
  have hrm : n % 12 ∈ residueList := by
    simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [residueList, List.mem_cons, List.not_mem_nil, or_false]; exact hn
  have hpos := of_decide_eq_true (List.all_eq_true.mp hq (n % 12) hrm)
  have hmod : QBall n = QBall (n % 12) := by simp [QBall]
  unfold invQBall
  rw [hmod]
  exact RBall.contains_inv (by rw [← hmod]; exact QBall_contains hn) hpos

lemma DBall_contains {n : ℕ} (hn : n % 12 ∈ residues) : (DBall n).Contains (D n) := by
  rw [← D_mod]
  have hpb : (piBall.mul bBall).Contains (Real.pi * b) := by
    simpa only [b] using RBall.contains_mul piBall_contains bBall_contains
  have h3 : (RBall.rat 3 1).Contains (3 : ℝ) := by simpa using RBall.contains_rat 3 (by norm_num : 0 < 1)
  have h2b : (bBall.scaleRat 2 1).Contains (2 * b) := by
    have h := RBall.contains_scaleRat bBall_contains 2 (by norm_num : 0 < 1)
    rwa [show ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (√3 / 2) = 2 * b by unfold b; push_cast; ring] at h
  have hadd := RBall.contains_mul piBall_contains (RBall.contains_add h3 h2b)
  have hsub := RBall.contains_mul piBall_contains (RBall.contains_sub h3 h2b)
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  unfold DBall
  rcases hn with hr | hr | hr | hr | hr | hr <;> rw [hr]
  · rw [D_0]; have h := RBall.contains_scaleRat hpb (-7) (by norm_num : 0 < 9); rwa [show ((-7 : ℤ) : ℝ) / ((9 : ℕ) : ℝ) * (Real.pi * b) = -7 * Real.pi * b / 9 by push_cast; ring] at h
  · rw [D_1]; have h := RBall.contains_scaleRat hadd 1 (by norm_num : 0 < 18); rwa [show ((1 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) * (Real.pi * (3 + 2 * b)) = Real.pi * (3 + 2 * b) / 18 by push_cast; ring] at h
  · rw [D_3]; have h := RBall.contains_scaleRat hadd (-1) (by norm_num : 0 < 18); rwa [show ((-1 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) * (Real.pi * (3 + 2 * b)) = -Real.pi * (3 + 2 * b) / 18 by push_cast; ring] at h
  · rw [D_4]; have h := RBall.contains_scaleRat hpb 7 (by norm_num : 0 < 9); rwa [show ((7 : ℤ) : ℝ) / ((9 : ℕ) : ℝ) * (Real.pi * b) = 7 * Real.pi * b / 9 by push_cast; ring] at h
  · rw [D_7]; have h := RBall.contains_scaleRat hsub (-1) (by norm_num : 0 < 18); rwa [show ((-1 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) * (Real.pi * (3 - 2 * b)) = -Real.pi * (3 - 2 * b) / 18 by push_cast; ring] at h
  · rw [D_9]; have h := RBall.contains_scaleRat hsub 1 (by norm_num : 0 < 18); rwa [show ((1 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) * (Real.pi * (3 - 2 * b)) = Real.pi * (3 - 2 * b) / 18 by push_cast; ring] at h

-- Atom and exp checks (identical to HalfGapEngine, using CBall.expFast!)
def gridExpOk : Bool :=
  (List.range 6).all fun j =>
    (List.range 80).all fun v =>
      let tB := gridTBall j v
      let dsq := denomSqBall tB
      decide (dsq.rad < dsq.mid.natAbs) &&
      decide (5 * ((izPiBall tB).scaleRat 1 (2 ^ 6)).normBound ≤ scale)

def expNeg0Ok : Bool :=
  (List.range 80).all fun v =>
    let tB := gridTBall 0 v
    decide (5 * (((itPiBall tB).neg).scaleRat 1 (2 ^ 2)).normBound ≤ scale)

def atomOk : Bool :=
  (List.range 7).all fun (j : ℕ) =>
    let tB := RBall.rat j 6
    let dsq := denomSqBall tB
    decide (dsq.rad < dsq.mid.natAbs) &&
    decide (5 * ((izPiBall tB).scaleRat 1 (2 ^ 6)).normBound ≤ scale)

def expNeg0Ball (v : ℕ) : CBall := ((itPiBall (gridTBall 0 v)).neg).expFast 2
def expNegGridBall (j v : ℕ) : CBall := (phase12Ball ((12 - j) % 12)).mul (expNeg0Ball v)
def expZGridBall (j v : ℕ) : CBall := (izPiBall (gridTBall j v)).expFast 6

lemma expNegGridBall_contains (h0 : expNeg0Ok = true) {j v : ℕ} (hj : j < 6) (hv : v < 80) :
    (expNegGridBall j v).Contains (Complex.exp (-Complex.I * Real.pi * gridT j v)) := by
  have hchk := of_decide_eq_true (List.all_eq_true.mp h0 v (List.mem_range.mpr hv))
  have he0 : (expNeg0Ball v).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v)) := by
    unfold expNeg0Ball
    have ht := CBall.contains_neg (itPiBall_contains (gridTBall_contains 0 v))
    have he := CBall.contains_expFast ht 2 hchk
    convert he using 2; ring
  have hph : (phase12Ball ((12 - j) % 12)).Contains (Complex.exp (-Complex.I * Real.pi * ((j : ℝ) / 6))) := by
    rcases j with _ | j'
    · simpa using phase12Ball_contains 0
    · have h := phase12Ball_contains ((12 - (j' + 1)) % 12)
      convert h using 1
      have hm : (12 - (j' + 1)) % 12 = 12 - (j' + 1) := Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.cast_sub (by omega : j' + 1 ≤ 12)]
      push_cast
      have he : Complex.I * Real.pi * ((12 : ℂ) - ((j' : ℂ) + 1)) / 6 =
          -Complex.I * Real.pi * (((j' : ℂ) + 1) / 6) + 2 * Real.pi * Complex.I := by ring
      rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold expNegGridBall
  have hm := CBall.contains_mul hph he0
  rw [← Complex.exp_add] at hm
  convert hm using 2
  rw [gridT_shift]; push_cast; ring

lemma expZGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 80) :
    (expZGridBall j v).Contains (Complex.exp (Complex.I * Real.pi * z (gridT j v))) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  unfold expZGridBall
  exact CBall.contains_expFast (izPiBall_contains (gridTBall_contains j v) hchk.1) 6 hchk.2

lemma lamGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 80) :
    (lamBall (gridTBall j v)).Contains (lambda (gridT j v)) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact lamBall_contains (gridTBall_contains j v) hchk.1

lemma izPiGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 80) :
    (izPiBall (gridTBall j v)).Contains (Complex.I * Real.pi * z (gridT j v)) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact izPiBall_contains (gridTBall_contains j v) hchk.1

-- Helper: list-based RBall abs bound sum
lemma rball_abs_bound {b : RBall} {x : ℝ} (hb : b.Contains x) :
    (scale : ℝ) * |x| ≤ ((b.mid.natAbs + b.rad : ℕ) : ℝ) := by
  unfold RBall.Contains at hb
  have := abs_sub_abs_le_abs_sub ((scale : ℝ) * x) (b.mid : ℝ)
  rw [abs_mul, abs_of_pos scale_pos, abs_int_cast_natAbs] at this
  push_cast; linarith [hb]

lemma fin_sum_abs_lt_of_rball {n : ℕ} {bs : Fin n → RBall} {xs : Fin n → ℝ}
    (hb : ∀ i, (bs i).Contains (xs i)) {u : ℕ} {v : ℕ} (hv : 0 < v)
    (hc : (∑ i : Fin n, ((bs i).mid.natAbs + (bs i).rad)) * v < u * scale) :
    ∑ i : Fin n, |xs i| < (u : ℝ) / (v : ℝ) := by
  have hs := scale_pos
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsum : (scale : ℝ) * ∑ i : Fin n, |xs i| ≤ ((∑ i : Fin n, ((bs i).mid.natAbs + (bs i).rad) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => rball_abs_bound (hb i)
  have hcR : ((∑ i : Fin n, ((bs i).mid.natAbs + (bs i).rad) : ℕ) : ℝ) * (v : ℝ) < (u : ℝ) * (scale : ℝ) := by
    have : (((∑ i : Fin n, ((bs i).mid.natAbs + (bs i).rad)) * v : ℕ) : ℝ) < ((u * scale : ℕ) : ℝ) := by
      exact_mod_cast hc
    simpa only [Nat.cast_mul] using this
  rw [lt_div_iff₀ hvR]
  nlinarith


-- Single column S entry ball
def sEntryBall (m : ℕ) (e : Bool) (k0 k1 : RBall) : RBall :=
  if e then (((DBall m).mul k0).sub k1).mul (invQBall m)
  else (k0.neg).mul (invQBall m)

lemma sEntryBall_contains (hq : qOk = true) {n m : Node} {d e : Bool} {k0 k1 : RBall}
    (hk0 : k0.Contains (K (positiveData (columnVector n d)) 0 m.val))
    (hk1 : k1.Contains (K (positiveData (columnVector n d)) 1 m.val)) :
    (sEntryBall m.val e k0 k1).Contains (S (columnVector n d) (m, e)) := by
  cases e
  · simp only [sEntryBall, Bool.false_eq_true, ite_false]
    rw [S_column_value, div_eq_mul_inv]
    exact RBall.contains_mul (RBall.contains_neg hk0) (invQBall_contains hq m.prop.2)
  · simp only [sEntryBall, ite_true]
    rw [S_column_derivative, div_eq_mul_inv]
    exact RBall.contains_mul (RBall.contains_sub (RBall.contains_mul (DBall_contains m.prop.2) hk0) hk1)
      (invQBall_contains hq m.prop.2)

-- Residue index helper 0..5 for [0,1,3,4,7,9] and precomputed 6x6 u/v + 6-entry invQ/D tables
def resIdx (n : ℕ) : ℕ :=
  match n % 12 with
  | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | 7 => 4 | _ => 5

def resOfIdx : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | _ => 9

lemma resIdx_lt {n : ℕ} (hn : n % 12 ∈ residues) : resIdx n < 6 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hr | hr | hr | hr | hr | hr <;> simp [resIdx, hr]

lemma resOfIdx_resIdx {n : ℕ} (hn : n % 12 ∈ residues) : resOfIdx (resIdx n) = n % 12 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hr | hr | hr | hr | hr | hr <;> simp [resIdx, resOfIdx, hr]

def invQ6List : List RBall := residueList.map invQBall
def D6List : List RBall := residueList.map DBall

lemma invQ6List_getD {m : ℕ} (hm : m % 12 ∈ residues) :
    invQ6List.getD (resIdx m) RBall.one = invQBall m := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hr | hr | hr | hr | hr | hr <;> simp [invQ6List, residueList, resIdx, invQBall, QBall, hr]

lemma D6List_getD {m : ℕ} (hm : m % 12 ∈ residues) :
    D6List.getD (resIdx m) RBall.zero = DBall m := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hr | hr | hr | hr | hr | hr <;> simp [D6List, residueList, resIdx, DBall, hr]

def sEntryBallWith (invQ6 D6 : List RBall) (m : ℕ) (e : Bool) (k0 k1 : RBall) : RBall :=
  let ri := resIdx m
  let iq := invQ6.getD ri RBall.one
  if e then (((D6.getD ri RBall.zero).mul k0).sub k1).mul iq
  else (k0.neg).mul iq

lemma sEntryBallWith_eq {m : ℕ} (hm : m % 12 ∈ residues) (e : Bool) (k0 k1 : RBall) :
    sEntryBallWith invQ6List D6List m e k0 k1 = sEntryBall m e k0 k1 := by
  unfold sEntryBallWith sEntryBall; dsimp only
  rw [invQ6List_getD hm, D6List_getD hm]

def uConst6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => uConstBall r j
def uLin6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => uLinBall r j
def vConst6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => vConstBall r j

lemma map_piece_res_getD (f : ℕ → ℕ → CBall) {n j : ℕ} (hn : n % 12 ∈ residues) (hj : j < 6) :
    (((List.range 6).map fun k => residueList.map fun r => f r k).getD j []).getD (resIdx n) CBall.zero =
      f (n % 12) j := by
  have h1 : ((List.range 6).map fun k => residueList.map fun r => f r k).getD j [] =
      residueList.map fun r => f r j := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hj)]
    simp
  rw [h1]
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hr | hr | hr | hr | hr | hr <;> simp [residueList, resIdx, hr]


-- Atomic sums for K(tableData a, ell, m) and cardinalSeries(tableData true, 0, 0)
def atomCoeffBall (j : ℕ) : CBall :=
  if j = 0 then PcoeffBall 0 else (PcoeffBall j).scaleRat 2 1

lemma atomCoeffBall_contains (j : ℕ) :
    (atomCoeffBall j).Contains (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) := by
  unfold atomCoeffBall; split_ifs with h
  · exact PcoeffBall_contains 0
  · convert CBall.contains_scaleRat (PcoeffBall_contains j) 2 (by norm_num : 0 < 1) using 1; norm_num

-- Precomputed 7-element atomic bases for K: P_j * lam(j/6) and P_j * lam(j/6) * izPi(j/6)
def atomTrBase0 : List CBall :=
  (List.range 7).map fun j => (atomCoeffBall j).mul (lamBall (RBall.rat j 6))

def atomTrBase1 : List CBall :=
  (List.range 7).map fun j => ((atomCoeffBall j).mul (lamBall (RBall.rat j 6))).mul (izPiBall (RBall.rat j 6))

def atomExpZBase : List CBall :=
  (List.range 7).map fun (j : ℕ) => (izPiBall (RBall.rat j 6)).expFast 6

lemma list_sum_cball_contains : ∀ (bs : List CBall) (zs : List ℂ) (accB : CBall) (accZ : ℂ),
    (hlen : bs.length = zs.length) → accB.Contains accZ →
    (∀ i (hi : i < bs.length), (bs[i]).Contains (zs[i]'(by omega))) →
    (bs.foldl CBall.add accB).Contains (accZ + zs.sum)
  | [], [], accB, accZ, _, hacc, _ => by simpa using hacc
  | b :: bs, z :: zs, accB, accZ, hlen, hacc, hall => by
    simp only [List.foldl_cons, List.sum_cons]
    have ih := list_sum_cball_contains bs zs (accB.add b) (accZ + z) (by simpa using hlen)
      (CBall.contains_add hacc (hall 0 (by simp))) (fun i hi => hall (i + 1) (by simp; omega))
    convert ih using 1; ring
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

lemma atomTrDot_contains (hatom : atomOk = true) (a : Bool) (m : ℕ) (ell : ℕ) (hell : ell ≤ 1)
    {expList : List CBall} (hlen : expList.length = 7)
    (hexp : ∀ j (hj : j < 7), (expList[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m))) :
    let base := if ell = 0 then atomTrBase0 else atomTrBase1
    ((dotRe base expList).scaleRat (if a then 17 else -13) 1000).Contains
      (((tableData a).C : ℂ) * (Pcoeff 0 * kernelMoment ell m 0 +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell m ((j : ℝ) / 6))).re := by
  have hbase_len : (if ell = 0 then atomTrBase0 else atomTrBase1).length = 7 := by
    split_ifs <;> simp [atomTrBase0, atomTrBase1]
  have hdot := dotRe_contains (xs := if ell = 0 then atomTrBase0 else atomTrBase1) (ys := expList)
    (zs := (List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
      lambda ((j : ℝ) / 6) * (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell)
    (ws := (List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m))
    (by simp [hbase_len]) (by simp [hlen]) (by simp [hbase_len, hlen])
    (fun i hi => by
      have hi7 : i < 7 := by simp [hbase_len] at hi; exact hi
      have hchk := List.all_eq_true.mp hatom i (List.mem_range.mpr hi7)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have ht : (RBall.rat i 6).Contains ((i : ℝ) / 6) := by simpa using RBall.contains_rat i (by norm_num : 0 < 6)
      have hlam := lamBall_contains ht hchk.1
      have hiz := izPiBall_contains ht hchk.1
      interval_cases ell
      · simp only [ite_true, atomTrBase0, List.getElem_map, List.getElem_range, pow_zero, mul_one]
        exact CBall.contains_mul (atomCoeffBall_contains i) hlam
      · simp only [Nat.one_ne_zero, ite_false, atomTrBase1, List.getElem_map, List.getElem_range, pow_one]
        exact CBall.contains_mul (CBall.contains_mul (atomCoeffBall_contains i) hlam) hiz)
    (fun i hi => by
      have hi7 : i < 7 := by simp [hlen] at hi; exact hi
      simp only [List.getElem_map, List.getElem_range]
      exact hexp i hi7)
  have hterm : ∀ j : ℕ, (((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
      lambda ((j : ℝ) / 6) * (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell) *
      Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m)).re =
      ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * kernelMoment ell m ((j : ℝ) / 6)).re := by
    intro j; congr 1; unfold kernelMoment; push_cast; ring
  have hIcc6 : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hzip : List.zipWith (fun z w => (z * w).re)
      ((List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6) * (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell)
      ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m)) =
      (List.range 7).map fun (j : ℕ) => ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * kernelMoment ell m ((j : ℝ) / 6)).re := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]; exact hterm i
  have hsum_eq : (List.zipWith (fun z w => (z * w).re)
      ((List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6) * (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell)
      ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m))).sum =
      (Pcoeff 0 * kernelMoment ell m 0 + ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell m ((j : ℝ) / 6)).re := by
    rw [hzip, hIcc6, List.range_eq_range', show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] by rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Complex.add_re, Nat.cast_zero, zero_div, ite_true,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
      show (4 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 0 by decide, ite_false]
  rw [hsum_eq] at hdot
  have hsc := RBall.contains_scaleRat hdot (if a then 17 else -13) (by norm_num : 0 < 1000)
  convert hsc using 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  cases a <;> simp [tableData, tableConstant] <;> ring

-- Fast incremental power step for a 480-list
def stepPowList (en en2 en3 : List CBall) (prevN n : ℕ) (cur : List CBall) : List CBall :=
  match n - prevN with
  | 1 => List.zipWith CBall.mul cur en
  | 2 => List.zipWith CBall.mul cur en2
  | 3 => List.zipWith CBall.mul cur en3
  | _ => en.map fun e => e.powBin n

lemma stepPowList_contains {en en2 en3 cur : List CBall} {vals : List ℂ} {prevN n : ℕ}
    (hle : prevN ≤ n)
    (hlen : en.length = vals.length) (hlen2 : en2.length = vals.length) (hlen3 : en3.length = vals.length)
    (hlenc : cur.length = vals.length)
    (hen : ∀ i (hi : i < vals.length), (en[i]'(by omega)).Contains (vals[i]))
    (hen2 : ∀ i (hi : i < vals.length), (en2[i]'(by omega)).Contains (vals[i] ^ 2))
    (hen3 : ∀ i (hi : i < vals.length), (en3[i]'(by omega)).Contains (vals[i] ^ 3))
    (hcur : ∀ i (hi : i < vals.length), (cur[i]'(by omega)).Contains (vals[i] ^ prevN)) :
    let res := stepPowList en en2 en3 prevN n cur
    res.length = vals.length ∧ ∀ i (hi : i < vals.length) (hir : i < res.length), (res[i]'hir).Contains (vals[i] ^ n) := by
  unfold stepPowList
  split
  · rename_i hd
    have hn : n = prevN + 1 := by omega
    refine ⟨by simp [hlenc, hlen], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    have hm := CBall.contains_mul (hcur i hi) (hen i hi)
    rw [hn, pow_succ]; exact hm
  · rename_i hd
    have hn : n = prevN + 2 := by omega
    refine ⟨by simp [hlenc, hlen2], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    have hm := CBall.contains_mul (hcur i hi) (hen2 i hi)
    rw [hn, pow_add]; exact hm
  · rename_i hd
    have hn : n = prevN + 3 := by omega
    refine ⟨by simp [hlenc, hlen3], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    have hm := CBall.contains_mul (hcur i hi) (hen3 i hi)
    rw [hn, pow_add]; exact hm
  · refine ⟨by simp [hlen], fun i hi _ => ?_⟩
    simp only [List.getElem_map]
    exact CBall.contains_powBin (hen i hi) n

-- Exterior nodes list (matches eNode in Indices.lean!)
def eNodeList : List ℕ :=
  [7, 9, 12, 13, 15, 16, 19, 21, 24, 25, 27, 28, 31, 33, 36, 37, 39, 40,
   43, 45, 48, 49, 51, 52, 55, 57, 60, 61, 63, 64, 67, 69, 72, 73, 75, 76,
   79, 81, 84, 85, 87, 88, 91, 93, 96, 97, 99, 100]

lemma eNodeList_sorted : List.Pairwise (· ≤ ·) (4 :: eNodeList) := by decide +kernel
lemma eNodeList_eq_eNode : ∀ i : Fin 48, eNodeList.getD i.val 0 = (eNode i).val := by decide +kernel
lemma tableNodeList_split : tableNodeList = [1, 3, 4] ++ eNodeList := by decide +kernel

-- Check exterior Umat columns incrementally (walking eNodeList from cur = expNegs^4)

-- Residual check incrementally walking tableNodeList from m=0 (curZ = ones, atomCurZ = ones)
def resCoordErr (a : Bool) (m : ℕ) (k0 k1 : RBall) : ℕ :=
  let cB := RBall.rat (tableCInt a m) (10 ^ 10)
  let dB := RBall.rat (tableDInt a m) (10 ^ 10)
  let r0 := cB.add (k0.mul (invQBall m))
  let c1 := if !a && m == 1 then dB.add RBall.one else dB
  let r1 := c1.add ((k1.sub ((DBall m).mul k0)).mul (invQBall m))
  (r0.mid.natAbs + r0.rad) + (r1.mid.natAbs + r1.rad)

def resCoordErrWith (invQ6 D6 : List RBall) (a : Bool) (m : ℕ) (k0 k1 : RBall) : ℕ :=
  let ri := resIdx m
  let iq := invQ6.getD ri RBall.one
  let dm := D6.getD ri RBall.zero
  let cB := RBall.rat (tableCInt a m) (10 ^ 10)
  let dB := RBall.rat (tableDInt a m) (10 ^ 10)
  let r0 := cB.add (k0.mul iq)
  let c1 := if !a && m == 1 then dB.add RBall.one else dB
  let r1 := c1.add ((k1.sub (dm.mul k0)).mul iq)
  (r0.mid.natAbs + r0.rad) + (r1.mid.natAbs + r1.rad)

lemma resCoordErrWith_eq {m : ℕ} (hm : m % 12 ∈ residues) (a : Bool) (k0 k1 : RBall) :
    resCoordErrWith invQ6List D6List a m k0 k1 = resCoordErr a m k0 k1 := by
  simp only [resCoordErrWith, resCoordErr, invQ6List_getD hm, D6List_getD hm]

def checkResGo (invQ6 D6 : List RBall) (aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT : List CBall) :
    List ℕ → ℕ → List CBall → List CBall → ℕ → ℕ → Bool
  | [], _, _, _, sumF, sumT =>
    decide (sumF * (10 ^ 8) < 11 * scale) && decide (sumT * (10 ^ 8) < 11 * scale)
  | m :: ms, prevM, curZ, aCurZ, sumF, sumT =>
    let curZ1 := stepPowList ez ez2 ez3 prevM m curZ
    let aCurZ1 := stepPowList aez aez2 aez3 prevM m aCurZ
    forceCBallList curZ1 fun curZ' =>
    forceCBallList aCurZ1 fun aCurZ' =>
    forceRBall (((dotRe curZ' tLamT).widen (3 * 10 ^ 8)).add ((dotRe aTr0 aCurZ').scaleRat 17 1000)) fun kF0 =>
    forceRBall (((dotRe curZ' tIzT).widen (3 * 10 ^ 8)).add ((dotRe aTr1 aCurZ').scaleRat 17 1000)) fun kF1 =>
    forceRBall (((dotRe curZ' tLamF).widen (3 * 10 ^ 8)).add ((dotRe aTr0 aCurZ').scaleRat (-13) 1000)) fun kT0 =>
    forceRBall (((dotRe curZ' tIzF).widen (3 * 10 ^ 8)).add ((dotRe aTr1 aCurZ').scaleRat (-13) 1000)) fun kT1 =>
    let eF := resCoordErrWith invQ6 D6 false m kF0 kF1
    let eT := resCoordErrWith invQ6 D6 true m kT0 kT1
    forceNat (sumF + eF) fun sumF' =>
    forceNat (sumT + eT) fun sumT' =>
      checkResGo invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms m curZ' aCurZ' sumF' sumT'


def forceCBallListList : List (List CBall) → (List (List CBall) → α) → α
  | [], k => k []
  | xs :: xss, k => forceCBallList xs fun xs' => forceCBallListList xss fun xss' => k (xs' :: xss')

lemma forceCBallListList_eq (xss : List (List CBall)) (k : List (List CBall) → α) :
    forceCBallListList xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs xss ih => simp only [forceCBallListList, forceCBallList_eq, ih]

def forceCBallList3 (xss : List (List (List CBall))) (k : List (List (List CBall)) → α) : α :=
  match xss with
  | [] => k []
  | xs :: rest => forceCBallListList xs fun xs' => forceCBallList3 rest fun rest' => k (xs' :: rest')

lemma forceCBallList3_eq (xss : List (List (List CBall))) (k : List (List (List CBall)) → α) :
    forceCBallList3 xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs rest ih => simp only [forceCBallList3, forceCBallListList_eq, ih]

def forceRBallListList (xss : List (List RBall)) (k : List (List RBall) → α) : α :=
  match xss with
  | [] => k []
  | xs :: rest => forceRBallList xs fun xs' => forceRBallListList rest fun rest' => k (xs' :: rest')

lemma forceRBallListList_eq (xss : List (List RBall)) (k : List (List RBall) → α) :
    forceRBallListList xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs rest ih => simp only [forceRBallListList, forceRBallList_eq, ih]


lemma K_table_dotRe_contains (hatom : atomOk = true) {a : Bool} {m ell : ℕ}
    (hm : m ≤ 100) (hell : ell ≤ 1)
    {curZ tvec aCurZ : List CBall}
    (hc : curZ.length = 480) (htv : tvec.length = 480) (hac : aCurZ.length = 7)
    (hcur : ∀ i (hi : i < 480), (curZ[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)) * m)))
    (htvec : ∀ i (hi : i < 480), (tvec[i]'(by omega)).Contains
      (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity a (i / 80) (gridT (i / 80) (i % 80)) *
        lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ ell))
    (haCur : ∀ j (hj : j < 7), (aCurZ[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m))) :
    (((dotRe curZ tvec).widen (3 * 10 ^ 8)).add
      ((dotRe (if ell = 0 then atomTrBase0 else atomTrBase1) aCurZ).scaleRat (if a then 17 else -13) 1000)).Contains
      (K (tableData a) ell m) := by
  have hdot := dotRe_contains (xs := curZ) (ys := tvec)
    (zs := flatMap6x80 fun j v => Complex.exp (Complex.I * Real.pi * z (gridT j v) * m))
    (ws := flatMap6x80 fun j v => ((gridW v : ℝ) : ℂ) * tableComplexDensity a j (gridT j v) *
      lambda (gridT j v) * (Complex.I * Real.pi * z (gridT j v)) ^ ell)
    (by rw [hc, flatMap6x80_length]) (by rw [htv, flatMap6x80_length]) (by omega)
    (fun i hi => by have hi480 : i < 480 := (by omega); simpa only [flatMap6x80_getElem _ i hi480] using hcur i hi480)
    (fun i hi => by have hi480 : i < 480 := (by omega); simpa only [flatMap6x80_getElem _ i hi480] using htvec i hi480)
  rw [list_sum_flatMap6x80_zipWith] at hdot
  have hsum_eq : (∑ j : Fin 6, ∑ v : Fin 80, Complex.exp (Complex.I * Real.pi * z (gridT j.val v.val) * m) *
      (((gridW v.val : ℝ) : ℂ) * tableComplexDensity a j.val (gridT j.val v.val) *
        lambda (gridT j.val v.val) * (Complex.I * Real.pi * z (gridT j.val v.val)) ^ ell)) =
      ∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
        (tableComplexDensity a j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val)) := by
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro v _
    rw [complexKernelMom_real]; unfold kernelMoment; simp only [Complex.ofReal_natCast]; ring
  rw [hsum_eq] at hdot
  have herr := fejer80_sum_error (g := fun j t => tableComplexDensity a j t * complexKernelMom ell m t)
    (M := (10 : ℝ) ^ 30) (by positivity)
    (fun j => ⟨fun t ht => ((tableComplexDensity_diff a j.val).differentiableAt.differentiableWithinAt.mul
        ((complexKernelMom_diffContOnCl j.isLt ell m).differentiableOn t ht)),
      ((tableComplexDensity_diff a j.val).continuous.continuousOn.mul
        (complexKernelMom_diffContOnCl j.isLt ell m).continuousOn)⟩)
    (fun j t ht => tableIntegrand_disk_bound a j.isLt hm hell (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le))
  have hint : ((dotRe curZ tvec).widen (3 * 10 ^ 8)).Contains
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        tableComplexDensity a j.val t * complexKernelMom ell m t).re := by
    apply RBall.contains_widen hdot
    have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
          tableComplexDensity a j.val t * complexKernelMom ell m t).re -
        (∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
          (tableComplexDensity a j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val))).re| ≤
        (10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42) := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer80_factor_lt.le (by positivity)))
    calc (scale : ℝ) * _ ≤ (scale : ℝ) * ((10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42)) :=
          mul_le_mul_of_nonneg_left habs scale_pos.le
      _ ≤ ((3 * 10 ^ 8 : ℕ) : ℝ) := by norm_num [scale]
  have hat := atomTrDot_contains hatom a m ell hell hac haCur
  have hadd := RBall.contains_add hint hat
  have hint_eq : (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
      tableComplexDensity a j.val t * complexKernelMom ell m t) =
      ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
        density (tableData a) j t * kernelMoment ell m t := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; rw [tableComplexDensity_real, complexKernelMom_real]
  have hKeq : (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
      tableComplexDensity a j.val t * complexKernelMom ell m t).re +
      (((tableData a).C : ℂ) * (Pcoeff 0 * kernelMoment ell m 0 +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * kernelMoment ell m ((j : ℝ) / 6))).re =
      K (tableData a) ell m := by
    unfold K; rw [Complex.add_re, add_comm, hint_eq]
  rwa [hKeq] at hadd


lemma resCoordErr_bound (hq : qOk = true) {a : Bool} {m : Node} {k0 k1 : RBall}
    (hk0 : k0.Contains (K (tableData (!a)) 0 m.val))
    (hk1 : k1.Contains (K (tableData (!a)) 1 m.val)) :
    (scale : ℝ) * (|tableResidual a (m, false)| + |tableResidual a (m, true)|) ≤
      (resCoordErr a m.val k0 k1 : ℝ) := by
  have hm0 : m.val ≠ 0 := m.prop.1.ne'
  have hc_eq : (tableC a m.val : ℝ) = (tableCInt a m.val : ℝ) / ((10 ^ 10 : ℕ) : ℝ) := by
    cases a <;> simp [tableC, tableCInt, hm0]
  have hd_eq : (tableD a m.val : ℝ) = (tableDInt a m.val : ℝ) / ((10 ^ 10 : ℕ) : ℝ) := by
    cases a <;> simp [tableD, tableDInt, hm0]
  have hQinv := invQBall_contains hq m.prop.2
  have hD := DBall_contains m.prop.2
  have hr0 : ((RBall.rat (tableCInt a m.val) (10 ^ 10)).add (k0.mul (invQBall m.val))).Contains
      (tableResidual a (m, false)) := by
    have hsub : tableResidual a (m, false) =
        (tableCInt a m.val : ℝ) / ((10 ^ 10 : ℕ) : ℝ) + K (tableData (!a)) 0 m.val * (Q m.val)⁻¹ := by
      rw [tableResidual_apply]
      simp only [transformedJets, Bool.false_eq_true, ite_false, and_false, add_zero, hc_eq]
      ring
    rw [hsub]
    exact RBall.contains_add (RBall.contains_rat (tableCInt a m.val) (by positivity : 0 < 10 ^ 10)) (RBall.contains_mul hk0 hQinv)
  have hc1 : (if !a && m.val == 1 then (RBall.rat (tableDInt a m.val) (10 ^ 10)).add RBall.one
      else RBall.rat (tableDInt a m.val) (10 ^ 10)).Contains
      ((tableD a m.val : ℝ) + (if a = false ∧ m.val = 1 then 1 else 0)) := by
    rw [hd_eq]
    have hdb := RBall.contains_rat (tableDInt a m.val) (by positivity : 0 < 10 ^ 10)
    by_cases h1 : a = false ∧ m.val = 1
    · rcases h1 with ⟨rfl, hm1⟩
      simp only [hm1, Bool.not_false, beq_self_eq_true, Bool.and_self, ite_true, and_self]
      exact RBall.contains_add (by rwa [hm1] at hdb) RBall.contains_one
    · have hb : (!a && (m.val == 1)) = false := by
        cases a <;> simp_all
      simp only [hb, Bool.false_eq_true, ite_false, h1, add_zero]; exact hdb
  have hr1 : ((if !a && m.val == 1 then (RBall.rat (tableDInt a m.val) (10 ^ 10)).add RBall.one
      else RBall.rat (tableDInt a m.val) (10 ^ 10)).add ((k1.sub ((DBall m.val).mul k0)).mul (invQBall m.val))).Contains
      (tableResidual a (m, true)) := by
    rw [tableResidual_apply]
    simp only [transformedJets, ite_true, and_true]
    have hm1 := RBall.contains_add hc1 (RBall.contains_mul (RBall.contains_sub hk1 (RBall.contains_mul hD hk0)) hQinv)
    convert hm1 using 1; field_simp [(Q_pos m.val).ne']; ring
  have b0 := rball_abs_bound hr0
  have b1 := rball_abs_bound hr1
  unfold resCoordErr; simp only [Nat.cast_add] at b0 b1 ⊢; linarith

lemma checkResGo_sound (hq : qOk = true) (hatom : atomOk = true)
    {ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT : List CBall}
    (hez_len : ez.length = 480) (hez2_len : ez2.length = 480) (hez3_len : ez3.length = 480)
    (haez_len : aez.length = 7) (haez2_len : aez2.length = 7) (haez3_len : aez3.length = 7)
    (htLF_len : tLamF.length = 480) (htLT_len : tLamT.length = 480)
    (htIF_len : tIzF.length = 480) (htIT_len : tIzT.length = 480)
    (hez : ∀ i (hi : i < 480), (ez[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))))
    (hez2 : ∀ i (hi : i < 480), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 2))
    (hez3 : ∀ i (hi : i < 480), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 3))
    (haez : ∀ j (hj : j < 7), (aez[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6))))
    (haez2 : ∀ j (hj : j < 7), (aez2[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 2))
    (haez3 : ∀ j (hj : j < 7), (aez3[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 3))
    (htLF : ∀ i (hi : i < 480), (tLamF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))))
    (htLT : ∀ i (hi : i < 480), (tLamT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))))
    (htIF : ∀ i (hi : i < 480), (tIzF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))))
    (htIT : ∀ i (hi : i < 480), (tIzT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))))) :
    ∀ (ms : List ℕ) (prevM : ℕ) (curZ aCurZ : List CBall) (sumF sumT : ℕ) (accF accT : ℝ),
      List.Pairwise (· ≤ ·) (prevM :: ms) →
      (hms : ∀ m ∈ ms, 0 < m ∧ m % 12 ∈ residues ∧ m ≤ 100) →
      (hcurZ_len : curZ.length = 480) → (haCurZ_len : aCurZ.length = 7) →
      (∀ i (hi : i < 480), (curZ[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ prevM)) →
      (∀ j (hj : j < 7), (aCurZ[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ prevM)) →
      (scale : ℝ) * accF ≤ (sumF : ℝ) → (scale : ℝ) * accT ≤ (sumT : ℝ) →
      checkResGo invQ6List D6List atomTrBase0 atomTrBase1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms prevM curZ aCurZ sumF sumT = true →
      (accF + (ms.attach.map fun x => let nd : Node := ⟨x.val, (hms x.val x.prop).1, (hms x.val x.prop).2.1⟩; |tableResidual false (nd, false)| + |tableResidual false (nd, true)|).sum) < (11 : ℝ) / 10 ^ 8 ∧
      (accT + (ms.attach.map fun x => let nd : Node := ⟨x.val, (hms x.val x.prop).1, (hms x.val x.prop).2.1⟩; |tableResidual true (nd, false)| + |tableResidual true (nd, true)|).sum) < (11 : ℝ) / 10 ^ 8 := by
  intro ms
  induction ms with
  | nil =>
    intro prevM curZ aCurZ sumF sumT accF accT _ _ _ _ _ _ hF hT hchk
    simp only [checkResGo, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [List.attach_nil, List.map_nil, List.sum_nil, add_zero]
    have hsc := scale_pos
    have h1 : (sumF : ℝ) * (10 : ℝ) ^ 8 < 11 * (scale : ℝ) := by exact_mod_cast hchk.1
    have h2 : (sumT : ℝ) * (10 : ℝ) ^ 8 < 11 * (scale : ℝ) := by exact_mod_cast hchk.2
    refine ⟨?_, ?_⟩ <;> (rw [lt_div_iff₀ (by positivity)]; nlinarith)
  | cons m ms ih =>
    intro prevM curZ aCurZ sumF sumT accF accT hord hms hcur_len ha_len hcur haCur hF hT hchk
    simp only [checkResGo, forceCBallList_eq, forceRBall_eq, forceNat_eq] at hchk
    have hle : prevM ≤ m := (List.pairwise_cons.mp hord).1 m (List.mem_cons_self ..)
    have hord' : List.Pairwise (· ≤ ·) (m :: ms) := (List.pairwise_cons.mp hord).2
    have hm_prop := hms m (List.mem_cons_self ..)
    have hstep := stepPowList_contains (en := ez) (en2 := ez2) (en3 := ez3) (cur := curZ)
      (vals := flatMap6x80 fun j v => Complex.exp (Complex.I * Real.pi * z (gridT j v)))
      hle (by rw [hez_len, flatMap6x80_length]) (by rw [hez2_len, flatMap6x80_length])
      (by rw [hez3_len, flatMap6x80_length]) (by rw [hcur_len, flatMap6x80_length])
      (fun i hi => by have hi480 : i < 480 := (by simpa [flatMap6x80_length] using hi); simpa only [flatMap6x80_getElem _ i hi480] using hez i hi480)
      (fun i hi => by have hi480 : i < 480 := (by simpa [flatMap6x80_length] using hi); simpa only [flatMap6x80_getElem _ i hi480] using hez2 i hi480)
      (fun i hi => by have hi480 : i < 480 := (by simpa [flatMap6x80_length] using hi); simpa only [flatMap6x80_getElem _ i hi480] using hez3 i hi480)
      (fun i hi => by have hi480 : i < 480 := (by simpa [flatMap6x80_length] using hi); simpa only [flatMap6x80_getElem _ i hi480] using hcur i hi480)
    have hastep := stepPowList_contains (en := aez) (en2 := aez2) (en3 := aez3) (cur := aCurZ)
      (vals := (List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)))
      hle (by simp [haez_len]) (by simp [haez2_len]) (by simp [haez3_len]) (by simp [ha_len])
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez2 j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez3 j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haCur j hj7)
    have hcur1_len : (stepPowList ez ez2 ez3 prevM m curZ).length = 480 := by simpa [flatMap6x80_length] using hstep.1
    have hacur1_len : (stepPowList aez aez2 aez3 prevM m aCurZ).length = 7 := by simpa using hastep.1
    have hcur1 : ∀ i (hi : i < 480), ((stepPowList ez ez2 ez3 prevM m curZ)[i]'(by omega)).Contains
        (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ m) := by
      intro i hi; simpa only [flatMap6x80_getElem _ i hi] using hstep.2 i (by rw [flatMap6x80_length]; exact hi) (by rw [hcur1_len]; exact hi)
    have haCur1 : ∀ j (hj : j < 7), ((stepPowList aez aez2 aez3 prevM m aCurZ)[j]'(by omega)).Contains
        (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ m) := by
      intro j hj
      have h := hastep.2 j (by simp [hj]) (by rw [hacur1_len]; exact hj)
      simp only [List.getElem_map, List.getElem_range] at h
      exact h
    have hcur1' : ∀ i (hi : i < 480), ((stepPowList ez ez2 ez3 prevM m curZ)[i]'(by omega)).Contains
        (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)) * m)) := by
      intro i hi; convert hcur1 i hi using 1; rw [← Complex.exp_nat_mul]; congr 1; ring
    have haCur1' : ∀ j (hj : j < 7), ((stepPowList aez aez2 aez3 prevM m aCurZ)[j]'(by omega)).Contains
        (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * m)) := by
      intro j hj; convert haCur1 j hj using 1; rw [← Complex.exp_nat_mul]; congr 1; ring
    let nd : Node := ⟨m, hm_prop.1, hm_prop.2.1⟩
    set curZ1 := stepPowList ez ez2 ez3 prevM m curZ
    set aCurZ1 := stepPowList aez aez2 aez3 prevM m aCurZ
    set kF0 := ((dotRe curZ1 tLamT).widen (3 * 10 ^ 8)).add ((dotRe atomTrBase0 aCurZ1).scaleRat 17 1000)
    set kF1 := ((dotRe curZ1 tIzT).widen (3 * 10 ^ 8)).add ((dotRe atomTrBase1 aCurZ1).scaleRat 17 1000)
    set kT0 := ((dotRe curZ1 tLamF).widen (3 * 10 ^ 8)).add ((dotRe atomTrBase0 aCurZ1).scaleRat (-13) 1000)
    set kT1 := ((dotRe curZ1 tIzF).widen (3 * 10 ^ 8)).add ((dotRe atomTrBase1 aCurZ1).scaleRat (-13) 1000)
    set eF := resCoordErrWith invQ6List D6List false m kF0 kF1
    set eT := resCoordErrWith invQ6List D6List true m kT0 kT1
    have hkF0 : kF0.Contains (K (tableData true) 0 m) :=
      K_table_dotRe_contains hatom (a := true) hm_prop.2.2 (by omega : 0 ≤ 1) hcur1_len htLT_len hacur1_len hcur1' (fun i hi => by simpa using htLT i hi) haCur1'
    have hkF1 : kF1.Contains (K (tableData true) 1 m) :=
      K_table_dotRe_contains hatom (a := true) hm_prop.2.2 (by omega : 1 ≤ 1) hcur1_len htIT_len hacur1_len hcur1' (fun i hi => by simpa using htIT i hi) haCur1'
    have hkT0 : kT0.Contains (K (tableData false) 0 m) :=
      K_table_dotRe_contains hatom (a := false) hm_prop.2.2 (by omega : 0 ≤ 1) hcur1_len htLF_len hacur1_len hcur1' (fun i hi => by simpa using htLF i hi) haCur1'
    have hkT1 : kT1.Contains (K (tableData false) 1 m) :=
      K_table_dotRe_contains hatom (a := false) hm_prop.2.2 (by omega : 1 ≤ 1) hcur1_len htIF_len hacur1_len hcur1' (fun i hi => by simpa using htIF i hi) haCur1'
    have heF : (scale : ℝ) * (|tableResidual false (nd, false)| + |tableResidual false (nd, true)|) ≤ (eF : ℝ) := by
      have h := resCoordErr_bound hq (a := false) (m := nd) hkF0 hkF1
      rwa [← resCoordErrWith_eq hm_prop.2.1] at h
    have heT : (scale : ℝ) * (|tableResidual true (nd, false)| + |tableResidual true (nd, true)|) ≤ (eT : ℝ) := by
      have h := resCoordErr_bound hq (a := true) (m := nd) hkT0 hkT1
      rwa [← resCoordErrWith_eq hm_prop.2.1] at h
    have hsumF_le : (scale : ℝ) * (accF + (|tableResidual false (nd, false)| + |tableResidual false (nd, true)|)) ≤ ((sumF + eF : ℕ) : ℝ) := by
      rw [Nat.cast_add]; linarith
    have hsumT_le : (scale : ℝ) * (accT + (|tableResidual true (nd, false)| + |tableResidual true (nd, true)|)) ≤ ((sumT + eT : ℕ) : ℝ) := by
      rw [Nat.cast_add]; linarith
    have hih := ih m curZ1 aCurZ1 (sumF + eF) (sumT + eT)
      (accF + (|tableResidual false (nd, false)| + |tableResidual false (nd, true)|))
      (accT + (|tableResidual true (nd, false)| + |tableResidual true (nd, true)|))
      hord' (fun k hk => hms k (List.mem_cons_of_mem _ hk)) hcur1_len hacur1_len hcur1 haCur1
      hsumF_le hsumT_le hchk
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    dsimp only [nd] at hih
    refine ⟨?_, ?_⟩ <;> linarith

-- =========================================================================

-- 1. O(1) non-CPS strict forcing helpers
-- =========================================================================

def strictRBall (a : RBall) : RBall :=
  match a with | ⟨m, r⟩ => forceInt m fun m' => forceNat r fun r' => ⟨m', r'⟩

def strictCBall (a : CBall) : CBall :=
  match a with | ⟨re, im, rad⟩ => forceInt re fun r => forceInt im fun i => forceNat rad fun d => ⟨r, i, d⟩

def strictRBallList : List RBall → Option (List RBall)
  | [] => some []
  | a :: as => match strictRBall a with | ⟨m, r⟩ => match strictRBallList as with | some as' => some (⟨m, r⟩ :: as') | none => none

def strictCBallList : List CBall → Option (List CBall)
  | [] => some []
  | a :: as => match strictCBall a with | ⟨r, i, d⟩ => match strictCBallList as with | some as' => some (⟨r, i, d⟩ :: as') | none => none

def strictCBallPairList : List (CBall × CBall) → Option (List (CBall × CBall))
  | [] => some []
  | (a, b) :: ps =>
    match strictCBall a, strictCBall b with
    | ⟨r1, i1, d1⟩, ⟨r2, i2, d2⟩ =>
      match strictCBallPairList ps with
      | some ps' => some ((⟨r1, i1, d1⟩, ⟨r2, i2, d2⟩) :: ps')
      | none => none

def strictCBallListList : List (List CBall) → Option (List (List CBall))
  | [] => some []
  | xs :: xss =>
    match strictCBallList xs with
    | none => none
    | some xs' => match strictCBallListList xss with
      | none => none
      | some xss' => some (xs' :: xss')

def strict4CL : List (List CBall × List CBall × List CBall × List CBall) →
    Option (List (List CBall × List CBall × List CBall × List CBall))
  | [] => some []
  | (a, b, c, d) :: ps =>
    match strictCBallList a with
    | none => none
    | some a' => match strictCBallList b with
      | none => none
      | some b' => match strictCBallList c with
        | none => none
        | some c' => match strictCBallList d with
          | none => none
          | some d' => match strict4CL ps with
            | none => none
            | some ps' => some ((a', b', c', d') :: ps')

def strictCLL3 : List (List (List CBall)) → Option (List (List (List CBall)))
  | [] => some []
  | xs :: xss =>
    match strictCBallListList xs with
    | none => none
    | some xs' => match strictCLL3 xss with
      | none => none
      | some xss' => some (xs' :: xss')

def strictRLL : List (List RBall) → Option (List (List RBall))
  | [] => some []
  | xs :: xss =>
    match strictRBallList xs with
    | none => none
    | some xs' => match strictRLL xss with
      | none => none
      | some xss' => some (xs' :: xss')

def fRL (xs : List RBall) (k : List RBall → α) : α :=
  match strictRBallList xs with | some xs' => k xs' | none => k xs

def fCL (xs : List CBall) (k : List CBall → α) : α :=
  match strictCBallList xs with | some xs' => k xs' | none => k xs

def fCPL (xs : List (CBall × CBall)) (k : List (CBall × CBall) → α) : α :=
  match strictCBallPairList xs with | some xs' => k xs' | none => k xs

def fCLL (xs : List (List CBall)) (k : List (List CBall) → α) : α :=
  match strictCBallListList xs with | some xs' => k xs' | none => k xs

def f4CL (xs : List (List CBall × List CBall × List CBall × List CBall))
    (k : List (List CBall × List CBall × List CBall × List CBall) → α) : α :=
  match strict4CL xs with | some xs' => k xs' | none => k xs

def fCL3 (xs : List (List (List CBall))) (k : List (List (List CBall)) → α) : α :=
  match strictCLL3 xs with | some xs' => k xs' | none => k xs

def fRLL (xs : List (List RBall)) (k : List (List RBall) → α) : α :=
  match strictRLL xs with | some xs' => k xs' | none => k xs

private lemma strictRBall_eq (a : RBall) : strictRBall a = a := by
  cases a; simp only [strictRBall, forceInt_eq, forceNat_eq]

private lemma strictCBall_eq (a : CBall) : strictCBall a = a := by
  cases a; simp only [strictCBall, forceInt_eq, forceNat_eq]

private lemma strictRBallList_eq : ∀ xs : List RBall, strictRBallList xs = some xs
  | [] => rfl
  | a :: as => by simp only [strictRBallList, strictRBall_eq, strictRBallList_eq as]

private lemma strictCBallList_eq : ∀ xs : List CBall, strictCBallList xs = some xs
  | [] => rfl
  | a :: as => by simp only [strictCBallList, strictCBall_eq, strictCBallList_eq as]

private lemma strictCBallPairList_eq : ∀ xs : List (CBall × CBall), strictCBallPairList xs = some xs
  | [] => rfl
  | (a, b) :: ps => by simp only [strictCBallPairList, strictCBall_eq, strictCBallPairList_eq ps]

private lemma strictCBallListList_eq : ∀ xs : List (List CBall), strictCBallListList xs = some xs
  | [] => rfl
  | x :: xs => by simp only [strictCBallListList, strictCBallList_eq, strictCBallListList_eq xs]

private lemma strict4CL_eq : ∀ xs : List (List CBall × List CBall × List CBall × List CBall), strict4CL xs = some xs
  | [] => rfl
  | (a, b, c, d) :: ps => by simp only [strict4CL, strictCBallList_eq, strict4CL_eq ps]

private lemma strictCLL3_eq : ∀ xs : List (List (List CBall)), strictCLL3 xs = some xs
  | [] => rfl
  | x :: xs => by simp only [strictCLL3, strictCBallListList_eq, strictCLL3_eq xs]

private lemma strictRLL_eq : ∀ xs : List (List RBall), strictRLL xs = some xs
  | [] => rfl
  | x :: xs => by simp only [strictRLL, strictRBallList_eq, strictRLL_eq xs]

lemma fRL_eq (xs : List RBall) (k : List RBall → α) : fRL xs k = k xs := by simp only [fRL, strictRBallList_eq]
lemma fCL_eq (xs : List CBall) (k : List CBall → α) : fCL xs k = k xs := by simp only [fCL, strictCBallList_eq]
lemma fCPL_eq (xs : List (CBall × CBall)) (k : List (CBall × CBall) → α) : fCPL xs k = k xs := by simp only [fCPL, strictCBallPairList_eq]
lemma fCLL_eq (xs : List (List CBall)) (k : List (List CBall) → α) : fCLL xs k = k xs := by simp only [fCLL, strictCBallListList_eq]
lemma f4CL_eq (xs : List (List CBall × List CBall × List CBall × List CBall))
    (k : List (List CBall × List CBall × List CBall × List CBall) → α) : f4CL xs k = k xs := by
  simp only [f4CL, strict4CL_eq]
lemma fCL3_eq (xs : List (List (List CBall))) (k : List (List (List CBall)) → α) : fCL3 xs k = k xs := by
  simp only [fCL3, strictCLL3_eq]
lemma fRLL_eq (xs : List (List RBall)) (k : List (List RBall) → α) : fRLL xs k = k xs := by
  simp only [fRLL, strictRLL_eq]

private lemma of_force_ex {α : Type*} {f : α → (α → Bool) → Bool}
    (heq : ∀ x k, f x k = k x) {x : α} {k : α → Bool} (h : f x k = true) :
    ∃ v, v = x ∧ k v = true :=
  ⟨x, rfl, by rwa [heq] at h⟩

-- =========================================================================
-- 2. Fused 12-term expFast6Opt (using CBall.mulDivScaled, tailRad = 1000)
-- =========================================================================

def taylorExpFast11 (u : CBall) : Nat → Nat → CBall → CBall → CBall
  | 0, _, acc, _ => acc
  | rem + 1, step, acc, term =>
    forceCBall (CBall.mulDivScaled term u (scale * step) ((scale * step : ℕ) : ℤ)) fun term1 =>
    forceCBall (acc.add term1) fun acc1 =>
      taylorExpFast11 u rem (step + 1) acc1 term1

lemma taylorExpFast11_contains {u : CBall} {w : ℂ} (hu : u.Contains w) :
    ∀ (rem step : ℕ) (acc term : CBall),
      acc.Contains (∑ k ∈ Finset.range step, w ^ k / (k.factorial : ℂ)) →
      term.Contains (w ^ (step - 1) / ((step - 1).factorial : ℂ)) →
      1 ≤ step →
      (taylorExpFast11 u rem step acc term).Contains
        (∑ k ∈ Finset.range (step + rem), w ^ k / (k.factorial : ℂ))
  | 0, step, acc, _, hacc, _, _ => by simpa [taylorExpFast11] using hacc
  | rem + 1, step, acc, term, hacc, hterm, hstep => by
    unfold taylorExpFast11
    simp only [forceCBall_eq]
    have hterm1 : (CBall.mulDivScaled term u (scale * step) ((scale * step : ℕ) : ℤ)).Contains
        (w ^ step / (step.factorial : ℂ)) := by
      have hm := CBall.contains_mulDivScaled hterm hu (by omega : 0 < step)
      convert hm using 1
      cases step with
      | zero => omega
      | succ s =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul]
        ring
    have hacc1 : (acc.add (CBall.mulDivScaled term u (scale * step) ((scale * step : ℕ) : ℤ))).Contains
        (∑ k ∈ Finset.range (step + 1), w ^ k / (k.factorial : ℂ)) := by
      rw [Finset.sum_range_succ]
      exact CBall.contains_add hacc hterm1
    have ih := taylorExpFast11_contains hu rem (step + 1) _ _ hacc1
      (by simpa only [Nat.add_sub_cancel] using hterm1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

def expFast6Opt (w : CBall) : CBall :=
  forceCBall (w.scaleRat 1 64) fun u =>
  forceCBall (taylorExpFast11 u 11 1 CBall.one CBall.one) fun taylor =>
    CBall.sqIter 6 ⟨taylor.re, taylor.im, taylor.rad + 1000⟩

lemma expFast6Opt_contains {w : CBall} {z : ℂ} (hw : w.Contains z)
    (hsmall : 5 * (w.scaleRat 1 (2 ^ 6)).normBound ≤ scale) :
    (expFast6Opt w).Contains (Complex.exp z) := by
  unfold expFast6Opt
  simp only [forceCBall_eq]
  set u := w.scaleRat 1 64
  set ζ : ℂ := (((1 : ℝ) / ((64 : ℕ) : ℝ) : ℝ) : ℂ) * z
  have hu : u.Contains ζ := by
    simpa [u, ζ] using CBall.contains_scaleRat hw 1 (by norm_num : (0 : ℕ) < 64)
  have ht0 : CBall.one.Contains (∑ k ∈ Finset.range 1, ζ ^ k / (k.factorial : ℂ)) := by
    simpa using CBall.contains_one
  have ht1 : CBall.one.Contains (ζ ^ (1 - 1) / ((1 - 1).factorial : ℂ)) := by
    simpa using CBall.contains_one
  have htay := taylorExpFast11_contains hu 11 1 CBall.one CBall.one ht0 ht1 le_rfl
  have hnorm : ‖ζ‖ ≤ (u.normBound : ℝ) / (scale : ℝ) := CBall.norm_le_normBound hu
  have h5 : ‖ζ‖ ≤ 1 / 5 := by
    have hsmR : 5 * (u.normBound : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hsmall
    have hs := scale_pos
    exact hnorm.trans ((div_le_iff₀ hs).mpr (by linarith))
  have hexp_err := Complex.exp_bound (x := ζ) (n := 12) (by linarith : ‖ζ‖ ≤ 1) (by norm_num)
  have hsc_err : (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)‖ ≤ 1000 := by
    have hs := scale_pos
    have h1 : ‖Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)‖ ≤
        (1 / 5 : ℝ) ^ 12 * ((12 + 1 : ℕ) / ((12 : ℕ).factorial * (12 : ℕ))) :=
      hexp_err.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h5 12) (by positivity))
    calc (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)‖
        ≤ (scale : ℝ) * ((1 / 5 : ℝ) ^ 12 * ((12 + 1 : ℕ) / ((12 : ℕ).factorial * (12 : ℕ)))) :=
          mul_le_mul_of_nonneg_left h1 hs.le
      _ ≤ 1000 := by norm_num [scale, Nat.factorial]
  have hbase : (⟨(taylorExpFast11 u 11 1 CBall.one CBall.one).re,
      (taylorExpFast11 u 11 1 CBall.one CBall.one).im,
      (taylorExpFast11 u 11 1 CBall.one CBall.one).rad + 1000⟩ : CBall).Contains (Complex.exp ζ) := by
    have hs := scale_pos
    constructor
    · unfold CBall.reBall RBall.Contains; dsimp only
      have hre := Complex.abs_re_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ))
      rw [Complex.sub_re] at hre
      have heq : (scale : ℝ) * (Complex.exp ζ).re - (taylorExpFast11 u 11 1 CBall.one CBall.one).re =
          (scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re) +
          ((scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re -
            (taylorExpFast11 u 11 1 CBall.one CBall.one).re) := by ring
      rw [heq]; push_cast
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re))
        ((scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re -
          (taylorExpFast11 u 11 1 CBall.one CBall.one).re)
      have hre' : |(scale : ℝ) * ((Complex.exp ζ).re - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hre hs.le
      have ht1' : |(scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).re -
          (taylorExpFast11 u 11 1 CBall.one CBall.one).re| ≤
          ((taylorExpFast11 u 11 1 CBall.one CBall.one).rad : ℝ) := htay.1
      linarith
    · unfold CBall.imBall RBall.Contains; dsimp only
      have him := Complex.abs_im_le_norm (Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ))
      rw [Complex.sub_im] at him
      have heq : (scale : ℝ) * (Complex.exp ζ).im - (taylorExpFast11 u 11 1 CBall.one CBall.one).im =
          (scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im) +
          ((scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im -
            (taylorExpFast11 u 11 1 CBall.one CBall.one).im) := by ring
      rw [heq]; push_cast
      have htri := abs_add_le ((scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im))
        ((scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im -
          (taylorExpFast11 u 11 1 CBall.one CBall.one).im)
      have him' : |(scale : ℝ) * ((Complex.exp ζ).im - (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im)| ≤
          (scale : ℝ) * ‖Complex.exp ζ - ∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)‖ := by
        rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left him hs.le
      have ht2' : |(scale : ℝ) * (∑ k ∈ Finset.range 12, ζ ^ k / (k.factorial : ℂ)).im -
          (taylorExpFast11 u 11 1 CBall.one CBall.one).im| ≤
          ((taylorExpFast11 u 11 1 CBall.one CBall.one).rad : ℝ) := htay.2
      linarith
  have hpow := CBall.contains_sqIter 6 hbase
  rw [← Complex.exp_nat_mul] at hpow
  convert hpow using 2
  dsimp [ζ]; push_cast; ring

-- =========================================================================
-- 3. Fused complex dot product (dotC) and difference (dotCSub)
-- =========================================================================

def dotCAccAux : List CBall → List CBall → Int → Int → Nat → (Int × Int × Nat)
  | ⟨ar, ai, ad⟩ :: as, ⟨br, bi, bd⟩ :: bs, accR, accI, err =>
    dotCAccAux as bs (accR + (ar * br - ai * bi)) (accI + (ar * bi + ai * br))
      (err + ((ar.natAbs + ai.natAbs) * bd + (br.natAbs + bi.natAbs) * ad + 2 * (ad * bd)))
  | _, _, accR, accI, err => (accR, accI, err)

def dotCSubAux : List CBall → List CBall → Int → Int → Nat → CBall
  | ⟨ar, ai, ad⟩ :: as, ⟨br, bi, bd⟩ :: bs, accR, accI, err =>
    dotCSubAux as bs (accR - (ar * br - ai * bi)) (accI - (ar * bi + ai * br))
      (err + ((ar.natAbs + ai.natAbs) * bd + (br.natAbs + bi.natAbs) * ad + 2 * (ad * bd)))
  | _, _, accR, accI, err =>
    ⟨Int.ediv accR scaleInt, Int.ediv accI scaleInt, (err + scale - 1) / scale + 2⟩

def dotC (xs ys : List CBall) : CBall :=
  match dotCAccAux xs ys 0 0 0 with
  | (r, i, e) => ⟨Int.ediv r scaleInt, Int.ediv i scaleInt, (e + scale - 1) / scale + 2⟩

def dotCSub (u1 v1 u2 v2 : List CBall) : CBall :=
  match dotCAccAux u1 v1 0 0 0 with
  | (r, i, e) => dotCSubAux u2 v2 r i e

private lemma cball_mul_acc_bound {a b : CBall} {z w : ℂ} (ha : a.Contains z) (hb : b.Contains w) :
    |(scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ)| ≤
      (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) ∧
    |(scale : ℝ) ^ 2 * (z * w).im - ((a.re * b.im + a.im * b.re : ℤ) : ℝ)| ≤
      (((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad) : ℕ) : ℝ) := by
  set δxr := (scale : ℝ) * z.re - a.re; set δxi := (scale : ℝ) * z.im - a.im
  set δyr := (scale : ℝ) * w.re - b.re; set δyi := (scale : ℝ) * w.im - b.im
  have har := abs_int_cast_natAbs a.re; have hai := abs_int_cast_natAbs a.im
  have hbr := abs_int_cast_natAbs b.re; have hbi := abs_int_cast_natAbs b.im
  constructor
  · have heq : (scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ) =
        (a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr - ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi) := by
      simp only [Complex.mul_re]; dsimp [δxr, δxi, δyr, δyi]; push_cast; ring
    rw [heq]
    have s1 : |(a.re : ℝ) * δyr| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _)
    have s2 : |(b.re : ℝ) * δxr| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _)
    have s3 : |δxr * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.1 hb.1 (abs_nonneg _) (Nat.cast_nonneg _)
    have s4 : |(a.im : ℝ) * δyi| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)
    have s5 : |(b.im : ℝ) * δxi| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)
    have s6 : |δxi * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (Nat.cast_nonneg _)
    have t := (abs_sub ((a.re : ℝ) * δyr + (b.re : ℝ) * δxr + δxr * δyr) ((a.im : ℝ) * δyi + (b.im : ℝ) * δxi + δxi * δyi)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    push_cast; linarith
  · have heq : (scale : ℝ) ^ 2 * (z * w).im - ((a.re * b.im + a.im * b.re : ℤ) : ℝ) =
        (a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi + ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr) := by
      simp only [Complex.mul_im]; dsimp [δxr, δxi, δyr, δyi]; push_cast; ring
    rw [heq]
    have s1 : |(a.re : ℝ) * δyi| ≤ (a.re.natAbs : ℝ) * b.rad := by rw [abs_mul, har]; exact mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)
    have s2 : |(b.im : ℝ) * δxr| ≤ (b.im.natAbs : ℝ) * a.rad := by rw [abs_mul, hbi]; exact mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _)
    have s3 : |δxr * δyi| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.1 hb.2 (abs_nonneg _) (Nat.cast_nonneg _)
    have s4 : |(a.im : ℝ) * δyr| ≤ (a.im.natAbs : ℝ) * b.rad := by rw [abs_mul, hai]; exact mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _)
    have s5 : |(b.re : ℝ) * δxi| ≤ (b.re.natAbs : ℝ) * a.rad := by rw [abs_mul, hbr]; exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)
    have s6 : |δxi * δyr| ≤ (a.rad : ℝ) * b.rad := by rw [abs_mul]; exact mul_le_mul ha.2 hb.1 (abs_nonneg _) (Nat.cast_nonneg _)
    have t := (abs_add_le ((a.re : ℝ) * δyi + (b.im : ℝ) * δxr + δxr * δyi) ((a.im : ℝ) * δyr + (b.re : ℝ) * δxi + δxi * δyr)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    push_cast; linarith

private lemma cball_of_scaled2_acc {r i : Int} {e : Nat} {val : ℂ}
    (hr : |(scale : ℝ) ^ 2 * val.re - (r : ℝ)| ≤ (e : ℝ))
    (hi : |(scale : ℝ) ^ 2 * val.im - (i : ℝ)| ≤ (e : ℝ)) :
    (⟨Int.ediv r scaleInt, Int.ediv i scaleInt, (e + scale - 1) / scale + 2⟩ : CBall).Contains val := by
  have hs := scale_pos
  have hceil := ceil_div_le e (by norm_num [scale] : (0 : ℕ) < scale)
  constructor
  · unfold CBall.reBall RBall.Contains; dsimp only
    have h1 := abs_ediv_sub_le_one r (d := scaleInt) scaleInt_pos.ne'
    have heq : (scale : ℝ) * val.re - ((Int.ediv r scaleInt : ℤ) : ℝ) =
        ((scale : ℝ) ^ 2 * val.re - (r : ℝ)) / (scale : ℝ) +
        ((r : ℝ) / (scaleInt : ℝ) - ((Int.ediv r scaleInt : ℤ) : ℝ)) := by
      rw [scaleInt_cast]; field_simp [hs.ne']; ring
    rw [heq]
    have h2 : |((scale : ℝ) ^ 2 * val.re - (r : ℝ)) / (scale : ℝ)| ≤ (e : ℝ) / (scale : ℝ) := by
      rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hr hs.le
    have htri := abs_add_le (((scale : ℝ) ^ 2 * val.re - (r : ℝ)) / (scale : ℝ))
      ((r : ℝ) / (scaleInt : ℝ) - ((Int.ediv r scaleInt : ℤ) : ℝ))
    push_cast at hceil ⊢; linarith
  · unfold CBall.imBall RBall.Contains; dsimp only
    have h1 := abs_ediv_sub_le_one i (d := scaleInt) scaleInt_pos.ne'
    have heq : (scale : ℝ) * val.im - ((Int.ediv i scaleInt : ℤ) : ℝ) =
        ((scale : ℝ) ^ 2 * val.im - (i : ℝ)) / (scale : ℝ) +
        ((i : ℝ) / (scaleInt : ℝ) - ((Int.ediv i scaleInt : ℤ) : ℝ)) := by
      rw [scaleInt_cast]; field_simp [hs.ne']; ring
    rw [heq]
    have h2 : |((scale : ℝ) ^ 2 * val.im - (i : ℝ)) / (scale : ℝ)| ≤ (e : ℝ) / (scale : ℝ) := by
      rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hi hs.le
    have htri := abs_add_le (((scale : ℝ) ^ 2 * val.im - (i : ℝ)) / (scale : ℝ))
      ((i : ℝ) / (scaleInt : ℝ) - ((Int.ediv i scaleInt : ℤ) : ℝ))
    push_cast at hceil ⊢; linarith

private lemma dotCAccAux_spec : ∀ (xs ys : List CBall) (zs ws : List ℂ) (accR accI : Int) (err : Nat)
    (hl1 : xs.length = zs.length) (hl2 : ys.length = ws.length) (hl3 : xs.length = ys.length),
    (∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega))) →
    (∀ i (h : i < ys.length), (ys[i]).Contains (ws[i]'(by omega))) →
    ∀ (prev : ℂ),
      |(scale : ℝ) ^ 2 * prev.re - (accR : ℝ)| ≤ (err : ℝ) →
      |(scale : ℝ) ^ 2 * prev.im - (accI : ℝ)| ≤ (err : ℝ) →
      let res := dotCAccAux xs ys accR accI err
      |(scale : ℝ) ^ 2 * (prev + (List.zipWith (· * ·) zs ws).sum).re - (res.1 : ℝ)| ≤ (res.2.2 : ℝ) ∧
      |(scale : ℝ) ^ 2 * (prev + (List.zipWith (· * ·) zs ws).sum).im - (res.2.1 : ℝ)| ≤ (res.2.2 : ℝ)
  | [], [], [], [], accR, accI, err, _, _, _, _, _, prev, hr, hi => by
    simpa [dotCAccAux] using ⟨hr, hi⟩
  | a :: as, b :: bs, z :: zs, w :: ws, accR, accI, err, hl1, hl2, hl3, hxs, hys, prev, hr, hi => by
    simp only [dotCAccAux, List.zipWith_cons_cons, List.sum_cons]
    have hm := cball_mul_acc_bound (hxs 0 (by simp)) (hys 0 (by simp))
    simp only [List.getElem_cons_zero] at hm
    have hr1 : |(scale : ℝ) ^ 2 * (prev + z * w).re - ((accR + (a.re * b.re - a.im * b.im) : ℤ) : ℝ)| ≤
        ((err + ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (prev + z * w).re - ((accR + (a.re * b.re - a.im * b.im) : ℤ) : ℝ) =
          ((scale : ℝ) ^ 2 * prev.re - (accR : ℝ)) + ((scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ)) := by
        simp only [Complex.add_re]; push_cast; ring
      rw [heq]; have ht := (abs_add_le _ _).trans (add_le_add hr hm.1); push_cast at ht ⊢; linarith
    have hi1 : |(scale : ℝ) ^ 2 * (prev + z * w).im - ((accI + (a.re * b.im + a.im * b.re) : ℤ) : ℝ)| ≤
        ((err + ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (prev + z * w).im - ((accI + (a.re * b.im + a.im * b.re) : ℤ) : ℝ) =
          ((scale : ℝ) ^ 2 * prev.im - (accI : ℝ)) + ((scale : ℝ) ^ 2 * (z * w).im - ((a.re * b.im + a.im * b.re : ℤ) : ℝ)) := by
        simp only [Complex.add_im]; push_cast; ring
      rw [heq]; have ht := (abs_add_le _ _).trans (add_le_add hi hm.2); push_cast at ht ⊢; linarith
    simp only [List.length_cons, Nat.succ_inj] at hl1 hl2 hl3
    have ih := dotCAccAux_spec as bs zs ws _ _ _ hl1 hl2 hl3
      (fun i hi => hxs (i + 1) (by simpa using hi))
      (fun i hi => hys (i + 1) (by simpa using hi))
      (prev + z * w) hr1 hi1
    simpa [add_assoc] using ih
  | [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => by simp at h

private lemma dotCSubAux_spec : ∀ (xs ys : List CBall) (zs ws : List ℂ) (accR accI : Int) (err : Nat)
    (hl1 : xs.length = zs.length) (hl2 : ys.length = ws.length) (hl3 : xs.length = ys.length),
    (∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega))) →
    (∀ i (h : i < ys.length), (ys[i]).Contains (ws[i]'(by omega))) →
    ∀ (prev : ℂ),
      |(scale : ℝ) ^ 2 * prev.re - (accR : ℝ)| ≤ (err : ℝ) →
      |(scale : ℝ) ^ 2 * prev.im - (accI : ℝ)| ≤ (err : ℝ) →
      (dotCSubAux xs ys accR accI err).Contains (prev - (List.zipWith (· * ·) zs ws).sum)
  | [], [], [], [], accR, accI, err, _, _, _, _, _, prev, hr, hi => by
    simpa [dotCSubAux] using cball_of_scaled2_acc hr hi
  | a :: as, b :: bs, z :: zs, w :: ws, accR, accI, err, hl1, hl2, hl3, hxs, hys, prev, hr, hi => by
    simp only [dotCSubAux, List.zipWith_cons_cons, List.sum_cons]
    have hm := cball_mul_acc_bound (hxs 0 (by simp)) (hys 0 (by simp))
    simp only [List.getElem_cons_zero] at hm
    have hr1 : |(scale : ℝ) ^ 2 * (prev - z * w).re - ((accR - (a.re * b.re - a.im * b.im) : ℤ) : ℝ)| ≤
        ((err + ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (prev - z * w).re - ((accR - (a.re * b.re - a.im * b.im) : ℤ) : ℝ) =
          ((scale : ℝ) ^ 2 * prev.re - (accR : ℝ)) - ((scale : ℝ) ^ 2 * (z * w).re - ((a.re * b.re - a.im * b.im : ℤ) : ℝ)) := by
        simp only [Complex.sub_re]; push_cast; ring
      rw [heq]; have ht := (abs_sub _ _).trans (add_le_add hr hm.1); push_cast at ht ⊢; linarith
    have hi1 : |(scale : ℝ) ^ 2 * (prev - z * w).im - ((accI - (a.re * b.im + a.im * b.re) : ℤ) : ℝ)| ≤
        ((err + ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + 2 * (a.rad * b.rad)) : ℕ) : ℝ) := by
      have heq : (scale : ℝ) ^ 2 * (prev - z * w).im - ((accI - (a.re * b.im + a.im * b.re) : ℤ) : ℝ) =
          ((scale : ℝ) ^ 2 * prev.im - (accI : ℝ)) - ((scale : ℝ) ^ 2 * (z * w).im - ((a.re * b.im + a.im * b.re : ℤ) : ℝ)) := by
        simp only [Complex.sub_im]; push_cast; ring
      rw [heq]; have ht := (abs_sub _ _).trans (add_le_add hi hm.2); push_cast at ht ⊢; linarith
    simp only [List.length_cons, Nat.succ_inj] at hl1 hl2 hl3
    have ih := dotCSubAux_spec as bs zs ws _ _ _ hl1 hl2 hl3
      (fun i hi => hxs (i + 1) (by simpa using hi))
      (fun i hi => hys (i + 1) (by simpa using hi))
      (prev - z * w) hr1 hi1
    convert ih using 1; ring
  | [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => by simp at h

lemma dotC_contains {xs ys : List CBall} {zs ws : List ℂ}
    (hl1 : xs.length = zs.length) (hl2 : ys.length = ws.length) (hl3 : xs.length = ys.length)
    (hxs : ∀ i (h : i < xs.length), (xs[i]).Contains (zs[i]'(by omega)))
    (hys : ∀ i (h : i < ys.length), (ys[i]).Contains (ws[i]'(by omega))) :
    (dotC xs ys).Contains ((List.zipWith (· * ·) zs ws).sum) := by
  have h := dotCAccAux_spec xs ys zs ws 0 0 0 hl1 hl2 hl3 hxs hys 0 (by simp) (by simp)
  rw [zero_add] at h
  unfold dotC
  exact cball_of_scaled2_acc h.1 h.2

lemma dotCSub_contains {u1 v1 u2 v2 : List CBall} {z1 w1 z2 w2 : List ℂ}
    (h1 : u1.length = z1.length) (h2 : v1.length = w1.length) (h3 : u1.length = v1.length)
    (h4 : u2.length = z2.length) (h5 : v2.length = w2.length) (h6 : u2.length = v2.length)
    (hu1 : ∀ i (h : i < u1.length), (u1[i]).Contains (z1[i]'(by omega)))
    (hv1 : ∀ i (h : i < v1.length), (v1[i]).Contains (w1[i]'(by omega)))
    (hu2 : ∀ i (h : i < u2.length), (u2[i]).Contains (z2[i]'(by omega)))
    (hv2 : ∀ i (h : i < v2.length), (v2[i]).Contains (w2[i]'(by omega))) :
    (dotCSub u1 v1 u2 v2).Contains ((List.zipWith (· * ·) z1 w1).sum - (List.zipWith (· * ·) z2 w2).sum) := by
  have ha := dotCAccAux_spec u1 v1 z1 w1 0 0 0 h1 h2 h3 hu1 hv1 0 (by simp) (by simp)
  rw [zero_add] at ha
  unfold dotCSub
  exact dotCSubAux_spec u2 v2 z2 w2 _ _ _ h4 h5 h6 hu2 hv2 _ ha.1 ha.2

-- =========================================================================
-- 4. uConstBall / uLinBall containment helpers + periodic 80-node density
-- =========================================================================

private lemma list_filter_range7_sum_op {α : Type*} [AddCommMonoid α] (j : ℕ) (f : ℕ → α) :
    (((List.range 7).filter (fun l => j + 1 ≤ l)).map f).sum = ∑ l ∈ Finset.Icc (j + 1) 6, f l := by
  have hnd : ((List.range 7).filter (fun l => j + 1 ≤ l)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
  omega

private lemma phase12_mul_mod12 (l n : ℕ) :
    (phase12Ball (l * (n % 12))).Contains (Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
  have h := phase12Ball_contains (l * (n % 12))
  convert h using 1
  have h2 : Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (n : ℂ)) =
      Complex.exp (Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6) := by
    congr 1; push_cast; ring
  rw [h2]
  have h3 : (l * n : ℕ) = (l * (n % 12)) + 12 * (l * (n / 12)) := by
    have := (Nat.mod_add_div n 12).symm; nlinarith
  have h4 : Complex.I * Real.pi * ((l * n : ℕ) : ℂ) / 6 =
      Complex.I * Real.pi * ((l * (n % 12) : ℕ) : ℂ) / 6 + ((l * (n / 12) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [h3]; push_cast; ring
  rw [h4, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma uConstBall_contains (n j : ℕ) :
    (uConstBall (n % 12) j).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
  set L := (List.range 7).filter (fun l => j + 1 ≤ l)
  unfold uConstBall
  have hs := sumListCBall_contains
    (L.map fun l : ℕ => ((PcoeffBall l).mul (phase12Ball (l * (n % 12)))).scaleRat l 6)
    (L.map fun l : ℕ => ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))
    (by simp) (fun i hi => by
      have hiL : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      have hm := CBall.contains_scaleRat (CBall.contains_mul (PcoeffBall_contains (L[i]'hiL)) (phase12_mul_mod12 (L[i]'hiL) n)) (L[i]'hiL) (by norm_num : 0 < 6)
      convert hm using 1; push_cast; ring)
  rw [list_filter_range7_sum_op] at hs
  have h2 := CBall.contains_scaleRat (CBall.contains_mulReal hs piSqBall_contains) (-2) (by norm_num : 0 < 1)
  convert h2 using 1; push_cast; ring

private lemma uLinBall_contains (n j : ℕ) :
    (uLinBall (n % 12) j).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
  set L := (List.range 7).filter (fun l => j + 1 ≤ l)
  unfold uLinBall
  have hs := sumListCBall_contains
    (L.map fun l : ℕ => (PcoeffBall l).mul (phase12Ball (l * (n % 12))))
    (L.map fun l : ℕ => Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))
    (by simp) (fun i hi => by
      have hiL : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      exact CBall.contains_mul (PcoeffBall_contains (L[i]'hiL)) (phase12_mul_mod12 (L[i]'hiL) n))
  rw [list_filter_range7_sum_op] at hs
  have h2 := CBall.contains_scaleRat (CBall.contains_mulReal hs piSqBall_contains) (-2) (by norm_num : 0 < 1)
  convert h2 using 1; push_cast; ring

private lemma uConst_sub_t_uLin (n j : ℕ) (t : ℝ) :
    (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) -
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) * (t : ℂ) =
    -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n) := by
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [mul_assoc (-2 * (Real.pi : ℂ) ^ 2), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring

def resPolysLit : List (List (Int × Int × Int × Int)) := [[(-2, -4, 1, 3),
  (-13, 3, 11, 0),
  (-55, 394, 53, -301),
  (382, 5658, -231, -4688),
  (10748, 50050, -8611, -45048),
  (128313, 246018, -114876, -267388),
  (976077, -804949, -1037705, 105643),
  (3646952, -34846939, -6005382, 34369042),
  (0, 0, 0, 0)],
 [(2, -6, -2, 4),
  (13, -87, -11, 70),
  (-21, -805, 5, 685),
  (-1481, -4320, 1140, 4098),
  (-20506, 7495, 17354, -266),
  (-176685, 505187, 166591, -396209),
  (-824472, 7003719, 1011732, -6510015),
  (3183411, 63030995, -574123, -75237042),
  (-670689128, -6398628799, -250018302, 4107732082)],
 [(0, -6, 0, 5),
  (-6, -60, 4, 49),
  (-136, -379, 108, 338),
  (-1494, -352, 1265, 647),
  (-10361, 29035, 9641, -21534),
  (-21638, 472037, 32128, -402283),
  (611891, 4536095, -428528, -4440927),
  (11390977, 27049982, -11312377, -34985096),
  (93524468, 564897270, -186215974, -65204793)],
 [(0, 2, 0, -2),
  (6, 5, -4, -5),
  (70, -144, -58, 104),
  (558, -2609, -491, 2114),
  (2121, -26523, -2269, 23159),
  (-18461, -165597, 10836, 164974),
  (-472882, -107613, 399655, 403751),
  (-5593246, 13405071, 5915710, -10980954),
  (-64146977, 121133118, 82882809, -327822296)],
 [(0, 0, 0, 0),
  (0, 1, 0, -1),
  (-1, 19, 1, -15),
  (21, 169, -14, -145),
  (425, 858, -344, -839),
  (4565, -2296, -4050, 547),
  (30744, -112653, -31773, 90515),
  (54905, -1515007, -120136, 1498351),
  (-1358193, -16329465, 1979670, 21637038)],
 [(0, 0, 0, 0),
  (0, 1, 0, -1),
  (2, 9, -2, -8),
  (34, 13, -28, -18),
  (302, -632, -266, 463),
  (1477, -10734, -1524, 8978),
  (-4974, -105568, 1240, 99081),
  (-210208, -634307, 177992, 747946),
  (-2932910, -940875, 3636920, 2145806)]]

def qList9 : List ℕ := [8, 7, 6, 5, 4, 3, 2, 1, 0]

private lemma resPolysLit_eq :
    resPolysLit = residueList.map (fun r =>
      qList9.map fun q => if 12 * q + r = 0 then (0, 0, 0, 0) else tableRaw (12 * q + r)) := by
  decide +kernel

def rawPolyDot : List Int → List CBall → Int → Int → Nat → CBall
  | c :: cs, ⟨zr, zi, zd⟩ :: zs, r, i, e =>
    rawPolyDot cs zs (r + c * zr) (i + c * zi) (e + c.natAbs * zd)
  | _, _, r, i, e => ⟨r, i, e⟩

private lemma resPolysLit_length : resPolysLit.length = 6 := rfl

private lemma rawPolyDot_spec : ∀ (cs : List Int) (zs : List CBall) (ws : List ℂ) (r i : Int) (e : Nat)
    (_hl1 : cs.length = zs.length) (hl2 : zs.length = ws.length),
    (∀ k (hk : k < zs.length), (zs[k]).Contains (ws[k]'(by omega))) →
    ∀ (acc : ℂ), (⟨r, i, e⟩ : CBall).Contains acc →
      (rawPolyDot cs zs r i e).Contains (acc + (List.zipWith (fun (c : ℤ) (w : ℂ) => (c : ℂ) * w) cs ws).sum)
  | [], [], [], r, i, e, _, _, _, acc, hacc => by simpa [rawPolyDot] using hacc
  | c :: cs, z :: zs, w :: ws, r, i, e, hl1, hl2, hzs, acc, hacc => by
    have hmul := CBall.contains_mulInt (hzs 0 (by simp)) c
    simp only [List.getElem_cons_zero] at hmul
    have hadd := CBall.contains_add hacc hmul
    simp only [CBall.add, CBall.mulInt] at hadd
    simp only [List.length_cons, Nat.succ_inj] at hl1 hl2
    have ih := rawPolyDot_spec cs zs ws (r + c * z.re) (i + c * z.im) (e + c.natAbs * z.rad) hl1 hl2
      (fun k hk => hzs (k + 1) (by simpa using hk)) (acc + (c : ℂ) * w) hadd
    simpa only [rawPolyDot, List.zipWith_cons_cons, List.sum_cons, add_assoc] using ih
  | [], _ :: _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, _, h, _, _, _ => by simp at h

def baseResSums5 (en0 : CBall) : List CBall × List CBall × List CBall × List CBall :=
  forceCBall (en0.mul en0) fun e2 =>
  forceCBall (e2.mul en0) fun e3 =>
  forceCBall (e2.mul e2) fun e4 =>
  forceCBall (e3.mul e3) fun e6 =>
  forceCBall (e4.mul e3) fun e7 =>
  forceCBall (e6.mul e3) fun e9 =>
  forceCBall (e6.mul e6) fun z1 =>
  forceCBall (z1.mul z1) fun z2 =>
  forceCBall (z2.mul z1) fun z3 =>
  forceCBall (z2.mul z2) fun z4 =>
  forceCBall (z4.mul z1) fun z5 =>
  forceCBall (z4.mul z2) fun z6 =>
  forceCBall (z4.mul z3) fun z7 =>
  forceCBall (z4.mul z4) fun z8 =>
  let zPows := [z8, z7, z6, z5, z4, z3, z2, z1, CBall.one]
  let rPows := [CBall.one, en0, e3, e4, e7, e9]
  let mk (sel : Int × Int × Int × Int → Int) :=
    List.zipWith (fun poly rp =>
      forceCBall (rawPolyDot (poly.map sel) zPows 0 0 0) fun p =>
      forceCBall (p.scaleRat 1 (10 ^ 10)) fun ps =>
      rp.mul ps) resPolysLit rPows
  (mk (fun t => t.1), mk (fun t => t.2.1), mk (fun t => t.2.2.1), mk (fun t => t.2.2.2))

def pieceDensAtV5 (uCj uLj vCj : List CBall) (initF0 initL0 initT0 : CBall)
    (tB wB : RBall) (sums : List CBall × List CBall × List CBall × List CBall) : CBall × CBall :=
  match sums with
  | (cF, dF, cT, dT) =>
    forceCBall (dotC uCj cF) fun ucF =>
    forceCBall (dotC vCj dF) fun vdF =>
    forceCBall ((initF0.add ucF).add vdF) fun aF0 =>
    forceCBall (dotC uLj cF) fun ulF =>
    forceCBall (initL0.add ulF) fun aFL =>
    forceCBall (aFL.mulReal tB) fun aFLt =>
    forceCBall (aF0.sub aFLt) fun sF =>
    forceCBall (dotC uCj cT) fun ucT =>
    forceCBall (dotC vCj dT) fun vdT =>
    forceCBall ((initT0.add ucT).add vdT) fun aT0 =>
    forceCBall (dotC uLj cT) fun aTL =>
    forceCBall (aTL.mulReal tB) fun aTLt =>
    forceCBall (aT0.sub aTLt) fun sT =>
    (sF.mulReal wB, sT.mulReal wB)

private lemma phase12_neg_mul_contains (j r : ℕ) :
    (phase12Ball ((12 - (j * r) % 12) % 12)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6)) := by
  have h := phase12Ball_contains ((12 - (j * r) % 12) % 12)
  convert h using 1
  have hmod : (((12 - (j * r) % 12) % 12 : ℕ) : ℂ) + ((j * r : ℕ) : ℂ) =
      12 * ((((j * r) / 12 + if (j * r) % 12 = 0 then 0 else 1 : ℕ) : ℂ)) := by
    have hnat : (12 - (j * r) % 12) % 12 + j * r = 12 * ((j * r) / 12 + if (j * r) % 12 = 0 then 0 else 1) := by
      split_ifs with hz
      · omega
      · have hlt : (j * r) % 12 < 12 := Nat.mod_lt _ (by omega)
        have hm : (12 - (j * r) % 12) % 12 = 12 - (j * r) % 12 := Nat.mod_eq_of_lt (by omega)
        omega
    exact_mod_cast hnat
  set K : ℕ := (j * r) / 12 + if (j * r) % 12 = 0 then 0 else 1
  have hexp : Complex.I * Real.pi * (((12 - (j * r) % 12) % 12 : ℕ) : ℂ) / 6 =
      -Complex.I * Real.pi * ((j * r : ℕ) : ℂ) / 6 + (K : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : (((12 - (j * r) % 12) % 12 : ℕ) : ℂ) = 12 * (K : ℂ) - ((j * r : ℕ) : ℂ) := eq_sub_of_add_eq hmod
    rw [h1]; ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  push_cast; rfl

private lemma exp_neg_shift_decompose (j v n : ℕ) :
    Complex.exp (-Complex.I * Real.pi * (gridT j v : ℂ) * n) =
      Complex.exp (-Complex.I * Real.pi * ((j * (n % 12) : ℕ) : ℝ) / 6) *
      Complex.exp (-Complex.I * Real.pi * (gridT 0 v : ℂ) * n) := by
  rw [← Complex.exp_add]
  have hdm : (n : ℂ) = ((n % 12 : ℕ) : ℂ) + 12 * ((n / 12 : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n 12).symm
  have hgt : (gridT j v : ℂ) = (gridT 0 v : ℂ) + (j : ℂ) / 6 := by
    rw [gridT_shift]; push_cast; ring
  let k : ℕ := j * (n / 12)
  have hk_cast : ((-(k : ℤ) : ℤ) : ℂ) = -((j : ℂ) * ((n / 12 : ℕ) : ℂ)) := by
    simp only [Int.cast_neg, Int.cast_natCast]
    simp only [k, Nat.cast_mul]
  have hexp : -Complex.I * Real.pi * (gridT j v : ℂ) * n =
      (-Complex.I * Real.pi * ((j * (n % 12) : ℕ) : ℝ) / 6 + -Complex.I * Real.pi * (gridT 0 v : ℂ) * n) +
      ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hgt, hk_cast]
    have h1 : -Complex.I * Real.pi * ((gridT 0 v : ℂ) + (j : ℂ) / 6) * (n : ℂ) =
        -Complex.I * Real.pi * (gridT 0 v : ℂ) * (n : ℂ) +
        (-Complex.I * Real.pi * ((j : ℂ) / 6)) * (((n % 12 : ℕ) : ℂ) + 12 * ((n / 12 : ℕ) : ℂ)) := by
      rw [← hdm]; ring
    have hjr : (((j * (n % 12) : ℕ) : ℝ) : ℂ) = (j : ℂ) * ((n % 12 : ℕ) : ℂ) := by
      simp only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [h1, hjr]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma list_flatMap_map_sum {α β : Type*} (L : List α) (g : α → List β) (f : β → ℂ) :
    (L.map fun a => ((g a).map f).sum).sum = ((L.flatMap g).map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_flatMap_congr {α β : Type*} {L : List α} {f g : α → List β}
    (h : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private lemma list_sum_subset_zero {s1 s2 : List ℕ} (hnd1 : s1.Nodup) (hnd2 : s2.Nodup)
    (hsub : ∀ n ∈ s1, n ∈ s2) (f : ℕ → ℂ) (hzero : ∀ n ∈ s2, n ∉ s1 → f n = 0) :
    (s1.map f).sum = (s2.map f).sum := by
  rw [← List.sum_toFinset _ hnd1, ← List.sum_toFinset _ hnd2]
  exact Finset.sum_subset (fun n hn => List.mem_toFinset.mpr (hsub n (List.mem_toFinset.mp hn)))
    (fun n hn hnot => hzero n (List.mem_toFinset.mp hn) (fun h => hnot (List.mem_toFinset.mpr h)))

private def gridNat54 : List ℕ := residueList.flatMap fun r => qList9.map fun q => 12 * q + r
private lemma gridNat54_all : ∀ n ∈ gridNat54, n ∈ tableNodeList ∨ n = 0 ∨ 100 < n := by decide +kernel
private lemma gridNat54_sub : ∀ n ∈ tableNodeList, n ∈ gridNat54 := by decide +kernel
private lemma gridNat54_nodup : gridNat54.Nodup := by decide +kernel

private lemma tableNodes_sum_eq_res_q (f : ℕ → ℂ) (hf0 : f 0 = 0) (hfhi : ∀ n, 100 < n → f n = 0) :
    (∑ n ∈ tableNodes, f n) =
      (residueList.map fun r => (qList9.map fun q => f (12 * q + r)).sum).sum := by
  have hflat : (residueList.map fun r => (qList9.map fun q => f (12 * q + r)).sum).sum = (gridNat54.map f).sum := by
    unfold gridNat54
    rw [← list_flatMap_map_sum residueList (fun r => qList9.map fun q => 12 * q + r) f]
    apply congrArg List.sum; apply List.map_congr_left; intro r _
    rw [List.map_map]; rfl
  rw [← tableNodeList_eq_finset, List.sum_toFinset _ tableNodeList_nodup, hflat]
  exact list_sum_subset_zero tableNodeList_nodup gridNat54_nodup gridNat54_sub f fun n hn hnot => by
    rcases gridNat54_all n hn with h1 | rfl | h2
    · exact absurd h1 hnot
    · exact hf0
    · exact hfhi n h2

private lemma list_mul_sum_c (c : ℂ) (L : List ℂ) : c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma forceCBall_goal {α : Type*} {a : CBall} {k : CBall → α} {P : α → Prop}
    (h : ∀ x, x = a → P (k x)) : P (forceCBall a k) := by
  rw [forceCBall_eq]; exact h a rfl

private def baseResSums5Pred (v : ℕ) (s : List CBall × List CBall × List CBall × List CBall) : Prop :=
  s.1.length = 6 ∧ s.2.1.length = 6 ∧ s.2.2.1.length = 6 ∧ s.2.2.2.length = 6 ∧
  (∀ k (hk : k < 6) (h1 : k < s.1.length) (h2 : k < s.2.1.length) (h3 : k < s.2.2.1.length) (h4 : k < s.2.2.2.length),
    let r := residueList[k]'(by simpa [residueList] using hk)
    (s.1[k]'h1).Contains
      ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableC false (12 * q + r) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum) ∧
    (s.2.1[k]'h2).Contains
      ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableD false (12 * q + r) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum) ∧
    (s.2.2.1[k]'h3).Contains
      ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableC true (12 * q + r) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum) ∧
    (s.2.2.2[k]'h4).Contains
      ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableD true (12 * q + r) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum))

private lemma baseResSums5_contains {v : ℕ} {en0 : CBall}
    (hen0 : en0.Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v))) :
    baseResSums5Pred v (baseResSums5 en0) := by
  unfold baseResSums5
  apply forceCBall_goal; intro e2 he2_def
  apply forceCBall_goal; intro e3 he3_def
  apply forceCBall_goal; intro e4 he4_def
  apply forceCBall_goal; intro e6 he6_def
  apply forceCBall_goal; intro e7 he7_def
  apply forceCBall_goal; intro e9 he9_def
  apply forceCBall_goal; intro z1 hz1_def
  apply forceCBall_goal; intro z2 hz2_def
  apply forceCBall_goal; intro z3 hz3_def
  apply forceCBall_goal; intro z4 hz4_def
  apply forceCBall_goal; intro z5 hz5_def
  apply forceCBall_goal; intro z6 hz6_def
  apply forceCBall_goal; intro z7 hz7_def
  apply forceCBall_goal; intro z8 hz8_def
  unfold baseResSums5Pred; dsimp only
  set α := Complex.exp (-Complex.I * Real.pi * gridT 0 v)
  have hmul : ∀ {a b : CBall} {p q r : ℕ}, p + q = r → a.Contains (α ^ p) → b.Contains (α ^ q) → (a.mul b).Contains (α ^ r) := by
    intro a b p q r hr ha hb; rw [← hr, pow_add]; exact CBall.contains_mul ha hb
  have he1 : en0.Contains (α ^ 1) := by simpa using hen0
  have he2 : e2.Contains (α ^ 2) := by rw [he2_def]; exact hmul rfl he1 he1
  have he3 : e3.Contains (α ^ 3) := by rw [he3_def]; exact hmul rfl he2 he1
  have he4 : e4.Contains (α ^ 4) := by rw [he4_def]; exact hmul rfl he2 he2
  have he6 : e6.Contains (α ^ 6) := by rw [he6_def]; exact hmul rfl he3 he3
  have he7 : e7.Contains (α ^ 7) := by rw [he7_def]; exact hmul rfl he4 he3
  have he9 : e9.Contains (α ^ 9) := by rw [he9_def]; exact hmul rfl he6 he3
  have hz1 : z1.Contains (α ^ 12) := by rw [hz1_def]; exact hmul rfl he6 he6
  have hz2 : z2.Contains (α ^ 24) := by rw [hz2_def]; exact hmul rfl hz1 hz1
  have hz3 : z3.Contains (α ^ 36) := by rw [hz3_def]; exact hmul rfl hz2 hz1
  have hz4 : z4.Contains (α ^ 48) := by rw [hz4_def]; exact hmul rfl hz2 hz2
  have hz5 : z5.Contains (α ^ 60) := by rw [hz5_def]; exact hmul rfl hz4 hz1
  have hz6 : z6.Contains (α ^ 72) := by rw [hz6_def]; exact hmul rfl hz4 hz2
  have hz7 : z7.Contains (α ^ 84) := by rw [hz7_def]; exact hmul rfl hz4 hz3
  have hz8 : z8.Contains (α ^ 96) := by rw [hz8_def]; exact hmul rfl hz4 hz4
  set zPows := [z8, z7, z6, z5, z4, z3, z2, z1, CBall.one]
  set rPows := [CBall.one, en0, e3, e4, e7, e9]
  have hzPows_c : ∀ m (hm : m < 9), (zPows[m]'(by simp [zPows]; exact hm)).Contains (α ^ (12 * qList9[m]'(by simp [qList9]; exact hm))) := by
    intro m hm
    interval_cases m <;> simp only [zPows, qList9, List.getElem_cons_zero, List.getElem_cons_succ]
    · exact hz8
    · exact hz7
    · exact hz6
    · exact hz5
    · exact hz4
    · exact hz3
    · exact hz2
    · exact hz1
    · simpa using CBall.contains_one
  have hrPows_c : ∀ k (hk : k < 6), (rPows[k]'(by simp [rPows]; exact hk)).Contains (α ^ residueList[k]'(by simp [residueList]; exact hk)) := by
    intro k hk
    interval_cases k <;> simp only [rPows, residueList, List.getElem_cons_zero, List.getElem_cons_succ]
    · simpa using CBall.contains_one
    · exact he1
    · exact he3
    · exact he4
    · exact he7
    · exact he9
  have hmk : ∀ (sel : Int × Int × Int × Int → Int) (hsel0 : sel (0, 0, 0, 0) = 0) (fval : ℕ → ℝ)
      (hfsel : ∀ n, n ≠ 0 → (fval n : ℝ) = (sel (tableRaw n) : ℝ) / ((10 ^ 10 : ℕ) : ℝ))
      (k : ℕ) (hk : k < 6),
      let r := residueList[k]'(by simp [residueList]; exact hk)
      let poly := resPolysLit[k]'(by rw [resPolysLit_length]; exact hk)
      let rp := rPows[k]'(by simp [rPows]; exact hk)
      (forceCBall (rawPolyDot (poly.map sel) zPows 0 0 0) fun p =>
       forceCBall (p.scaleRat 1 (10 ^ 10)) fun ps => rp.mul ps).Contains
        ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else (fval (12 * q + r) : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum) := by
    intro sel hsel0 fval hfsel k hk
    dsimp only
    rw [forceCBall_eq, forceCBall_eq]
    set r := residueList[k]'(by simp [residueList]; exact hk)
    have hpoly_eq : resPolysLit[k]'(by rw [resPolysLit_length]; exact hk) =
        qList9.map fun q => if 12 * q + r = 0 then (0, 0, 0, 0) else tableRaw (12 * q + r) := by
      simp only [resPolysLit_eq, List.getElem_map]; rfl
    have hraw := rawPolyDot_spec ((resPolysLit[k]'(by rw [resPolysLit_length]; exact hk)).map sel) zPows
      (qList9.map fun q => α ^ (12 * q)) 0 0 0
      (by rw [hpoly_eq]; simp [zPows, qList9]) (by simp [zPows, qList9])
      (fun m hm => by simp only [List.getElem_map]; exact hzPows_c m (by simpa [zPows] using hm))
      0 CBall.contains_zero
    rw [zero_add] at hraw
    have hsc := CBall.contains_scaleRat hraw 1 (by positivity : 0 < 10 ^ 10)
    have hm := CBall.contains_mul (hrPows_c k hk) hsc
    convert hm using 1
    rw [hpoly_eq, List.map_map, list_mul_sum_c, list_mul_sum_c]
    have hzip : List.zipWith (fun (c : ℤ) (w : ℂ) => (c : ℂ) * w)
        (List.map (sel ∘ fun q => if 12 * q + r = 0 then (0, 0, 0, 0) else tableRaw (12 * q + r)) qList9)
        (List.map (fun q => α ^ (12 * q)) qList9) =
        qList9.map (fun q => ((sel (if 12 * q + r = 0 then (0, 0, 0, 0) else tableRaw (12 * q + r)) : ℤ) : ℂ) * α ^ (12 * q)) := by
      apply List.ext_getElem (by simp)
      intro m _ _; simp [List.getElem_map]
    rw [hzip, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro q _
    simp only [Function.comp_apply]
    by_cases hz : 12 * q + r = 0
    · simp only [hz, ite_true, hsel0, Int.cast_zero, zero_mul, mul_zero]
    · simp only [hz, ite_false]
      have hf := hfsel (12 * q + r) hz
      have hα : Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ)) = α ^ r * α ^ (12 * q) := by
        rw [← pow_add, add_comm r (12 * q), ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hα]
      have hfc : (fval (12 * q + r) : ℂ) = ((sel (tableRaw (12 * q + r)) : ℤ) : ℂ) / ((10 ^ 10 : ℕ) : ℂ) := by
        exact_mod_cast hf
      rw [hfc]; push_cast; ring
  have hlen_zip : ∀ f : List (Int × Int × Int × Int) → CBall → CBall, (List.zipWith f resPolysLit rPows).length = 6 := by
    intro f; rw [List.length_zipWith, resPolysLit_length]; rfl
  refine ⟨hlen_zip _, hlen_zip _, hlen_zip _, hlen_zip _, fun k hk _ _ _ _ => ?_⟩
  simp only [List.getElem_zipWith]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hmk (fun t => t.1) rfl (fun n => (tableC false n : ℝ)) (fun n hn => by simp [tableC, hn]) k hk
  · exact hmk (fun t => t.2.1) rfl (fun n => (tableD false n : ℝ)) (fun n hn => by simp [tableD, hn]) k hk
  · exact hmk (fun t => t.2.2.1) rfl (fun n => (tableC true n : ℝ)) (fun n hn => by simp [tableC, hn]) k hk
  · exact hmk (fun t => t.2.2.2) rfl (fun n => (tableD true n : ℝ)) (fun n hn => by simp [tableD, hn]) k hk

private lemma pieceDensAtV5_contains {j v : ℕ} (_hj : j < 6)
    {uCj uLj vCj : List CBall} {initF0 initL0 initT0 : CBall}
    {tB wB : RBall} {en0 : CBall}
    (huC_len : uCj.length = 6) (huL_len : uLj.length = 6) (hvC_len : vCj.length = 6)
    (huC : ∀ k (hk : k < 6),
      let r := residueList[k]'(by simpa [residueList] using hk)
      (uCj[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
          ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))))
    (huL : ∀ k (hk : k < 6),
      let r := residueList[k]'(by simpa [residueList] using hk)
      (uLj[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
          Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))))
    (hvC : ∀ k (hk : k < 6),
      let r := residueList[k]'(by simpa [residueList] using hk)
      (vCj[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
          Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))))
    (hiF0 : initF0.Contains ((-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l) +
        (11 / 25 : ℂ) * (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l)))
    (hiL0 : initL0.Contains (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l))
    (hiT0 : initT0.Contains ((-46 / 125 : ℂ) * (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l)))
    (ht : tB.Contains (gridT j v)) (hw : wB.Contains (gridW v))
    (hen0 : en0.Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v))) :
    let p := pieceDensAtV5 uCj uLj vCj initF0 initL0 initT0 tB wB (baseResSums5 en0)
    p.1.Contains (((gridW v : ℝ) : ℂ) * tableComplexDensity false j (gridT j v)) ∧
    p.2.Contains (((gridW v : ℝ) : ℂ) * tableComplexDensity true j (gridT j v)) := by
  have hbs := baseResSums5_contains hen0
  unfold baseResSums5Pred at hbs
  set sums := baseResSums5 en0
  unfold pieceDensAtV5
  simp only [forceCBall_eq]
  have hres_lt12 : ∀ r ∈ residueList, r < 12 := by decide
  have hphase_l : ∀ (l q r : ℕ), Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (12 * q + r : ℕ)) =
      Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r) := by
    intro l q r
    have h1 : Complex.I * Real.pi * (l : ℂ) / 6 * ((12 * q + r : ℕ) : ℂ) =
        Complex.I * Real.pi * (l : ℂ) / 6 * (r : ℂ) + ((l * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  -- Helper: combine the 3 dotCs for boolean `a`
  have hmain : ∀ (a : Bool) (cL dL : List CBall) (hcLen : cL.length = 6) (hdLen : dL.length = 6),
      (∀ k (hk : k < 6),
        let r := residueList[k]'(by simpa [residueList] using hk)
        (cL[k]'(by omega)).Contains ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableC a (12 * q + r) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum) ∧
        (dL[k]'(by omega)).Contains ((qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableD a (12 * q + r) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum)) →
      let zUC : List ℂ := residueList.map fun r => Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))
      let zUL : List ℂ := residueList.map fun r => Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))
      let zVC : List ℂ := residueList.map fun r => Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))
      let wC : List ℂ := residueList.map fun r => (qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableC a (12 * q + r) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum
      let wD : List ℂ := residueList.map fun r => (qList9.map fun q => (if 12 * q + r = 0 then (0 : ℂ) else ((tableD a (12 * q + r) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * gridT 0 v * (12 * q + r : ℕ))).sum
      (dotC uCj cL).Contains ((List.zipWith (· * ·) zUC wC).sum) ∧
      (dotC uLj cL).Contains ((List.zipWith (· * ·) zUL wC).sum) ∧
      (dotC vCj dL).Contains ((List.zipWith (· * ·) zVC wD).sum) ∧
      ((List.zipWith (· * ·) zUC wC).sum + (List.zipWith (· * ·) zVC wD).sum - (List.zipWith (· * ·) zUL wC).sum * (gridT j v : ℂ) =
        ∑ n ∈ tableNodes, (((tableC a n : ℝ) : ℂ) * complexU n j (gridT j v) + ((tableD a n : ℝ) : ℂ) * complexV n j (gridT j v))) := by
    intro a cL dL hcLen hdLen hcd
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact dotC_contains (by simp [huC_len, residueList]) (by simp [hcLen, residueList]) (by omega)
        (fun k hk => by simp only [List.getElem_map]; exact huC k (by omega))
        (fun k hk => by simp only [List.getElem_map]; exact (hcd k (by omega)).1)
    · exact dotC_contains (by simp [huL_len, residueList]) (by simp [hcLen, residueList]) (by omega)
        (fun k hk => by simp only [List.getElem_map]; exact huL k (by omega))
        (fun k hk => by simp only [List.getElem_map]; exact (hcd k (by omega)).1)
    · exact dotC_contains (by simp [hvC_len, residueList]) (by simp [hdLen, residueList]) (by omega)
        (fun k hk => by simp only [List.getElem_map]; exact hvC k (by omega))
        (fun k hk => by simp only [List.getElem_map]; exact (hcd k (by omega)).2)
    · have hzw : ∀ (f g : ℕ → ℂ),
          List.zipWith (· * ·) (residueList.map f) (residueList.map g) = residueList.map (fun r => f r * g r) := by
        intro f g; apply List.ext_getElem (by simp); intro i _ _; simp [List.getElem_map]
      rw [hzw, hzw, hzw]
      have hlist_comb : ∀ (L : List ℕ) (f1 f2 f3 : ℕ → ℂ) (t : ℂ),
          (L.map f1).sum + (L.map f2).sum - (L.map f3).sum * t = (L.map fun r => f1 r - f3 r * t + f2 r).sum := by
        intro L f1 f2 f3 t; induction L with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih
      rw [hlist_comb]
      have htn_eq : (∑ n ∈ tableNodes, (if n = 0 then (0 : ℂ) else ((tableC a n : ℝ) : ℂ) * complexU n j (gridT j v) + ((tableD a n : ℝ) : ℂ) * complexV n j (gridT j v))) =
          ∑ n ∈ tableNodes, (((tableC a n : ℝ) : ℂ) * complexU n j (gridT j v) + ((tableD a n : ℝ) : ℂ) * complexV n j (gridT j v)) := by
        apply Finset.sum_congr rfl; intro n hn
        have hne : n ≠ 0 := by
          rw [← tableNodeList_eq_finset, List.mem_toFinset] at hn
          exact (tableNodeList_mem_node n hn).1.ne'
        simp only [hne, ite_false]
      have htab := tableNodes_sum_eq_res_q
        (f := fun n => if n = 0 then (0 : ℂ) else ((tableC a n : ℝ) : ℂ) * complexU n j (gridT j v) + ((tableD a n : ℝ) : ℂ) * complexV n j (gridT j v))
        (by simp) (fun n hn => by
          have hraw : tableRaw n = (0, 0, 0, 0) := tableRaw_large hn
          have hne : n ≠ 0 := by omega
          simp only [hne, ite_false]
          cases a <;> simp [tableC, tableD, hne, hraw])
      refine (Eq.trans ?_ htab.symm).trans htn_eq
      apply congrArg List.sum; apply List.map_congr_left; intro r hr
      have hr12 : r < 12 := hres_lt12 r hr
      rw [list_mul_sum_c, list_mul_sum_c, list_mul_sum_c]
      have hq_comb : ∀ (L : List ℕ) (g1 g2 g3 : ℕ → ℂ) (t : ℂ),
          (L.map g1).sum - (L.map g3).sum * t + (L.map g2).sum = (L.map fun q => g1 q - g3 q * t + g2 q).sum := by
        intro L g1 g2 g3 t; induction L with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih
      rw [List.map_map, List.map_map, List.map_map, hq_comb]
      apply congrArg List.sum; apply List.map_congr_left; intro q _
      simp only [Function.comp_apply]
      by_cases hz : 12 * q + r = 0
      · simp only [hz, ite_true, zero_mul, mul_zero, sub_zero, add_zero]
      · simp only [hz, ite_false]
        have hmod : (12 * q + r) % 12 = r := by omega
        have hexp := exp_neg_shift_decompose j v (12 * q + r)
        rw [hmod] at hexp
        have hu_eq : Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r)) *
            Complex.exp (-Complex.I * Real.pi * (gridT 0 v : ℂ) * (12 * q + r : ℕ)) -
            Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r)) *
            Complex.exp (-Complex.I * Real.pi * (gridT 0 v : ℂ) * (12 * q + r : ℕ)) * (gridT j v : ℂ) =
            complexU (12 * q + r) j (gridT j v) := by
          unfold complexU
          have hsum_eq : (∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6 - gridT j v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (12 * q + r : ℕ))) =
              ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6 - gridT j v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r) := by
            apply Finset.sum_congr rfl; intro l _; rw [hphase_l]
          rw [hsum_eq, hexp]
          have hu := uConst_sub_t_uLin r j (gridT j v)
          linear_combination Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
            Complex.exp (-Complex.I * Real.pi * (gridT 0 v : ℂ) * (12 * q + r : ℕ)) * hu
        have hv_eq : Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
            (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r)) *
            Complex.exp (-Complex.I * Real.pi * (gridT 0 v : ℂ) * (12 * q + r : ℕ)) =
            complexV (12 * q + r) j (gridT j v) := by
          unfold complexV
          have hsum_eq : (∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * (12 * q + r : ℕ))) =
              ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r) := by
            apply Finset.sum_congr rfl; intro l _; rw [hphase_l]
          rw [hsum_eq, hexp]; ring
        rw [← hu_eq, ← hv_eq]; ring
  have hF := hmain false sums.1 sums.2.1 hbs.1 hbs.2.1 (fun k hk =>
    have h := hbs.2.2.2.2 k hk (by rw [hbs.1]; exact hk) (by rw [hbs.2.1]; exact hk) (by rw [hbs.2.2.1]; exact hk) (by rw [hbs.2.2.2.1]; exact hk)
    ⟨h.1, h.2.1⟩)
  have hT := hmain true sums.2.2.1 sums.2.2.2 hbs.2.2.1 hbs.2.2.2.1 (fun k hk =>
    have h := hbs.2.2.2.2 k hk (by rw [hbs.1]; exact hk) (by rw [hbs.2.1]; exact hk) (by rw [hbs.2.2.1]; exact hk) (by rw [hbs.2.2.2.1]; exact hk)
    ⟨h.2.2.1, h.2.2.2⟩)
  have hu0_eq : (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l) -
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l) * (gridT j v : ℂ) = complexU 0 j (gridT j v) := by
    have h0 := uConst_sub_t_uLin 0 j (gridT j v)
    unfold complexU; simpa using h0
  have hv0_eq : (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l) = complexV 0 j (gridT j v) := by
    unfold complexV; simp
  refine ⟨?_, ?_⟩
  · have h1 := CBall.contains_sub (CBall.contains_add (CBall.contains_add hiF0 hF.1) hF.2.2.1)
      (CBall.contains_mulReal (CBall.contains_add hiL0 hF.2.1) ht)
    have h2 := CBall.contains_mulReal h1 hw
    convert h2 using 1
    unfold tableComplexDensity
    rw [← hu0_eq, ← hv0_eq, ← hF.2.2.2]
    have htc0 : ((tableC false 0 : ℝ) : ℂ) = 1 := by simp [tableC]
    have htd0 : ((tableD false 0 : ℝ) : ℂ) = 11 / 25 := by norm_num [tableD]
    rw [htc0, htd0]; ring
  · have h1 := CBall.contains_sub (CBall.contains_add (CBall.contains_add hiT0 hT.1) hT.2.2.1)
      (CBall.contains_mulReal hT.2.1 ht)
    have h2 := CBall.contains_mulReal h1 hw
    convert h2 using 1
    unfold tableComplexDensity
    rw [← hv0_eq, ← hT.2.2.2]
    have htc0 : ((tableC true 0 : ℝ) : ℂ) = 0 := by simp [tableC]
    have htd0 : ((tableD true 0 : ℝ) : ℂ) = -46 / 125 := by norm_num [tableD]
    rw [htc0, htd0]; ring

-- =========================================================================

-- Fast checkResGo forcing dotRe BEFORE widen/add (eliminates 2x dotRe!)
def checkResGoV5 (invQ6 D6 : List RBall) (aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT : List CBall) :
    List ℕ → ℕ → List CBall → List CBall → ℕ → ℕ → Bool
  | [], _, _, _, sumF, sumT =>
    decide (sumF * (10 ^ 8) < 11 * scale) && decide (sumT * (10 ^ 8) < 11 * scale)
  | m :: ms, prevM, curZ, aCurZ, sumF, sumT =>
    fCL (stepPowList ez ez2 ez3 prevM m curZ) fun curZ' =>
    fCL (stepPowList aez aez2 aez3 prevM m aCurZ) fun aCurZ' =>
    forceRBall (dotRe curZ' tLamT) fun dF0 =>
    forceRBall (dotRe curZ' tIzT) fun dF1 =>
    forceRBall (dotRe curZ' tLamF) fun dT0 =>
    forceRBall (dotRe curZ' tIzF) fun dT1 =>
    forceRBall (dotRe aTr0 aCurZ') fun a0 =>
    forceRBall (dotRe aTr1 aCurZ') fun a1 =>
    forceRBall ((dF0.widen (3 * 10 ^ 8)).add (a0.scaleRat 17 1000)) fun kF0 =>
    forceRBall ((dF1.widen (3 * 10 ^ 8)).add (a1.scaleRat 17 1000)) fun kF1 =>
    forceRBall ((dT0.widen (3 * 10 ^ 8)).add (a0.scaleRat (-13) 1000)) fun kT0 =>
    forceRBall ((dT1.widen (3 * 10 ^ 8)).add (a1.scaleRat (-13) 1000)) fun kT1 =>
    let eF := resCoordErrWith invQ6 D6 false m kF0 kF1
    let eT := resCoordErrWith invQ6 D6 true m kT0 kT1
    forceNat (sumF + eF) fun sumF' =>
    forceNat (sumT + eT) fun sumT' =>
      checkResGoV5 invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms m curZ' aCurZ' sumF' sumT'

private lemma checkResGoV5_eq : ∀ invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms prevM curZ aCurZ sumF sumT,
    checkResGoV5 invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms prevM curZ aCurZ sumF sumT =
    checkResGo invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms prevM curZ aCurZ sumF sumT
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, _, _, _ => rfl
  | invQ6, D6, aTr0, aTr1, ez, ez2, ez3, aez, aez2, aez3, tLamF, tLamT, tIzF, tIzT, m :: ms, prevM, curZ, aCurZ, sumF, sumT => by
    simp only [checkResGoV5, checkResGo, fCL_eq, forceCBallList_eq, forceRBall_eq, forceNat_eq]
    exact checkResGoV5_eq invQ6 D6 aTr0 aTr1 ez ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms m _ _ _ _


def checkPreFast : Bool := gridExpOk && expNeg0Ok && atomOk && qOk

def checkResV5 : Bool :=
  fCL ((List.range 12).map phase12Ball) fun ph12 =>
  fRL invQ6List fun invQ6 =>
  fRL D6List fun D6 =>
  fCL atomTrBase0 fun aTr0 =>
  fCL atomTrBase1 fun aTr1 =>
  fCLL uConst6x6 fun uC6 =>
  fCLL uLin6x6 fun uL6 =>
  fCLL vConst6x6 fun vC6 =>
  fRL ((List.range 80).map fejerNodeBall80) fun nodes =>
  fRL ((List.range 80).map gridWBall) fun weights =>
  fRL ((List.range 6).flatMap fun (j : ℕ) => nodes.map fun nv => ((RBall.rat (2 * (j : ℤ) + 1) 1).add nv).scaleRat 1 12) fun ts =>
  fCL (ts.map lamBall) fun lams =>
  fCL (ts.map izPiBall) fun izPis =>
  fCL ((ts.take 80).map fun t => ((itPiBall t).neg).expFast 2) fun expNeg0 =>
  fCL (izPis.map expFast6Opt) fun expZs =>
  fCL (List.zipWith CBall.mul expZs expZs) fun ez2 =>
  fCL (List.zipWith CBall.mul ez2 expZs) fun ez3 =>
  fCL (List.zipWith CBall.mul lams izPis) fun lamIz =>
  fCLL ((List.range 6).map fun j => List.zipWith (fun r uc => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul uc) residueList (uC6.getD j [])) fun puC6 =>
  fCLL ((List.range 6).map fun j => List.zipWith (fun r ul => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul ul) residueList (uL6.getD j [])) fun puL6 =>
  fCLL ((List.range 6).map fun j => List.zipWith (fun r vc => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul vc) residueList (vC6.getD j [])) fun pvC6 =>
  f4CL (expNeg0.map baseResSums5) fun baseSums =>
  fCPL ((List.range 6).flatMap fun j =>
    let uCj := puC6.getD j []
    let uLj := puL6.getD j []
    let vCj := pvC6.getD j []
    let u0C := uCj.getD 0 CBall.zero
    let u0L := uLj.getD 0 CBall.zero
    let v0C := vCj.getD 0 CBall.zero
    let initF0 := u0C.add (v0C.scaleRat 11 25)
    let initT0 := v0C.scaleRat (-46) 125
    let tsJ := (ts.drop (80 * j)).take 80
    List.zipWith (fun (tw : RBall × RBall) ss => pieceDensAtV5 uCj uLj vCj initF0 u0L initT0 tw.1 tw.2 ss) (List.zip tsJ weights) baseSums) fun densPairs =>
  fCL (densPairs.map Prod.fst) fun tDensF =>
  fCL (densPairs.map Prod.snd) fun tDensT =>
  fCL (List.zipWith CBall.mul tDensF lams) fun tLamF =>
  fCL (List.zipWith CBall.mul tDensT lams) fun tLamT =>
  fCL (List.zipWith CBall.mul tDensF lamIz) fun tIzF =>
  fCL (List.zipWith CBall.mul tDensT lamIz) fun tIzT =>
  (let ones480 := List.replicate 480 CBall.one
   let ones7 := List.replicate 7 CBall.one
   let origDirAtom := ((dotRe ((List.range 7).map atomCoeffBall) ones7).scaleRat 17 1000)
   let origTrAtom := ((dotRe aTr0 ones7).scaleRat (-13) 1000)
   let origDirInt := (dotRe tDensT ones480).widen (3 * 10 ^ 8)
   let origTrInt := (dotRe ones480 tLamF).widen (3 * 10 ^ 8)
   forceRBall ((origDirAtom.add origDirInt).add (origTrInt.add origTrAtom)) fun origTotal =>
   decide (3 * scaleInt < origTotal.mid - (origTotal.rad : ℤ))) &&
  (fCL atomExpZBase fun aez =>
   fCL (List.zipWith CBall.mul aez aez) fun aez2 =>
   fCL (List.zipWith CBall.mul aez2 aez) fun aez3 =>
   checkResGoV5 invQ6 D6 aTr0 aTr1 expZs ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT tableNodeList 0 (List.replicate 480 CBall.one) (List.replicate 7 CBall.one) 0 0)



lemma checkPreFast_ok : checkPreFast = true := by decide +kernel
lemma checkResV5_ok : checkResV5 = true := by decide +kernel


private lemma tableNodeList_props : ∀ m ∈ tableNodeList, 0 < m ∧ m % 12 ∈ residues ∧ m ≤ 100 := by decide +kernel
private lemma tableNodeList_val_eq :
    tableNodeList = ([node1, node3, node4] ++ (List.finRange 48).map eNode).map Subtype.val := by decide +kernel


private lemma expFast6Opt_grid_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 80) :
    (expFast6Opt (izPiBall (gridTBall j v))).Contains (Complex.exp (Complex.I * Real.pi * z (gridT j v))) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact expFast6Opt_contains (izPiBall_contains (gridTBall_contains j v) hchk.1) hchk.2

private lemma expNeg0_grid_contains (h0 : expNeg0Ok = true) {v : ℕ} (hv : v < 80) :
    (((itPiBall (gridTBall 0 v)).neg).expFast 2).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v)) := by
  have hchk := of_decide_eq_true (List.all_eq_true.mp h0 v (List.mem_range.mpr hv))
  have ht := CBall.contains_neg (itPiBall_contains (gridTBall_contains 0 v))
  have he := CBall.contains_expFast ht 2 hchk
  convert he using 2; ring

private lemma residueList_getD_eq (k : ℕ) (hk : k < 6) :
    residueList.getD k 0 = residueList[k]'(by simp [residueList]; exact hk) :=
  List.getD_eq_getElem _ _ (by simp [residueList]; exact hk)

private lemma residueList_resIdx {n : ℕ} (hn : n % 12 ∈ residues) :
    residueList[resIdx n]'(by simp [residueList]; exact resIdx_lt hn) = n % 12 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hr | hr | hr | hr | hr | hr <;> simp [residueList, resIdx, hr]

private lemma ts_flatMap_eq :
    ((List.range 6).flatMap fun (j : ℕ) => ((List.range 80).map fejerNodeBall80).map fun nv => ((RBall.rat (2 * (j : ℤ) + 1) 1).add nv).scaleRat 1 12) =
    flatMap6x80 gridTBall := by
  unfold flatMap6x80
  exact list_flatMap_congr fun j _ => by rw [List.map_map]; rfl

private lemma ws_flatMap_eq :
    ((List.range 6).flatMap fun _ => (List.range 80).map gridWBall) = flatMap6x80 (fun _ v => gridWBall v) := rfl

private lemma flatMap6x80_drop_take {α : Type*} (f : ℕ → ℕ → α) {j : ℕ} (hj : j < 6) :
    ((flatMap6x80 f).drop (80 * j)).take 80 = (List.range 80).map (fun v => f j v) := by
  apply List.ext_getElem
  · simp [flatMap6x80_length]; omega
  · intro v hv1 hv2
    have hv : v < 80 := by simpa using hv2
    rw [List.getElem_take, List.getElem_drop, flatMap6x80_getElem _ (80 * j + v) (by omega), List.getElem_map, List.getElem_range]
    have hq : (80 * j + v) / 80 = j := by omega
    have hr : (80 * j + v) % 80 = v := by omega
    rw [hq, hr]

private lemma flatMap6x80_take80 {α : Type*} (f : ℕ → ℕ → α) :
    (flatMap6x80 f).take 80 = (List.range 80).map (fun v => f 0 v) := by
  simpa using flatMap6x80_drop_take f (j := 0) (by omega)

-- Reused origin + residual extraction lemmas (copied from OperatorEngine tail)
private lemma origin_gt_three_of_check_v5 (hatomOk : atomOk = true)
    {tDensT tLamF : List CBall}
    (htdT_len : tDensT.length = 480) (htLF_len : tLamF.length = 480)
    (htdT_c : ∀ i (hi : i < 480), (tDensT[i]'(by omega)).Contains
      (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80))))
    (htLF_c : ∀ i (hi : i < 480), (tLamF[i]'(by omega)).Contains
      (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))))
    (horig_ok : (let ones480 := List.replicate 480 CBall.one
      let ones7 := List.replicate 7 CBall.one
      let origDirAtom := ((dotRe ((List.range 7).map atomCoeffBall) ones7).scaleRat 17 1000)
      let origTrAtom := ((dotRe atomTrBase0 ones7).scaleRat (-13) 1000)
      let origDirInt := (dotRe tDensT ones480).widen (3 * 10 ^ 8)
      let origTrInt := (dotRe ones480 tLamF).widen (3 * 10 ^ 8)
      forceRBall ((origDirAtom.add origDirInt).add (origTrInt.add origTrAtom)) fun origTotal =>
      decide (3 * scaleInt < origTotal.mid - (origTotal.rad : ℤ))) = true) :
    (3 : ℝ) < tableHJet true 0 0 := by
  have htr0 := K_table_dotRe_contains hatomOk (a := false) (m := 0) (ell := 0) (by omega) (by omega)
    (List.length_replicate) htLF_len (List.length_replicate)
    (fun i hi => by simp only [List.getElem_replicate, Nat.cast_zero, mul_zero, Complex.exp_zero]; exact CBall.contains_one)
    (fun i hi => by simpa only [pow_zero, mul_one] using htLF_c i hi)
    (fun j hj => by simp only [List.getElem_replicate, Nat.cast_zero, mul_zero, Complex.exp_zero]; exact CBall.contains_one)
  simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero] at htr0
  have hdirAtom : ((dotRe ((List.range 7).map atomCoeffBall) (List.replicate 7 CBall.one)).scaleRat 17 1000).Contains
      ((tableData true).C * Pmoment 0 0) := by
    have hdot := dotRe_contains (xs := (List.range 7).map atomCoeffBall) (ys := List.replicate 7 CBall.one)
      (zs := (List.range 7).map fun j => if j = 0 then Pcoeff 0 else 2 * Pcoeff j) (ws := List.replicate 7 (1 : ℂ))
      (by simp) (by simp) (by simp)
      (fun i hi => by simp only [List.getElem_map, List.getElem_range]; exact atomCoeffBall_contains i)
      (fun i hi => by simp only [List.getElem_replicate]; exact CBall.contains_one)
    have hsum : (List.zipWith (fun z w => (z * w).re) ((List.range 7).map fun j => if j = 0 then Pcoeff 0 else 2 * Pcoeff j) (List.replicate 7 (1 : ℂ))).sum =
        (Pcoeff 0 + ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j).re := by
      rw [List.range_eq_range', show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] by rfl]
      simp [Finset.sum_Icc_succ_top]; ring
    rw [hsum] at hdot
    have hsc := RBall.contains_scaleRat hdot 17 (by norm_num : 0 < 1000)
    convert hsc using 1
    unfold Pmoment tableData tableConstant; simp
  have hdirInt : ((dotRe tDensT (List.replicate 480 CBall.one)).widen (3 * 10 ^ 8)).Contains
      ((∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
        density (tableData true) j t * directKernel 0 0 t).re) := by
    have hdot := dotRe_contains (xs := tDensT) (ys := List.replicate 480 CBall.one)
      (zs := flatMap6x80 fun j v => ((gridW v : ℝ) : ℂ) * tableComplexDensity true j (gridT j v))
      (ws := flatMap6x80 fun _ _ => (1 : ℂ))
      (by rw [htdT_len, flatMap6x80_length]) (by rw [List.length_replicate, flatMap6x80_length]) (by rw [htdT_len, List.length_replicate])
      (fun i hi => by have hi480 : i < 480 := (by omega); simpa only [flatMap6x80_getElem _ i hi480] using htdT_c i hi480)
      (fun i hi => by have hi480 : i < 480 := (by rw [List.length_replicate] at hi; exact hi); simpa only [List.getElem_replicate, flatMap6x80_getElem _ i hi480] using CBall.contains_one)
    rw [list_sum_flatMap6x80_zipWith] at hdot
    have herr := fejer80_sum_error (g := fun j t => tableComplexDensity true j t)
      (M := (10 : ℝ) ^ 30) (by positivity)
      (fun j => (tableComplexDensity_diff true j.val).diffContOnCl)
      (fun j t ht => (tableComplexDensity_disk_bound true j.isLt (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le)).trans (by norm_num))
    have hint_eq : (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density (tableData true) j t * directKernel 0 0 t) =
        ∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, tableComplexDensity true j.val t := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro j _
      apply intervalIntegral.integral_congr; intro t _
      dsimp only [directKernel]; rw [tableComplexDensity_real]; simp
    rw [hint_eq]
    apply RBall.contains_widen hdot
    have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, tableComplexDensity true j.val t).re -
        (∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) * tableComplexDensity true j.val (gridT j.val v.val) * 1).re| ≤
        (10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42) := by
      simp only [mul_one, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer80_factor_lt.le (by positivity)))
    calc (scale : ℝ) * _ ≤ (scale : ℝ) * ((10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42)) :=
          mul_le_mul_of_nonneg_left habs scale_pos.le
      _ ≤ ((3 * 10 ^ 8 : ℕ) : ℝ) := by norm_num [scale]
  have htot_eq : tableHJet true 0 0 =
      ((tableData true).C * Pmoment 0 0 +
        (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density (tableData true) j t * directKernel 0 0 t).re) +
      K (tableData false) 0 0 := by
    unfold tableHJet
    apply congrArg (· + K (tableData false) 0 0)
    have hs := directDensity_series (tableData true) 0 0
    unfold cardinalSeries at hs ⊢; linarith
  have htot_c := RBall.contains_add (RBall.contains_add hdirAtom hdirInt) htr0
  rw [← htot_eq] at htot_c
  rw [forceRBall_eq] at horig_ok
  have hdec := of_decide_eq_true horig_ok
  have hgt := RBall.gt_rat htot_c (by norm_num : 0 < 1) (by simpa only [Int.ofNat_one, mul_one] using hdec)
  simpa only [Int.cast_ofNat, Nat.cast_one, div_one] using hgt

private lemma sum_finiteIndex_eq_attach_v5 (ms : List ℕ)
    (hms : ∀ m ∈ ms, 0 < m ∧ m % 12 ∈ residues ∧ m ≤ 100)
    (hval : ms = ([node1, node3, node4] ++ (List.finRange 48).map eNode).map Subtype.val)
    (x : X) :
    (∑ i : FiniteIndex, |x (finiteIndex i)|) =
      (ms.attach.map fun y =>
        let nd : Node := ⟨y.val, (hms y.val y.prop).1, (hms y.val y.prop).2.1⟩
        |x (nd, false)| + |x (nd, true)|).sum := by
  let f : Node → ℝ := fun nd => |x (nd, false)| + |x (nd, true)|
  have h1 : (∑ i : FiniteIndex, |x (finiteIndex i)|) =
      (f node1 + f node3 + f node4) + ∑ k : Fin 48, f (eNode k) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply congrArg₂ (· + ·)
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, finiteIndex, Sum.elim_inl, centralIndex,
        jNode, jDeriv, Matrix.cons_val_zero, Matrix.cons_val_succ, f]; ring
    · apply Finset.sum_congr rfl; intro k _
      rw [Fin.sum_univ_two]; rfl
  have hnodes_eq : (ms.attach.map fun y =>
        (⟨y.val, (hms y.val y.prop).1, (hms y.val y.prop).2.1⟩ : Node)) =
      [node1, node3, node4] ++ (List.finRange 48).map eNode := by
    apply List.ext_getElem
    · have hlen := congrArg List.length hval
      simp only [List.length_map, List.length_attach] at hlen ⊢; exact hlen
    · intro i h1 h2
      apply Subtype.ext
      have hmap : (ms.attach.map fun y => y.val) = ms := by
        rw [List.map_attach_eq_pmap, List.pmap_eq_map]; exact List.map_id' ms
      have hg := congrArg (fun l => l[i]?) (hmap.trans hval)
      rw [List.getElem?_eq_getElem (by simpa [List.length_map] using h1),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact h2)] at hg
      simp only [Option.some.injEq, List.getElem_map] at hg
      simp only [List.getElem_map]; exact hg
  have hrhs : (ms.attach.map fun y =>
        let nd : Node := ⟨y.val, (hms y.val y.prop).1, (hms y.val y.prop).2.1⟩
        |x (nd, false)| + |x (nd, true)|) =
      (ms.attach.map fun y =>
        (⟨y.val, (hms y.val y.prop).1, (hms y.val y.prop).2.1⟩ : Node)).map f := by
    rw [List.map_map]; apply List.map_congr_left; intro y _; rfl
  rw [hrhs, hnodes_eq, h1, Fin.sum_univ_def, List.map_append, List.sum_append]
  have hpre : ([node1, node3, node4].map f).sum = f node1 + f node3 + f node4 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [hpre, List.map_map]
  apply congrArg ((f node1 + f node3 + f node4) + ·)
  apply congrArg List.sum; apply List.map_congr_left; intro k _; rfl

private lemma atomExpZBase_len_v5 : atomExpZBase.length = 7 := by simp [atomExpZBase]

private lemma atomExpZBase_contains_v5 (hatomOk : atomOk = true) :
    ∀ j (hj : j < 7), (atomExpZBase[j]'(by rw [atomExpZBase_len_v5]; exact hj)).Contains
      (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6))) := by
  intro j hj
  have hchk := List.all_eq_true.mp hatomOk j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  simp only [atomExpZBase, List.getElem_map, List.getElem_range]
  exact CBall.contains_expFast (izPiBall_contains (by simpa using RBall.contains_rat j (by norm_num : 0 < 6)) hchk.1) 6 hchk.2

private lemma residuals_lt_of_check_v5 (hqOk : qOk = true) (hatomOk : atomOk = true)
    {expZs ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ones480 ones7 : List CBall}
    {ms : List ℕ}
    (haez_len : aez.length = 7)
    (haez_c : ∀ j (hj : j < 7), (aez[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6))))
    (haez2_def : aez2 = List.zipWith CBall.mul aez aez)
    (haez3_def : aez3 = List.zipWith CBall.mul aez2 aez)
    (hones480_len : ones480.length = 480) (hones7_len : ones7.length = 7)
    (hones480_c : ∀ i (hi : i < 480), (ones480[i]'(by omega)).Contains (1 : ℂ))
    (hones7_c : ∀ j (hj : j < 7), (ones7[j]'(by omega)).Contains (1 : ℂ))
    (hms_ord : List.Pairwise (· ≤ ·) (0 :: ms))
    (hms_props : ∀ m ∈ ms, 0 < m ∧ m % 12 ∈ residues ∧ m ≤ 100)
    (hms_val : ms = ([node1, node3, node4] ++ (List.finRange 48).map eNode).map Subtype.val)
    (hez_len : expZs.length = 480) (hez2_len : ez2.length = 480) (hez3_len : ez3.length = 480)
    (htLF_len : tLamF.length = 480) (htLT_len : tLamT.length = 480)
    (htIF_len : tIzF.length = 480) (htIT_len : tIzT.length = 480)
    (hez_cont : ∀ i (hi : i < 480), (expZs[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))))
    (hez2_cont : ∀ i (hi : i < 480), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 2))
    (hez3_cont : ∀ i (hi : i < 480), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 3))
    (htLF_c : ∀ i (hi : i < 480), (tLamF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))))
    (htLT_c : ∀ i (hi : i < 480), (tLamT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))))
    (htIF_c : ∀ i (hi : i < 480), (tIzF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))))
    (htIT_c : ∀ i (hi : i < 480), (tIzT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))))
    (hres_chk : checkResGoV5 invQ6List D6List atomTrBase0 atomTrBase1 expZs ez2 ez3 aez aez2 aez3 tLamF tLamT tIzF tIzT ms 0 ones480 ones7 0 0 = true) :
    ∀ a : Bool, ‖RF (tableResidual a)‖ < (11 : ℝ) / 10 ^ 8 := by
  rw [checkResGoV5_eq] at hres_chk
  have haez2_len : aez2.length = 7 := by simp [haez2_def, haez_len]
  have haez3_len : aez3.length = 7 := by simp [haez3_def, haez2_len, haez_len]
  have haez2_c : ∀ j (hj : j < 7), (aez2[j]'(by omega)).Contains
      (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 2) := by
    intro j hj; simp only [haez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (haez_c j hj) (haez_c j hj)
  have haez3_c : ∀ j (hj : j < 7), (aez3[j]'(by omega)).Contains
      (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 3) := by
    intro j hj; simp only [haez3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (haez2_c j hj) (haez_c j hj)
  have hgo := checkResGo_sound hqOk hatomOk hez_len hez2_len hez3_len
    haez_len haez2_len haez3_len htLF_len htLT_len htIF_len htIT_len
    hez_cont hez2_cont hez3_cont haez_c haez2_c haez3_c htLF_c htLT_c htIF_c htIT_c
    ms 0 ones480 ones7 0 0 0 0 hms_ord hms_props hones480_len hones7_len
    (fun i hi => by simpa only [pow_zero] using hones480_c i hi)
    (fun j hj => by simpa only [pow_zero] using hones7_c j hj)
    (by simp) (by simp) hres_chk
  rw [zero_add, zero_add] at hgo
  intro a; rw [l1Finite_norm]; simp only [RF, finiteRestriction_apply]
  cases a
  · rw [sum_finiteIndex_eq_attach_v5 ms hms_props hms_val (tableResidual false)]; exact hgo.1
  · rw [sum_finiteIndex_eq_attach_v5 ms hms_props hms_val (tableResidual true)]; exact hgo.2

-- =========================================================================
-- 7. Soundness theorems for checkResV5, checkDUV5, checkLmatV5
-- =========================================================================

lemma checkResV5_sound (hpre : checkPreFast = true) (hres : checkResV5 = true) :
    (3 : ℝ) < tableHJet true 0 0 ∧ (∀ a : Bool, ‖RF (tableResidual a)‖ < (11 : ℝ) / 10 ^ 8) := by
  unfold checkPreFast at hpre; simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨hgridOk, hexp0Ok⟩, hatomOk⟩, hqOk⟩ := hpre
  unfold checkResV5 at hres
  have ⟨ph12, hph12_def, hf1⟩ := of_force_ex fCL_eq hres; clear hres
  have ⟨invQ6, hinvQ6_def, hf2⟩ := of_force_ex fRL_eq hf1; clear hf1
  have ⟨D6, hD6_def, hf3⟩ := of_force_ex fRL_eq hf2; clear hf2
  have ⟨aTr0, haTr0_def, hf4⟩ := of_force_ex fCL_eq hf3; clear hf3
  have ⟨aTr1, haTr1_def, hf5⟩ := of_force_ex fCL_eq hf4; clear hf4
  have ⟨uC6, huC6_def, hf6⟩ := of_force_ex fCLL_eq hf5; clear hf5
  have ⟨uL6, huL6_def, hf7⟩ := of_force_ex fCLL_eq hf6; clear hf6
  have ⟨vC6, hvC6_def, hf8⟩ := of_force_ex fCLL_eq hf7; clear hf7
  have ⟨nodes, hnodes_def, hf9⟩ := of_force_ex fRL_eq hf8; clear hf8
  have ⟨weights, hweights_def, hf10⟩ := of_force_ex fRL_eq hf9; clear hf9
  have ⟨ts, hts_def, hf11⟩ := of_force_ex fRL_eq hf10; clear hf10
  have ⟨lams, hlams_def, hf12⟩ := of_force_ex fCL_eq hf11; clear hf11
  have ⟨izPis, hizPis_def, hf13⟩ := of_force_ex fCL_eq hf12; clear hf12
  have ⟨expNeg0, hexpNeg0_def, hf14⟩ := of_force_ex fCL_eq hf13; clear hf13
  have ⟨expZs, hexpZs_def, hf15⟩ := of_force_ex fCL_eq hf14; clear hf14
  have ⟨ez2, hez2_def, hf16⟩ := of_force_ex fCL_eq hf15; clear hf15
  have ⟨ez3, hez3_def, hf17⟩ := of_force_ex fCL_eq hf16; clear hf16
  have ⟨lamIz, hlamIz_def, hf18⟩ := of_force_ex fCL_eq hf17; clear hf17
  have ⟨puC6, hpuC6_def, hf19⟩ := of_force_ex fCLL_eq hf18; clear hf18
  have ⟨puL6, hpuL6_def, hf20⟩ := of_force_ex fCLL_eq hf19; clear hf19
  have ⟨pvC6, hpvC6_def, hf21⟩ := of_force_ex fCLL_eq hf20; clear hf20
  have ⟨baseSums, hbaseSums_def, hf22⟩ := of_force_ex f4CL_eq hf21; clear hf21
  have ⟨densPairs, hdensPairs_def, hf23⟩ := of_force_ex fCPL_eq hf22; clear hf22
  have ⟨tDensF, htDensF_def, hf24⟩ := of_force_ex fCL_eq hf23; clear hf23
  have ⟨tDensT, htDensT_def, hf25⟩ := of_force_ex fCL_eq hf24; clear hf24
  have ⟨tLamF, htLamF_def, hf26⟩ := of_force_ex fCL_eq hf25; clear hf25
  have ⟨tLamT, htLamT_def, hf27⟩ := of_force_ex fCL_eq hf26; clear hf26
  have ⟨tIzF, htIzF_def, hf28⟩ := of_force_ex fCL_eq hf27; clear hf27
  have ⟨tIzT, htIzT_def, hf29⟩ := of_force_ex fCL_eq hf28; clear hf28
  rw [Bool.and_eq_true] at hf29; obtain ⟨horig_ok, hf30⟩ := hf29
  have ⟨aez, haez_def, hf31⟩ := of_force_ex fCL_eq hf30; clear hf30
  have ⟨aez2, haez2_def, hf32⟩ := of_force_ex fCL_eq hf31; clear hf31
  have ⟨aez3, haez3_def, hres_chk⟩ := of_force_ex fCL_eq hf32; clear hf32
  subst hinvQ6_def hD6_def haTr0_def haTr1_def huC6_def huL6_def hvC6_def
  have hts_eq : ts = flatMap6x80 gridTBall := by rw [hts_def, hnodes_def]; exact ts_flatMap_eq
  have hts_len : ts.length = 480 := by rw [hts_eq, flatMap6x80_length]
  have hlam_len : lams.length = 480 := by rw [hlams_def, List.length_map, hts_len]
  have hiz_len : izPis.length = 480 := by rw [hizPis_def, List.length_map, hts_len]
  have hez_len : expZs.length = 480 := by rw [hexpZs_def, List.length_map, hiz_len]
  have hez2_len : ez2.length = 480 := by simp [hez2_def, hez_len]
  have hez3_len : ez3.length = 480 := by simp [hez3_def, hez2_len, hez_len]
  have hlamIz_len : lamIz.length = 480 := by simp [hlamIz_def, hlam_len, hiz_len]
  have hlam_cont : ∀ i (hi : i < 480), (lams[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hlams_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact lamGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hiz_cont : ∀ i (hi : i < 480), (izPis[i]'(by omega)).Contains (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact izPiGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hlamIz_cont : ∀ i (hi : i < 480), (lamIz[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hlamIz_def, List.getElem_zipWith]; exact CBall.contains_mul (hlam_cont i hi) (hiz_cont i hi)
  have hez_cont : ∀ i (hi : i < 480), (expZs[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hexpZs_def, hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact expFast6Opt_grid_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hez2_cont : ∀ i (hi : i < 480), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 2) := by
    intro i hi; simp only [hez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hez_cont i hi) (hez_cont i hi)
  have hez3_cont : ∀ i (hi : i < 480), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 3) := by
    intro i hi; simp only [hez3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hez2_cont i hi) (hez_cont i hi)
  have hexpNeg0_eq : expNeg0 = (List.range 80).map fun v => ((itPiBall (gridTBall 0 v)).neg).expFast 2 := by
    rw [hexpNeg0_def, hts_eq, flatMap6x80_take80, List.map_map]; rfl
  have hbase_eq : baseSums = (List.range 80).map fun v => baseResSums5 (((itPiBall (gridTBall 0 v)).neg).expFast 2) := by
    rw [hbaseSums_def, hexpNeg0_eq, List.map_map]; rfl
  have hph12_get : ∀ m, m < 12 → ph12.getD m CBall.one = phase12Ball m := by
    intro m hm; rw [hph12_def, List.getD_eq_getElem _ _ (by simp; exact hm)]; simp
  have hres_lt12 : ∀ k (hk : k < 6), residueList[k]'(by simp [residueList]; exact hk) < 12 := by
    intro k hk; interval_cases k <;> simp [residueList]
  have hdp_eq : densPairs = flatMap6x80 (fun j v =>
      let uCj := puC6.getD j []; let uLj := puL6.getD j []; let vCj := pvC6.getD j []
      let u0C := uCj.getD 0 CBall.zero; let u0L := uLj.getD 0 CBall.zero; let v0C := vCj.getD 0 CBall.zero
      pieceDensAtV5 uCj uLj vCj (u0C.add (v0C.scaleRat 11 25)) u0L (v0C.scaleRat (-46) 125)
        (gridTBall j v) (gridWBall v) (baseResSums5 (((itPiBall (gridTBall 0 v)).neg).expFast 2))) := by
    rw [hdensPairs_def]; unfold flatMap6x80
    exact list_flatMap_congr fun j hj => by
      have hj6 : j < 6 := List.mem_range.mp hj
      have htsJ : (ts.drop (80 * j)).take 80 = (List.range 80).map fun v => gridTBall j v := by
        rw [hts_eq]; exact flatMap6x80_drop_take gridTBall hj6
      dsimp only
      rw [htsJ, hweights_def, hbase_eq]
      apply List.ext_getElem (by simp)
      intro v hv1 hv2; simp [List.getElem_zipWith, List.getElem_zip, List.getElem_map]
  have hdp_len : densPairs.length = 480 := by rw [hdp_eq, flatMap6x80_length]
  have htdF_len : tDensF.length = 480 := by rw [htDensF_def, List.length_map, hdp_len]
  have htdT_len : tDensT.length = 480 := by rw [htDensT_def, List.length_map, hdp_len]
  have htd_cont : ∀ i (hi : i < 480),
      (tDensF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80))) ∧
      (tDensT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80))) := by
    intro i hi
    set j := i / 80; set v := i % 80
    have hj : j < 6 := by omega
    have hv : v < 80 := Nat.mod_lt _ (by omega)
    have hpuC_j : puC6.getD j [] = List.zipWith (fun r uc => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul uc) residueList (uConst6x6.getD j []) := by
      rw [hpuC6_def, List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have hpuL_j : puL6.getD j [] = List.zipWith (fun r ul => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul ul) residueList (uLin6x6.getD j []) := by
      rw [hpuL6_def, List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have hpvC_j : pvC6.getD j [] = List.zipWith (fun r vc => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul vc) residueList (vConst6x6.getD j []) := by
      rw [hpvC6_def, List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have huC6_j : uConst6x6.getD j [] = residueList.map fun r => uConstBall r j := by
      unfold uConst6x6; rw [List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have huL6_j : uLin6x6.getD j [] = residueList.map fun r => uLinBall r j := by
      unfold uLin6x6; rw [List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have hvC6_j : vConst6x6.getD j [] = residueList.map fun r => vConstBall r j := by
      unfold vConst6x6; rw [List.getD_eq_getElem _ _ (by simp; exact hj)]; simp
    have hlen_uC : (puC6.getD j []).length = 6 := by rw [hpuC_j, huC6_j]; simp [residueList]
    have hlen_uL : (puL6.getD j []).length = 6 := by rw [hpuL_j, huL6_j]; simp [residueList]
    have hlen_vC : (pvC6.getD j []).length = 6 := by rw [hpvC_j, hvC6_j]; simp [residueList]
    have huC_c : ∀ k (hk : k < 6), let r := residueList[k]'(by simp [residueList]; exact hk)
        ((puC6.getD j [])[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
          (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))) := by
      intro k hk; simp only [hpuC_j, huC6_j, List.getElem_zipWith, List.getElem_map]
      rw [hph12_get _ (Nat.mod_lt _ (by omega))]
      have hrm : residueList[k]'(by simp [residueList]; exact hk) % 12 = residueList[k]'(by simp [residueList]; exact hk) :=
        Nat.mod_eq_of_lt (hres_lt12 k hk)
      have huc := uConstBall_contains (residueList[k]'(by simp [residueList]; exact hk)) j
      rw [hrm] at huc
      exact CBall.contains_mul (phase12_neg_mul_contains j _) huc
    have huL_c : ∀ k (hk : k < 6), let r := residueList[k]'(by simp [residueList]; exact hk)
        ((puL6.getD j [])[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
          (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))) := by
      intro k hk; simp only [hpuL_j, huL6_j, List.getElem_zipWith, List.getElem_map]
      rw [hph12_get _ (Nat.mod_lt _ (by omega))]
      have hrm : residueList[k]'(by simp [residueList]; exact hk) % 12 = residueList[k]'(by simp [residueList]; exact hk) :=
        Nat.mod_eq_of_lt (hres_lt12 k hk)
      have hul := uLinBall_contains (residueList[k]'(by simp [residueList]; exact hk)) j
      rw [hrm] at hul
      exact CBall.contains_mul (phase12_neg_mul_contains j _) hul
    have hvC_c : ∀ k (hk : k < 6), let r := residueList[k]'(by simp [residueList]; exact hk)
        ((pvC6.getD j [])[k]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * ((j * r : ℕ) : ℝ) / 6) *
          (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * r))) := by
      intro k hk; simp only [hpvC_j, hvC6_j, List.getElem_zipWith, List.getElem_map]
      rw [hph12_get _ (Nat.mod_lt _ (by omega))]
      have hrm : residueList[k]'(by simp [residueList]; exact hk) % 12 = residueList[k]'(by simp [residueList]; exact hk) :=
        Nat.mod_eq_of_lt (hres_lt12 k hk)
      have hvc := vConstBall_contains (residueList[k]'(by simp [residueList]; exact hk)) j
      rw [hrm] at hvc
      exact CBall.contains_mul (phase12_neg_mul_contains j _) hvc
    have hi0uC : ((puC6.getD j []).getD 0 CBall.zero).Contains (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [residueList] using huC_c 0 (by omega)
    have hi0uL : ((puL6.getD j []).getD 0 CBall.zero).Contains (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [residueList] using huL_c 0 (by omega)
    have hi0vC : ((pvC6.getD j []).getD 0 CBall.zero).Contains (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [residueList] using hvC_c 0 (by omega)
    have hiF0 : (((puC6.getD j []).getD 0 CBall.zero).add (((pvC6.getD j []).getD 0 CBall.zero).scaleRat 11 25)).Contains
        ((-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l) +
          (11 / 25 : ℂ) * (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l)) := by
      have hsc := CBall.contains_scaleRat hi0vC 11 (by norm_num : 0 < 25)
      convert CBall.contains_add hi0uC hsc using 1; push_cast; ring
    have hiT0 : (((pvC6.getD j []).getD 0 CBall.zero).scaleRat (-46) 125).Contains
        ((-46 / 125 : ℂ) * (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l)) := by
      have hsc := CBall.contains_scaleRat hi0vC (-46) (by norm_num : 0 < 125)
      convert hsc using 1; push_cast; ring
    simp only [htDensF_def, htDensT_def, List.getElem_map, hdp_eq, flatMap6x80_getElem _ i hi]
    exact pieceDensAtV5_contains hj hlen_uC hlen_uL hlen_vC huC_c huL_c hvC_c hiF0 hi0uL hiT0
      (gridTBall_contains j v) (gridWBall_contains v) (expNeg0_grid_contains hexp0Ok hv)
  have htLF_len : tLamF.length = 480 := by simp [htLamF_def, htdF_len, hlam_len]
  have htLT_len : tLamT.length = 480 := by simp [htLamT_def, htdT_len, hlam_len]
  have htIF_len : tIzF.length = 480 := by simp [htIzF_def, htdF_len, hlamIz_len]
  have htIT_len : tIzT.length = 480 := by simp [htIzT_def, htdT_len, hlamIz_len]
  have htLF_c : ∀ i (hi : i < 480), (tLamF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [htLamF_def, List.getElem_zipWith]; exact CBall.contains_mul (htd_cont i hi).1 (hlam_cont i hi)
  have htLT_c : ∀ i (hi : i < 480), (tLamT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [htLamT_def, List.getElem_zipWith]; exact CBall.contains_mul (htd_cont i hi).2 (hlam_cont i hi)
  have htIF_c : ∀ i (hi : i < 480), (tIzF[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity false (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [htIzF_def, List.getElem_zipWith]; convert CBall.contains_mul (htd_cont i hi).1 (hlamIz_cont i hi) using 1; ring
  have htIT_c : ∀ i (hi : i < 480), (tIzT[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * tableComplexDensity true (i / 80) (gridT (i / 80) (i % 80)) * lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [htIzT_def, List.getElem_zipWith]; convert CBall.contains_mul (htd_cont i hi).2 (hlamIz_cont i hi) using 1; ring
  refine ⟨origin_gt_three_of_check_v5 hatomOk htdT_len htLF_len (fun i hi => (htd_cont i hi).2) htLF_c horig_ok, ?_⟩
  exact residuals_lt_of_check_v5 hqOk hatomOk
    (by rw [haez_def]; exact atomExpZBase_len_v5)
    (fun j hj => by simp only [haez_def]; exact atomExpZBase_contains_v5 hatomOk j hj)
    haez2_def haez3_def List.length_replicate List.length_replicate
    (fun i hi => by simp only [List.getElem_replicate]; exact CBall.contains_one)
    (fun j hj => by simp only [List.getElem_replicate]; exact CBall.contains_one)
    tableNodeList_sorted tableNodeList_props tableNodeList_val_eq
    hez_len hez2_len hez3_len htLF_len htLT_len htIF_len htIT_len
    hez_cont hez2_cont hez3_cont htLF_c htLT_c htIF_c htIT_c hres_chk


end OAI.SharpPlanar.OpFast


namespace OAI.SharpPlanar.R1Bridge
open scoped BigOperators
open MeasureTheory Complex Real Finset OAI.SharpPlanar OAI.SharpPlanar.Numerical

lemma contactList_apply' (n : Node) (d : Bool) :
    contactList (n, d) = if n.val = 1 ∧ d = true then 1 else 0 := by
  classical
  unfold contactList columnVector
  rw [lp.single_apply]
  by_cases hn : n.val = 1
  · have he : n = firstNode := Subtype.ext hn
    subst n; cases d <;> simp [firstNode]
  · have he : n ≠ firstNode := fun hh => hn (congrArg Subtype.val hh)
    simp [hn, he]

lemma Pcoeff_eq_pList :
    Pcoeff = (fun l : ℕ => ([5, -1 + 2 * Complex.I * ↑(√3 / 2), 1 + 2 * Complex.I * ↑(√3 / 2),
      -2, -1 / 2 + Complex.I * ↑(√3 / 2), -1 - 2 * Complex.I * ↑(√3 / 2), 1] : List ℂ).getD l 0) := by
  funext l
  rcases l with _ | _ | _ | _ | _ | _ | _ | l <;> (simp [Pcoeff, b]; try ring)

lemma Q_eq_qList (n : Node) :
    Q n.val = Real.pi ^ 2 / 3 *
      ([1, 4 - 4 * (√3 / 2), 0, 4 - 4 * (√3 / 2), 1, 0, 0, 4 + 4 * (√3 / 2), 0, 4 + 4 * (√3 / 2)] : List ℝ).getD (n.val % 12) 0 := by
  have hr := n.prop.2
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [← Q_mod]
  rcases hr with h | h | h | h | h | h <;> rw [h]
  · rw [Q_0]; simp
  · rw [Q_1]; simp [b]; ring
  · rw [Q_3]; simp [b]; ring
  · rw [Q_4]; simp
  · rw [Q_7]; simp [b]; ring
  · rw [Q_9]; simp [b]; ring

lemma D_eq_dList (n : Node) :
    D n.val = Real.pi / 18 *
      ([-14 * (√3 / 2), 3 + 2 * (√3 / 2), 0, -3 - 2 * (√3 / 2), 14 * (√3 / 2), 0, 0, 2 * (√3 / 2) - 3, 0, 3 - 2 * (√3 / 2)] : List ℝ).getD (n.val % 12) 0 := by
  have hr := n.prop.2
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [← D_mod]
  rcases hr with h | h | h | h | h | h <;> rw [h]
  · rw [D_0]; simp [b]; ring
  · rw [D_1]; simp [b]; ring
  · rw [D_3]; simp [b]; ring
  · rw [D_4]; simp [b]; ring
  · rw [D_7]; simp [b]; ring
  · rw [D_9]; simp [b]; ring

noncomputable def fromX (x : X) (n : ℕ) : ℝ × ℝ :=
  if h : 0 < n ∧ n % 12 ∈ residues then (x (⟨n, h⟩, false), x (⟨n, h⟩, true)) else (0, 0)

lemma fromX_summable (x : X) : Summable (fun n : ℕ => |(fromX x n).1| + |(fromX x n).2|) := by
  have h1 : Summable (fun n : Node => |(fromX x n.val).1| + |(fromX x n.val).2|) := by
    convert X_summable_pairs x using 1
    funext n; simp only [fromX, dif_pos n.prop]
  have hsub := (summable_subtype_iff_indicator (s := {n : ℕ | 0 < n ∧ n % 12 ∈ residues})
    (f := fun n => |(fromX x n).1| + |(fromX x n).2|)).mp h1
  convert hsub using 1
  funext n; unfold Set.indicator fromX
  by_cases h : 0 < n ∧ n % 12 ∈ residues <;> simp [h]

lemma cardinal_eq_F (C c₀ d₀ : ℝ) (x : X) (s : ℝ) :
    cardinal ⟨C, c₀, d₀, x⟩ s =
      ((C : ℂ) * (Pcoeff 0 * Complex.exp (Complex.I * Real.pi * ((0 : ℝ) : ℂ) * s) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * Complex.exp (Complex.I * Real.pi * (((j : ℝ) / 6 : ℝ) : ℂ) * s)) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, x⟩ j t * Complex.exp (Complex.I * Real.pi * t * s)).re := by
  rw [cardinal_eq_cardinalSeries]
  have hds := directDensity_series ⟨C, c₀, d₀, x⟩ 0 s
  have hcs : cardinalSeries ⟨C, c₀, d₀, x⟩ 0 s =
      C * Pmoment 0 s + (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
        density ⟨C, c₀, d₀, x⟩ j t * directKernel 0 s t).re := by
    rw [hds]; unfold cardinalSeries; ring
  rw [hcs, Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pmoment, pow_zero, mul_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro j _
  apply intervalIntegral.integral_congr; intro t _
  dsimp only [directKernel]; simp only [pow_zero, one_mul]

lemma K_zero_eq_F (C c₀ d₀ : ℝ) (x : X) (s : ℝ) :
    K ⟨C, c₀, d₀, x⟩ 0 s =
      ((C : ℂ) * (Pcoeff 0 * (lambda 0 * Complex.exp (Complex.I * Real.pi * z 0 * s)) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * (lambda ((j : ℝ) / 6) * Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * s))) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, x⟩ j t * (lambda t * Complex.exp (Complex.I * Real.pi * z t * s))).re := by
  unfold K kernelMoment; simp only [pow_zero, mul_one]

lemma km_eq_R1 (s t : ℝ) :
    (Complex.I / ((↑(√3 / 2) : ℂ) * ((t : ℂ) + Complex.I * (2 / 5 : ℂ)))) *
      Complex.exp (Complex.I * ↑Real.pi * (-(4 / 3 : ℂ) / ((t : ℂ) + Complex.I * (2 / 5 : ℂ)) - Complex.I * (2 / 5 : ℂ)) * ↑s) =
    lambda t * Complex.exp (Complex.I * ↑Real.pi * z t * ↑s) := by
  simp only [lambda, z, b, h, B]; push_cast; rfl

noncomputable def candData (x1 x2 : X) (a : Bool) : CardinalData :=
  if a then fixed₂ x2 else fixed₁ x1

noncomputable def candH (x1 x2 : X) (a : Bool) (s : ℝ) : ℝ :=
  cardinal (candData x1 x2 a) s + K (candData x1 x2 (!a)) 0 s

noncomputable def candRes (x1 x2 : X) (a : Bool) : X :=
  if a then x2 - S x1 - g₂ else x1 - S x2 - g₁

lemma candH_hasDerivAt (x1 x2 : X) (a : Bool) (s : ℝ) :
    HasDerivAt (candH x1 x2 a) (cardinalSeries (candData x1 x2 a) 1 s + K (candData x1 x2 (!a)) 1 s) s :=
  (cardinal_hasDerivAt _ s).add (K_hasDerivAt _ 0 s)

lemma candRes_apply (x1 x2 : X) (a : Bool) (n : Node) (d : Bool) :
    candRes x1 x2 a (n, d) =
      (if a then x2 else x1) (n, d) - transformedJets (candData x1 x2 (!a)) (n, d) +
      (if a = false ∧ n.val = 1 ∧ d = true then 1 else 0) := by
  cases a
  · have ht := transformedJets_fixed₂ x2 (n, d)
    change x1 (n, d) - S x2 (n, d) - (transformedJets (fixed₂ 0) (n, d) - contactList (n, d)) = _
    rw [contactList_apply']
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, candData, ite_true, true_and]
    rw [ht]; ring
  · have ht := transformedJets_fixed₁ x1 (n, d)
    change x2 (n, d) - S x1 (n, d) - transformedJets (fixed₁ 0) (n, d) = _
    simp only [ite_true, Bool.not_true, candData, Bool.true_eq_false, Bool.false_eq_true, false_and, ite_false, add_zero]
    rw [ht]; ring

lemma candRes_eq_jets (x1 x2 : X) (a : Bool) (n : Node) :
    candRes x1 x2 a (n, false) = candH x1 x2 a n.val / Q n.val ∧
    candRes x1 x2 a (n, true) =
      (deriv (candH x1 x2 a) n.val - D n.val * candH x1 x2 a n.val) / Q n.val +
      (if (!a) && n.val == 1 then 1 else 0) := by
  have hq := (Q_pos n.val).ne'
  have hv := (cardinal_jets (candData x1 x2 a) n).1
  have hj := (cardinal_jets (candData x1 x2 a) n).2
  rw [(cardinal_hasDerivAt _ _).deriv] at hj
  have hcx : (candData x1 x2 a).x = if a then x2 else x1 := by cases a <;> rfl
  rw [hcx] at hv hj
  have hH0 : candH x1 x2 a n.val = Q n.val * (if a then x2 else x1) (n, false) + K (candData x1 x2 (!a)) 0 n.val := by
    unfold candH; rw [hv]
  have hH1 : deriv (candH x1 x2 a) n.val =
      Q n.val * ((if a then x2 else x1) (n, true) + D n.val * (if a then x2 else x1) (n, false)) +
      K (candData x1 x2 (!a)) 1 n.val := by
    rw [(candH_hasDerivAt x1 x2 a n.val).deriv, hj]
  refine ⟨?_, ?_⟩
  · rw [candRes_apply]
    simp only [transformedJets, Bool.false_eq_true, ite_false, and_false, add_zero, hH0]
    field_simp; ring
  · rw [candRes_apply]
    simp only [transformedJets, ite_true, and_true, hH0, hH1]
    have hif : (if a = false ∧ n.val = 1 then (1 : ℝ) else 0) = (if (!a) && n.val == 1 then 1 else 0) := by
      cases a <;> by_cases h1 : n.val = 1 <;> simp [h1]
    rw [hif]; field_simp; ring

lemma RF_norm_eq_tsum (r : X) :
    ‖RF r‖ = ∑' n : Node, if n.val ≤ 100 then |r (n, false)| + |r (n, true)| else 0 := by
  rw [← finiteEmbedding_norm finiteIndex finiteIndex_injective (RF r), X_norm]
  apply tsum_congr; intro n
  simp only [RF, finiteProjection_apply, finiteIndex_range]
  by_cases h : n.val ≤ 100 <;> simp [h]

lemma RF_candRes_norm_eq (x1 x2 : X) (a : Bool) :
    ‖RF (candRes x1 x2 a)‖ =
      ∑' n : Node, if n.val ≤ 100 then
        |candH x1 x2 a n.val / Q n.val| +
        |(deriv (candH x1 x2 a) n.val - D n.val * candH x1 x2 a n.val) / Q n.val +
          (if (!a) && n.val == 1 then 1 else 0)|
      else 0 := by
  rw [RF_norm_eq_tsum]
  apply tsum_congr; intro n
  by_cases h : n.val ≤ 100
  · simp only [h, ite_true, (candRes_eq_jets x1 x2 a n).1, (candRes_eq_jets x1 x2 a n).2]
  · simp only [h, ite_false]

lemma candH_false_eq_G1 (x1 x2 : X) (f g : ℕ → ℝ × ℝ)
    (hf : ∀ n : Node, f n.val = (x1 (n, false), x1 (n, true)))
    (hg : ∀ n : Node, g n.val = (x2 (n, false), x2 (n, true))) :
    candH x1 x2 false =
      (let b := √3 / 2
       let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
       let N := {n : ℕ // 0 < n ∧ n % 12 ∈ R}
       let E := Complex.exp
       let P (l : ℕ) : ℂ := [5, -1 + 2 * I * b, 1 + 2 * I * b, -2, -1 / 2 + I * b, -1 - 2 * I * b, 1].getD l 0
       let u (n j : ℕ) (t : ℝ) : ℂ := -2 * (π : ℂ) ^ 2 * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, ((l : ℂ) / 6 - t) * P l * E (I * π * (l : ℂ) / 6 * n)
       let v (n j : ℕ) (t : ℝ) : ℂ := 2 * I * π * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, P l * E (I * π * (l : ℂ) / 6 * n)
       let D (c d : ℝ) (x : ℕ → ℝ × ℝ) j t := (c : ℂ) * u 0 j t + (d : ℂ) * v 0 j t + ∑' n : N, (((x n.1).1 : ℂ) * u n.1 j t + ((x n.1).2 : ℂ) * v n.1 j t)
       let F (C c d : ℝ) (g : ℝ → ℂ) x := ((C : ℂ) * (P 0 * g 0 + ∑ j ∈ Icc 1 6, 2 * P j * g ((j : ℝ) / 6)) + ∑ j ∈ range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, D c d x j t * g t).re
       let k (s t : ℝ) := (I / ((b : ℂ) * ((t : ℂ) + I * (2 / 5 : ℂ)))) * E (I * π * (-(4 / 3 : ℂ) / ((t : ℂ) + I * (2 / 5 : ℂ)) - I * (2 / 5 : ℂ)) * s)
       let e (s t : ℝ) := E (I * π * t * s)
       fun s => F (-13 / 1000) 1 (11 / 25) (e s) f + F (17 / 1000) 0 (-46 / 125) (k s) g) := by
  funext s
  have hd1 : ∀ j t, density ⟨-13 / 1000, 1, 11 / 25, x1⟩ j t =
      ((1 : ℝ) : ℂ) * u 0 j t + ((11 / 25 : ℝ) : ℂ) * v 0 j t +
      ∑' n : Node, (((f n.val).1 : ℂ) * u n.val j t + ((f n.val).2 : ℂ) * v n.val j t) := by
    intro j t; unfold density; congr 1; apply tsum_congr; intro n; rw [hf n]
  have hd2 : ∀ j t, density ⟨17 / 1000, 0, -46 / 125, x2⟩ j t =
      ((0 : ℝ) : ℂ) * u 0 j t + ((-46 / 125 : ℝ) : ℂ) * v 0 j t +
      ∑' n : Node, (((g n.val).1 : ℂ) * u n.val j t + ((g n.val).2 : ℂ) * v n.val j t) := by
    intro j t; unfold density; congr 1; apply tsum_congr; intro n; rw [hg n]
  simp only [candH, candData, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, fixed₁, fixed₂]
  rw [cardinal_eq_F, K_zero_eq_F]
  simp_rw [hd1, hd2]
  dsimp only [u, v]
  simp_rw [Pcoeff_eq_pList, ← km_eq_R1]
  rfl

lemma candH_true_eq_G2 (x1 x2 : X) (f g : ℕ → ℝ × ℝ)
    (hf : ∀ n : Node, f n.val = (x1 (n, false), x1 (n, true)))
    (hg : ∀ n : Node, g n.val = (x2 (n, false), x2 (n, true))) :
    candH x1 x2 true =
      (let b := √3 / 2
       let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
       let N := {n : ℕ // 0 < n ∧ n % 12 ∈ R}
       let E := Complex.exp
       let P (l : ℕ) : ℂ := [5, -1 + 2 * I * b, 1 + 2 * I * b, -2, -1 / 2 + I * b, -1 - 2 * I * b, 1].getD l 0
       let u (n j : ℕ) (t : ℝ) : ℂ := -2 * (π : ℂ) ^ 2 * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, ((l : ℂ) / 6 - t) * P l * E (I * π * (l : ℂ) / 6 * n)
       let v (n j : ℕ) (t : ℝ) : ℂ := 2 * I * π * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, P l * E (I * π * (l : ℂ) / 6 * n)
       let D (c d : ℝ) (x : ℕ → ℝ × ℝ) j t := (c : ℂ) * u 0 j t + (d : ℂ) * v 0 j t + ∑' n : N, (((x n.1).1 : ℂ) * u n.1 j t + ((x n.1).2 : ℂ) * v n.1 j t)
       let F (C c d : ℝ) (g : ℝ → ℂ) x := ((C : ℂ) * (P 0 * g 0 + ∑ j ∈ Icc 1 6, 2 * P j * g ((j : ℝ) / 6)) + ∑ j ∈ range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, D c d x j t * g t).re
       let k (s t : ℝ) := (I / ((b : ℂ) * ((t : ℂ) + I * (2 / 5 : ℂ)))) * E (I * π * (-(4 / 3 : ℂ) / ((t : ℂ) + I * (2 / 5 : ℂ)) - I * (2 / 5 : ℂ)) * s)
       let e (s t : ℝ) := E (I * π * t * s)
       fun s => F (17 / 1000) 0 (-46 / 125) (e s) g + F (-13 / 1000) 1 (11 / 25) (k s) f) := by
  funext s
  have hd1 : ∀ j t, density ⟨-13 / 1000, 1, 11 / 25, x1⟩ j t =
      ((1 : ℝ) : ℂ) * u 0 j t + ((11 / 25 : ℝ) : ℂ) * v 0 j t +
      ∑' n : Node, (((f n.val).1 : ℂ) * u n.val j t + ((f n.val).2 : ℂ) * v n.val j t) := by
    intro j t; unfold density; congr 1; apply tsum_congr; intro n; rw [hf n]
  have hd2 : ∀ j t, density ⟨17 / 1000, 0, -46 / 125, x2⟩ j t =
      ((0 : ℝ) : ℂ) * u 0 j t + ((-46 / 125 : ℝ) : ℂ) * v 0 j t +
      ∑' n : Node, (((g n.val).1 : ℂ) * u n.val j t + ((g n.val).2 : ℂ) * v n.val j t) := by
    intro j t; unfold density; congr 1; apply tsum_congr; intro n; rw [hg n]
  simp only [candH, candData, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, fixed₁, fixed₂]
  rw [cardinal_eq_F, K_zero_eq_F]
  simp_rw [hd1, hd2]
  dsimp only [u, v]
  simp_rw [Pcoeff_eq_pList, ← km_eq_R1]
  rfl

end OAI.SharpPlanar.R1Bridge



namespace OAI.SharpPlanar.R1Bridge
open scoped BigOperators
open OAI.SharpPlanar OAI.SharpPlanar.Numerical OAI.SharpPlanar.OpFast

private def approxRawH2 : ℕ → ℤ × ℤ × ℤ × ℤ
  | 1 => (-670689, -6398629, -250018, 4107732)
  | 3 => (93524, 564897, -186216, -65205)
  | 4 => (-64147, 121133, 82883, -327822)
  | 7 => (-1358, -16329, 1980, 21637)
  | 9 => (-2933, -941, 3637, 2146)
  | 12 => (3647, -34847, -6005, 34369)
  | 13 => (3183, 63031, -574, -75237)
  | 15 => (11391, 27050, -11312, -34985)
  | 16 => (-5593, 13405, 5916, -10981)
  | 19 => (55, -1515, -120, 1498)
  | 21 => (-210, -634, 178, 748)
  | 24 => (976, -805, -1038, 106)
  | 25 => (-824, 7004, 1012, -6510)
  | 27 => (612, 4536, -429, -4441)
  | 28 => (-473, -108, 400, 404)
  | 31 => (31, -113, -32, 91)
  | 33 => (-5, -106, 1, 99)
  | 36 => (128, 246, -115, -267)
  | 37 => (-177, 505, 167, -396)
  | 39 => (-22, 472, 32, -402)
  | 40 => (-18, -166, 11, 165)
  | _ => 0

private lemma approxRawH2_large {n : ℕ} (hn : 40 < n) : approxRawH2 n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 41 := ⟨n - 41, by omega⟩; rfl

private lemma table_approx_diff_Q (a : Bool) :
    (∑ n ∈ tableNodes,
      (|tableC a n - (if a then (approxRawH2 n).2.2.1 else (approxRawH2 n).1) / (10 ^ 7 : ℚ)| +
       |tableD a n - (if a then (approxRawH2 n).2.2.2 else (approxRawH2 n).2.1) / (10 ^ 7 : ℚ)|)) <
      (22 : ℚ) / 10 ^ 6 := by
  cases a <;> decide +kernel

lemma table_dist_approx (a : Bool) :
    (∑' n : Node,
      (|(fromX (tableList a) n.val).1 - ((if a then (approxRawH2 n.val).2.2.1 else (approxRawH2 n.val).1) : ℝ) / (10 : ℝ) ^ 7| +
       |(fromX (tableList a) n.val).2 - ((if a then (approxRawH2 n.val).2.2.2 else (approxRawH2 n.val).2.1) : ℝ) / (10 : ℝ) ^ 7|)) <
      (22 : ℝ) / 10 ^ 6 := by
  let S : Finset Node := (tableNodeList.attach.map fun x => (⟨x.val, tableNodeList_mem_node x.val x.prop⟩ : Node)).toFinset
  have hzero : ∀ n ∉ S,
      (|(fromX (tableList a) n.val).1 - ((if a then (approxRawH2 n.val).2.2.1 else (approxRawH2 n.val).1) : ℝ) / (10 : ℝ) ^ 7| +
       |(fromX (tableList a) n.val).2 - ((if a then (approxRawH2 n.val).2.2.2 else (approxRawH2 n.val).2.1) : ℝ) / (10 : ℝ) ^ 7|) = 0 := by
    intro n hn
    have hnot : n.val ∉ tableNodeList := by
      intro hmem; apply hn
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
      exact ⟨⟨n.val, hmem⟩, Subtype.ext rfl⟩
    have hgt : 100 < n.val := by
      by_contra hle
      have hcov : ∀ k : Fin 101, 0 < k.val ∧ k.val % 12 ∈ residues → k.val ∈ tableNodeList := by decide +kernel
      exact hnot (hcov ⟨n.val, by omega⟩ n.prop)
    have ha := approxRawH2_large (by omega : 40 < n.val)
    simp only [fromX, dif_pos n.prop, tableList_apply, tableC_large a hgt, tableD_large a hgt, ha,
      Prod.fst_zero, Prod.snd_zero, Rat.cast_zero, Int.cast_zero, zero_div, sub_zero, abs_zero, add_zero, ite_self]
  rw [tsum_eq_sum hzero]
  have hbij : ∑ n ∈ S,
      (|(fromX (tableList a) n.val).1 - ((if a then (approxRawH2 n.val).2.2.1 else (approxRawH2 n.val).1) : ℝ) / (10 : ℝ) ^ 7| +
       |(fromX (tableList a) n.val).2 - ((if a then (approxRawH2 n.val).2.2.2 else (approxRawH2 n.val).2.1) : ℝ) / (10 : ℝ) ^ 7|) =
      ∑ m ∈ tableNodes,
        (|(tableC a m : ℝ) - ((if a then (approxRawH2 m).2.2.1 else (approxRawH2 m).1) : ℝ) / (10 : ℝ) ^ 7| +
         |(tableD a m : ℝ) - ((if a then (approxRawH2 m).2.2.2 else (approxRawH2 m).2.1) : ℝ) / (10 : ℝ) ^ 7|) := by
    apply Finset.sum_nbij (fun n : Node => n.val)
    · intro n hn
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hn
      rcases hn with ⟨⟨k, hk⟩, hkn⟩
      have : n.val = k := congrArg Subtype.val hkn.symm
      rw [← tableNodeList_eq_finset]; simpa [this] using hk
    · intro n1 _ n2 _ heq; exact Subtype.ext heq
    · intro m hm
      rw [← tableNodeList_eq_finset] at hm
      have hm' : m ∈ tableNodeList := List.mem_toFinset.mp hm
      refine ⟨⟨m, tableNodeList_mem_node m hm'⟩, ?_, rfl⟩
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨⟨m, hm'⟩, List.mem_attach _ _, rfl⟩
    · intro n _; simp only [fromX, dif_pos n.prop, tableList_apply, Bool.false_eq_true, ite_false, ite_true]
  rw [hbij]
  have hq : (((∑ n ∈ tableNodes,
      (|tableC a n - (if a then (approxRawH2 n).2.2.1 else (approxRawH2 n).1) / (10 ^ 7 : ℚ)| +
       |tableD a n - (if a then (approxRawH2 n).2.2.2 else (approxRawH2 n).2.1) / (10 ^ 7 : ℚ)|) : ℚ) : ℝ)) <
      (((22 : ℚ) / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_lt.mpr (table_approx_diff_Q a)
  push_cast at hq
  refine lt_of_eq_of_lt ?_ hq
  apply Finset.sum_congr rfl; intro m _
  cases a <;> simp only [Bool.false_eq_true, eq_self, ite_false, ite_true, Rat.cast_intCast]

end OAI.SharpPlanar.R1Bridge

theorem OMA.solution : OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1.H2]
  have hRes := OAI.SharpPlanar.OpFast.checkResV5_sound
    OAI.SharpPlanar.OpFast.checkPreFast_ok OAI.SharpPlanar.OpFast.checkResV5_ok
  refine ⟨OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList false),
          OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList true),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h1 : ∀ a : Bool, OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList a) n = 0 := by
      intro a; unfold OAI.SharpPlanar.R1Bridge.fromX
      split_ifs with h
      · simp only [OAI.SharpPlanar.tableList_apply, OAI.SharpPlanar.tableC_large a hn,
          OAI.SharpPlanar.tableD_large a hn, Rat.cast_zero]; rfl
      · rfl
    exact ⟨h1 false, h1 true⟩
  · have hRF := hRes.2 false
    change ‖OAI.SharpPlanar.Numerical.RF (OAI.SharpPlanar.R1Bridge.candRes (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true) false)‖ < _ at hRF
    rw [OAI.SharpPlanar.R1Bridge.RF_candRes_norm_eq] at hRF
    have hH1 := OAI.SharpPlanar.R1Bridge.candH_false_eq_G1 (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true)
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList false))
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList true))
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
    simp only [Bool.not_false, hH1, OAI.SharpPlanar.R1Bridge.Q_eq_qList, OAI.SharpPlanar.R1Bridge.D_eq_dList] at hRF
    exact hRF
  · have hRF := hRes.2 true
    change ‖OAI.SharpPlanar.Numerical.RF (OAI.SharpPlanar.R1Bridge.candRes (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true) true)‖ < _ at hRF
    rw [OAI.SharpPlanar.R1Bridge.RF_candRes_norm_eq] at hRF
    have hH2 := OAI.SharpPlanar.R1Bridge.candH_true_eq_G2 (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true)
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList false))
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList true))
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
    simp only [Bool.not_true, hH2, OAI.SharpPlanar.R1Bridge.Q_eq_qList, OAI.SharpPlanar.R1Bridge.D_eq_dList] at hRF
    exact hRF
  · refine lt_of_eq_of_lt ?_ (by simpa only [Bool.false_eq_true, ite_false] using OAI.SharpPlanar.R1Bridge.table_dist_approx false)
    apply tsum_congr; intro n
    generalize n.val = k
    by_cases h40 : k ≤ 40
    · interval_cases k <;> rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 41 := ⟨k - 41, by omega⟩; rfl
  · refine lt_of_eq_of_lt ?_ (by simpa only [ite_true] using OAI.SharpPlanar.R1Bridge.table_dist_approx true)
    apply tsum_congr; intro n
    generalize n.val = k
    by_cases h40 : k ≤ 40
    · interval_cases k <;> rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 41 := ⟨k - 41, by omega⟩; rfl
  · have h3 := hRes.1
    rw [OAI.SharpPlanar.tableHJet_zero] at h3
    have hH2 := congrFun (OAI.SharpPlanar.R1Bridge.candH_true_eq_G2 (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true)
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList false))
      (OAI.SharpPlanar.R1Bridge.fromX (OAI.SharpPlanar.tableList true))
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])) 0
    have hteq : OAI.SharpPlanar.tableH true 0 =
        OAI.SharpPlanar.R1Bridge.candH (OAI.SharpPlanar.tableList false) (OAI.SharpPlanar.tableList true) true 0 := by
      unfold OAI.SharpPlanar.tableH OAI.SharpPlanar.R1Bridge.candH OAI.SharpPlanar.R1Bridge.candData
      simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        OAI.SharpPlanar.tableData_true, OAI.SharpPlanar.tableData_false]
    rwa [hteq, hH2] at h3

