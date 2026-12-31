import OMAReductions.R_mo_454107_R2_H2_R1_H3_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.Taylor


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

noncomputable def Pmoment (ell : ℕ) (s : ℝ) : ℝ :=
  (Pcoeff 0 * (0 : ℂ)^ell + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
    2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell *
      Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s)).re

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

lemma cheb_primitive_deriv56 (n : ℤ) (hn₁ : n + 1 ≠ 0) (hn₂ : n - 1 ≠ 0) (x : ℝ) :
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

lemma cheb_integral56 (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ n).eval x) = (1 + (-1 : ℝ) ^ n) / (1 - (n : ℝ) ^ 2) := by
  by_cases hn : n = 1
  · subst n; norm_num [integral_id]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cheb_primitive_deriv56 (n : ℤ) (by omega) (by omega) x)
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

noncomputable def fejerAngle56 (v : ℕ) : ℝ := Real.pi * ((v : ℝ) + 1 / 2) / 56
noncomputable def fejerNode56 (v : ℕ) : ℝ := Real.cos (fejerAngle56 v)
noncomputable def fejerWeight56 (v : ℕ) : ℝ :=
  (1 - 2 * ∑ a ∈ Finset.Icc (1 : ℕ) 27,
    Real.cos (2 * (a : ℝ) * fejerAngle56 v) / (4 * (a : ℝ) ^ 2 - 1)) / 56

lemma fejer_recip_telescope56 (a : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1) = 1 / (2 * (a : ℝ) - 1) - 1 / (2 * (a : ℝ) + 1) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 2 * (a : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
  have h₃ : 4 * (a : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp; ring

lemma fejer_recip_sum56 (m : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1)) = 1 - 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, fejer_recip_telescope56 (m + 1) (by omega)]
    push_cast
    rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]; ring

lemma fejerWeight56_pos (v : ℕ) : 1 / (56 * 55 : ℝ) ≤ fejerWeight56 v := by
  have hsum : (2 : ℝ) * ∑ a ∈ Finset.Icc (1 : ℕ) 27,
      Real.cos (2 * (a : ℝ) * fejerAngle56 v) / (4 * (a : ℝ) ^ 2 - 1) ≤ 54 / 55 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ Finset.Icc (1 : ℕ) 27, (2 : ℝ) / (4 * (a : ℝ) ^ 2 - 1) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have hd : 0 < 4 * (a : ℝ) ^ 2 - 1 := by nlinarith
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.cos_le_one (2 * (a : ℝ) * fejerAngle56 v)]) hd.le
      _ = 54 / 55 := by rw [fejer_recip_sum56]; norm_num
  unfold fejerWeight56; linarith

noncomputable def fejerPolynomial56 : ℝ[X] :=
  1 - ∑ a ∈ Finset.Icc (1 : ℕ) 27, (2 / (4 * (a : ℝ) ^ 2 - 1)) • T ℝ (2 * a)

lemma fejerPolynomial56_eval (v : ℕ) :
    fejerPolynomial56.eval (fejerNode56 v) = 56 * fejerWeight56 v := by
  unfold fejerPolynomial56
  rw [eval_sub, eval_one, eval_finsetSum]
  simp only [eval_smul, smul_eq_mul, fejerNode56, T_real_cos]
  unfold fejerWeight56
  simp only [Finset.mul_sum]; push_cast
  rw [show ∀ x : ℝ, 56 * (x / 56) = x from fun x => by ring]
  congr 1; apply Finset.sum_congr rfl; intro a _; ring

lemma fejerPolynomial56_degree : fejerPolynomial56.degree ≤ 54 := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · norm_num
  · apply (degree_sum_le _ _).trans
    apply Finset.sup_le; intro a ha
    apply (degree_smul_le _ _).trans
    rw [degree_T]
    have ha' := (Finset.mem_Icc.mp ha).2
    norm_cast; omega

lemma fejer_weighted_orthogonal56 (n : ℕ) :
    (∫ x, fejerPolynomial56.eval x * (T ℝ n).eval x ∂measureT) =
      (∫ x, (T ℝ n).eval x ∂measureT) -
      ∑ a ∈ Finset.Icc (1 : ℕ) 27, (2 / (4 * (a : ℝ) ^ 2 - 1)) *
        (∫ x, (T ℝ (2 * a)).eval x * (T ℝ n).eval x ∂measureT) := by
  unfold fejerPolynomial56
  simp only [eval_sub, eval_one, eval_finsetSum, eval_smul, smul_eq_mul, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_sub (integrable_measureT (by fun_prop)) (integrable_measureT (by fun_prop)),
    MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul]
  · intro a _; exact integrable_measureT (by fun_prop)

lemma fejer_integral56_zero :
    (∫ x, fejerPolynomial56.eval x * (T ℝ 0).eval x ∂measureT) = Real.pi := by
  change (∫ x, fejerPolynomial56.eval x * (T ℝ (0 : ℕ)).eval x ∂measureT) = _
  rw [fejer_weighted_orthogonal56 0]
  norm_num only [Nat.cast_zero] at *
  rw [integral_eval_T_real_measureT_zero]; simp only [sub_eq_self]
  apply Finset.sum_eq_zero; intro a ha
  have hne : 2 * a ≠ (0 : ℕ) := by have := (Finset.mem_Icc.mp ha).1; omega
  have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne
  push_cast at h; rw [h, mul_zero]

lemma fejer_integral56_even (k : ℕ) (hk : k ∈ Finset.Icc 1 27) :
    (∫ x, fejerPolynomial56.eval x * (T ℝ (2 * k)).eval x ∂measureT) =
      Real.pi / (1 - (2 * (k : ℝ)) ^ 2) := by
  have hk₀ : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hcast : (2 * (k : ℤ)) ≠ 0 := by omega
  have he := fejer_weighted_orthogonal56 (2 * k)
  push_cast at he; rw [he, integral_eval_T_real_measureT_of_ne_zero hcast]
  rw [Finset.sum_eq_single_of_mem k hk]
  · have hh := integral_T_real_mul_self_measureT_of_ne_zero (by omega : 2 * k ≠ 0)
    push_cast at hh; rw [hh, show 1 - (2 * (k : ℝ)) ^ 2 = -(4 * (k : ℝ) ^ 2 - 1) by ring]
    simp only [div_neg]; ring
  · intro a ha hne
    have hh := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega : 2 * a ≠ 2 * k)
    push_cast at hh; rw [hh, mul_zero]

lemma fejer_integral56_odd (k : ℕ) :
    (∫ x, fejerPolynomial56.eval x * (T ℝ (2 * k + 1)).eval x ∂measureT) = 0 := by
  have hh := fejer_weighted_orthogonal56 (2 * k + 1)
  push_cast at hh
  rw [hh, integral_eval_T_real_measureT_of_ne_zero (by omega : (2 * (k : ℤ) + 1) ≠ 0)]
  have he : (∑ a ∈ Finset.Icc (1 : ℕ) 27, (2 / (4 * (a : ℝ) ^ 2 - 1)) *
      (∫ x, (T ℝ (2 * a)).eval x * (T ℝ (2 * k + 1)).eval x ∂measureT)) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega : 2 * a ≠ 2 * k + 1)
    push_cast at h; rw [h, mul_zero]
  rw [he, sub_self]

lemma fejer_cheb_integral56 (n : ℕ) (hn : n < 56) :
    (∫ x, fejerPolynomial56.eval x * (T ℝ n).eval x ∂measureT) =
      (Real.pi / 2) * (∫ x in (-1 : ℝ)..1, (T ℝ n).eval x) := by
  rw [cheb_integral56]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : n = 2 * k := by omega
    rw [he] at hn ⊢
    by_cases hk₀ : k = 0
    · subst k
      simpa only [Nat.mul_zero, Nat.cast_zero, pow_zero, add_self_div_two,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one, one_add_one_eq_two,
        div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using fejer_integral56_zero
    · rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; rfl,
        fejer_integral56_even k (by simp only [Finset.mem_Icc]; omega)]
      simp only [pow_mul, neg_one_sq, one_pow, Nat.cast_mul, Nat.cast_ofNat]; ring
  · subst n
    rw [show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; rfl, fejer_integral56_odd]
    simp [pow_add, pow_mul]

lemma fejer_polynomial_integral56 (P : ℝ[X]) (hP : P.degree < 56) :
    (∫ x, fejerPolynomial56.eval x * P.eval x ∂measureT) =
      (Real.pi / 2) * (∫ x in (-1 : ℝ)..1, P.eval x) := by
  have hmem : P ∈ degreeLT ℝ 56 := by rwa [mem_degreeLT]
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio 56 = Finset.range 56 by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · simp_rw [mul_left_comm (fejerPolynomial56.eval _) (c _),
      MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [show (chebyshevTsequence ℝ n) = T ℝ n by rfl, fejer_cheb_integral56 n (Finset.mem_range.mp hn)]
    ring
  · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro _ _; exact integrable_measureT (by fun_prop)

lemma fejer56_exact (P : ℝ[X]) (hP : P.degree < 56) :
    ∑ v ∈ Finset.range 56, fejerWeight56 v * P.eval (fejerNode56 v) =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, P.eval x) := by
  by_cases hp : P = 0
  · simp [hp]
  have hdP : P.natDegree ≤ 55 := by
    have : P.natDegree < (56 : ℕ) := (natDegree_lt_iff_degree_lt hp).mpr hP
    omega
  have hdF : fejerPolynomial56.natDegree ≤ 54 := natDegree_le_iff_degree_le.mpr fejerPolynomial56_degree
  have hd : (fejerPolynomial56 * P).degree < 2 * 56 := by
    apply lt_of_le_of_lt degree_le_natDegree
    have hnat : (fejerPolynomial56 * P).natDegree ≤ 109 := natDegree_mul_le.trans (by omega)
    exact_mod_cast (by omega : (fejerPolynomial56 * P).natDegree < 2 * 56)
  have h := integral_eq_sumZeroes (P := fejerPolynomial56 * P) (by norm_num : 56 ≠ 0) hd
  simp only [eval_mul] at h
  rw [fejer_polynomial_integral56 P hP] at h
  unfold sumZeroes at h
  have he : ∀ v : ℕ, Real.cos (((2 * (v : ℝ) + 1) / 112) * Real.pi) = fejerNode56 v := by
    intro v; unfold fejerNode56 fejerAngle56; congr 1; ring
  norm_num only [Nat.cast_ofNat] at h
  simp only [he, eval_mul, fejerPolynomial56_eval] at h
  simp only [mul_assoc, ← Finset.mul_sum] at h
  have halg (A B : ℝ) (hab : Real.pi / 2 * A = Real.pi / 56 * (56 * B)) : B = (1 / 2 : ℝ) * A := by
    nlinarith only [hab, Real.pi_pos]
  exact halg _ _ h

lemma fejer56_mass : ∑ v ∈ Finset.range 56, fejerWeight56 v = 1 := by
  have h := fejer56_exact 1 (by norm_num); norm_num at h ⊢; exact h

lemma fejerNode56_mem (v : ℕ) : fejerNode56 v ∈ Set.Icc (-1 : ℝ) 1 :=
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

-- Exact Fejer-56 quadrature error for analytic functions on |w| <= 2 with |f(w)| <= M!
lemma fejer56_analytic_average_error (f : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 2))
    (hbound : ∀ z ∈ Metric.sphere 0 2, ‖f z‖ ≤ M) :
    ‖(1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x) -
      ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * f (fejerNode56 v.val)‖ ≤
      M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by
  let a : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  let p : ℝ → ℂ := fun x => ∑ m ∈ Finset.range 200, a m * (((chebTruncPoly m 56).eval x : ℝ) : ℂ)
  have ha_bound : ∀ m, ‖a m‖ ≤ M * (1 / 2 : ℝ) ^ m := by
    intro m
    have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num : (0 : ℝ) < 2) hf hbound
    rw [show a m = (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 from rfl, norm_mul, norm_inv, Complex.norm_natCast]
    have hfac : (0 : ℝ) < m.factorial := by positivity
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖
        ≤ (m.factorial : ℝ)⁻¹ * (m.factorial * M / 2 ^ m) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = M * (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]; field_simp
  let ε : ℝ := M * (2 * (1 / 2 : ℝ) ^ 200 + 38 * (2 / 7 : ℝ) ^ 56)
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
    have hcheb : ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x‖ ≤ 38 * M * (2 / 7 : ℝ) ^ 56 := by
      change ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) -
          ∑ m ∈ Finset.range 200, a m * (((chebTruncPoly m 56).eval x : ℝ) : ℂ)‖ ≤ _
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ m ∈ Finset.range 200, ‖a m * (x : ℂ) ^ m - a m * (((chebTruncPoly m 56).eval x : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range 200, (M * (1 / 2 : ℝ) ^ m) * (2 * (2 / 7 : ℝ) ^ 56 * (53 / 28 : ℝ) ^ m) := by
          apply Finset.sum_le_sum; intro m _
          rw [← mul_sub, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hc := chebTruncPoly_error m 56 (t := (7 / 2 : ℝ)) (by norm_num) hx
          have h72 : ((7 / 2 : ℝ))⁻¹ = 2 / 7 := by norm_num
          have h53 : ((7 / 2 : ℝ) + (7 / 2 : ℝ)⁻¹) / 2 = 53 / 28 := by norm_num
          rw [h53, h72] at hc
          exact mul_le_mul (ha_bound m) hc (abs_nonneg _) (mul_nonneg hM (pow_nonneg (by norm_num) m))
        _ = 2 * M * (2 / 7 : ℝ) ^ 56 * ∑ m ∈ Finset.range 200, (53 / 56 : ℝ) ^ m := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
          have hp : (1 / 2 : ℝ) ^ m * (53 / 28 : ℝ) ^ m = (53 / 56 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          calc M * (1 / 2 : ℝ) ^ m * (2 * (2 / 7 : ℝ) ^ 56 * (53 / 28 : ℝ) ^ m)
              = 2 * M * (2 / 7 : ℝ) ^ 56 * ((1 / 2 : ℝ) ^ m * (53 / 28 : ℝ) ^ m) := by ring
            _ = 2 * M * (2 / 7 : ℝ) ^ 56 * (53 / 56 : ℝ) ^ m := by rw [hp]
        _ ≤ 2 * M * (2 / 7 : ℝ) ^ 56 * (1 / (1 - 53 / 56 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg (by norm_num) 56))
          rw [geom_sum_eq (by norm_num : (53 / 56 : ℝ) ≠ 1)]
          have hpos : (0 : ℝ) ≤ (53 / 56 : ℝ) ^ 200 := pow_nonneg (by norm_num) 200
          have heq1 : ((53 / 56 : ℝ) ^ 200 - 1) / (53 / 56 - 1) = (1 - (53 / 56 : ℝ) ^ 200) / (1 - 53 / 56) := by ring
          rw [heq1]
          exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ 38 * M * (2 / 7 : ℝ) ^ 56 := by
          have : 0 ≤ M * (2 / 7 : ℝ) ^ 56 := mul_nonneg hM (pow_nonneg (by norm_num) 56)
          nlinarith
    have htri : ‖f x - p x‖ ≤ ‖f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m‖ +
        ‖(∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x‖ := by
      have := norm_add_le (f x - ∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m)
        ((∑ m ∈ Finset.range 200, a m * (x : ℂ) ^ m) - p x)
      simpa only [sub_add_sub_cancel] using this
    calc ‖f x - p x‖ ≤ 2 * M * (1 / 2 : ℝ) ^ 200 + 38 * M * (2 / 7 : ℝ) ^ 56 := htri.trans (add_le_add htail hcheb)
      _ = ε := by dsimp [ε]; ring
  -- Now apply positive quadrature error with exactness of p!
  have hexact : (1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, p x) =
      ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * p (fejerNode56 v.val) := by
    dsimp [p]
    rw [intervalIntegral.integral_finsetSum (fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _),
      Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hfe := fejer56_exact (chebTruncPoly m 56) (chebTruncPoly_degree m 56 (by norm_num))
    have hfeC := congrArg (fun r : ℝ => (r : ℂ)) hfe
    push_cast at hfeC
    rw [← mul_assoc, mul_comm (1 / 2 : ℂ) (a m), mul_assoc, ← hfeC, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun v => (fejerWeight56 v : ℂ) * (a m * (((chebTruncPoly m 56).eval (fejerNode56 v) : ℝ) : ℂ))) 56]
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
      ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * f (fejerNode56 v.val) =
      (1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x - p x) -
      ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * (f (fejerNode56 v.val) - p (fejerNode56 v.val)) := by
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
  have hS : ‖∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * (f (fejerNode56 v.val) - p (fejerNode56 v.val))‖ ≤ ε := by
    calc _ ≤ ∑ v : Fin 56, ‖(fejerWeight56 v.val : ℂ) * (f (fejerNode56 v.val) - p (fejerNode56 v.val))‖ := norm_sum_le _ _
      _ ≤ ∑ v : Fin 56, fejerWeight56 v.val * ε := by
        apply Finset.sum_le_sum; intro v _
        have hw : 0 ≤ fejerWeight56 v.val := le_trans (by positivity) (fejerWeight56_pos v.val)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (herr _ (fejerNode56_mem v.val)) hw
      _ = (∑ v : Fin 56, fejerWeight56 v.val) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [Fin.sum_univ_eq_sum_range, fejer56_mass, one_mul]
  calc _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add hI hS)
    _ = M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by dsimp [ε]; ring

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
# Verified 56-node Fejér grid and quadrature bridge at scale 10^20

Intended to be combined with `Cardinal`, `Quadrature56`, and `FastCBBox`.
-/

namespace OAI.SharpPlanar.FastGrid

open scoped BigOperators
open MeasureTheory Complex
open OAI.SharpPlanar OAI.SharpPlanar.FastBall

noncomputable def gridT (j v : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) + fejerNode56 v) / 12

noncomputable def gridW (v : ℕ) : ℝ :=
  fejerWeight56 v / 6

lemma gridT_eq_center (j v : ℕ) :
    gridT j v = diskCenter j + fejerNode56 v / 12 := by
  unfold gridT diskCenter; ring

lemma gridT_shift (j v : ℕ) :
    gridT j v = (j : ℝ) / 6 + gridT 0 v := by
  unfold gridT; push_cast; ring

lemma fejer56_pieceIntegral_error {g : ℂ → ℂ} {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hg : DiffContOnCl ℂ g (Metric.ball (diskCenter j : ℂ) (1 / 6)))
    (hbound : ∀ t ∈ Metric.sphere (diskCenter j : ℂ) (1 / 6), ‖g t‖ ≤ M) :
    ‖(∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, g t) -
      ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) * g (gridT j v.val)‖ ≤
      (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by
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
  have herr := fejer56_analytic_average_error f hM hf_diff hf_bound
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
  have hsum : ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) * g (gridT j v.val) =
      (1 / 6 : ℂ) * ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * f (fejerNode56 v.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    dsimp only [f, gridW]
    rw [gridT_eq_center]
    push_cast; ring
  rw [hint, hsum, ← mul_sub, norm_mul]
  have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  rw [h16]
  calc (1 / 6 : ℝ) * ‖(1 / 2 : ℂ) * (∫ x in (-1 : ℝ)..1, f x) -
        ∑ v : Fin 56, (fejerWeight56 v.val : ℂ) * f (fejerNode56 v.val)‖
      ≤ (1 / 6 : ℝ) * (M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56)) :=
        mul_le_mul_of_nonneg_left herr (by norm_num)
    _ = (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by ring

lemma fejer56_sum_error {g : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ j : Fin 6, DiffContOnCl ℂ (g j.val) (Metric.ball (diskCenter j.val : ℂ) (1 / 6)))
    (hbound : ∀ j : Fin 6, ∀ t ∈ Metric.sphere (diskCenter j.val : ℂ) (1 / 6), ‖g j.val t‖ ≤ M) :
    ‖(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, g j.val t) -
      ∑ j : Fin 6, ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) * g j.val (gridT j.val v.val)‖ ≤
      M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j : Fin 6, ‖(∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6, g j.val t) -
          ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) * g j.val (gridT j.val v.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 6, (M / 6) * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) :=
        Finset.sum_le_sum fun j _ => fejer56_pieceIntegral_error hM (hg j) (hbound j)
    _ = M * (4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

lemma fejer56_factor_lt :
    4 * (1 / 2 : ℝ) ^ 200 + 76 * (2 / 7 : ℝ) ^ 56 < 3 / (10 : ℝ) ^ 29 := by
  norm_num

-- Flat 336-element list over (j = 0..5, v = 0..79)
def flatMap6x56 {α : Type*} (f : ℕ → ℕ → α) : List α :=
  (List.range 6).flatMap fun j => (List.range 56).map fun v => f j v

lemma flatMap6x56_congr {α : Type*} {f g : ℕ → ℕ → α} (h : ∀ j v, f j v = g j v) :
    ((List.range 6).flatMap fun j => (List.range 56).map fun v => f j v) = flatMap6x56 g := by
  unfold flatMap6x56
  exact congrArg (List.flatMap · (List.range 6)) (funext fun j =>
    congrArg (List.map · (List.range 56)) (funext fun v => h j v))

lemma flatMap6x56_length {α : Type*} (f : ℕ → ℕ → α) : (flatMap6x56 f).length = 336 := by
  simp [flatMap6x56, List.length_flatMap, List.map_const']

private lemma length_flatMap_range {α : Type*} (k : ℕ) (g : ℕ → List α)
    (hlen : ∀ m < k, (g m).length = 56) : ((List.range k).flatMap g).length = 56 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, ih (fun m hm => hlen m (by omega)), hlen k (by omega)]
    ring

private lemma getElem_flatMap_range {α : Type*} (k : ℕ) (g : ℕ → List α)
    (hlen : ∀ m < k, (g m).length = 56) (idx : ℕ) (hidx : idx < 56 * k) :
    ((List.range k).flatMap g)[idx]'(by rw [length_flatMap_range k g hlen]; exact hidx) =
      (g (idx / 56))[idx % 56]'(by rw [hlen (idx / 56) (by omega)]; exact Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlen' : ∀ m < k, (g m).length = 56 := fun m hm => hlen m (by omega)
    have hl_left : ((List.range k).flatMap g).length = 56 * k := length_flatMap_range k g hlen'
    have heq : (List.range (k + 1)).flatMap g = (List.range k).flatMap g ++ g k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [heq]
    by_cases hlt : idx < 56 * k
    · rw [List.getElem_append_left (by omega)]
      exact ih hlen' hlt
    · rw [List.getElem_append_right (by omega)]
      have hq : idx / 56 = k := by omega
      have hr : idx - 56 * k = idx % 56 := by omega
      simp [hl_left, hq, hr]

lemma flatMap6x56_getElem {α : Type*} (f : ℕ → ℕ → α) (i : ℕ) (hi : i < 336) :
    (flatMap6x56 f)[i]'(by rw [flatMap6x56_length]; exact hi) = f (i / 56) (i % 56) := by
  have h := getElem_flatMap_range 6 (fun j => (List.range 56).map (fun v => f j v))
    (fun _ _ => by simp) i hi
  simpa [flatMap6x56] using h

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

lemma list_sum_flatMap6x56_zipWith (f g : ℕ → ℕ → ℂ) :
    (List.zipWith (fun z w => (z * w).re) (flatMap6x56 f) (flatMap6x56 g)).sum =
      (∑ j : Fin 6, ∑ v : Fin 56, f j.val v.val * g j.val v.val).re := by
  have hzip : List.zipWith (fun z w => (z * w).re) (flatMap6x56 f) (flatMap6x56 g) =
      flatMap6x56 (fun j v => (f j v * g j v).re) := by
    apply List.ext_getElem
    · simp [flatMap6x56_length]
    · intro i hi1 hi2
      rw [List.getElem_zipWith]
      have hi : i < 336 := by simpa [flatMap6x56_length] using hi2
      rw [flatMap6x56_getElem f i hi, flatMap6x56_getElem g i hi, flatMap6x56_getElem _ i hi]
  rw [hzip, flatMap6x56, sum_flatMap_range]
  simp only [Complex.re_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ v : Fin 56, (f j v.val * g j v.val).re) 6]
  apply Finset.sum_congr rfl; intro j _
  rw [sum_map_range, Fin.sum_univ_eq_sum_range (fun v => (f j v * g j v).re) 56]

-- Verified Fejér-56 nodes and weights in FastBall (concrete omega112 literal so fejerExp56 NEVER recomputes exp!)
def omega112Slow : CBall := (CBall.ofImag (piBall.scaleRat 1 112)).expFast 1

lemma omega112Slow_contains : omega112Slow.Contains (Complex.exp (Complex.I * Real.pi / 112)) := by
  unfold omega112Slow
  have h1 : (piBall.scaleRat 1 112).Contains (Real.pi / 112) := by
    have h := RBall.contains_scaleRat piBall_contains 1 (by norm_num : 0 < 112)
    convert h using 1; push_cast; ring
  have h2 : (CBall.ofImag (piBall.scaleRat 1 112)).Contains (Complex.I * Real.pi / 112) := by
    convert CBall.contains_ofImag h1 using 1; push_cast; ring
  exact CBall.contains_expFast h2 1 (by decide +kernel)

def omega112 : CBall := ⟨99960662638305288551, 2804625627586895838, 50000⟩

lemma omega112_contains : omega112.Contains (Complex.exp (Complex.I * Real.pi / 112)) := by
  have h := omega112Slow_contains
  have hc : forceCBall omega112Slow (fun b =>
      decide ((b.re - 99960662638305288551).natAbs + b.rad ≤ 50000) &&
      decide ((b.im - 2804625627586895838).natAbs + b.rad ≤ 50000)) = true := by
    decide +kernel
  rw [forceCBall_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  constructor
  · unfold RBall.Contains CBall.reBall omega112; dsimp only; push_cast
    have hre := h.1; unfold RBall.Contains CBall.reBall at hre
    have hna := abs_int_cast_natAbs (omega112Slow.re - 99960662638305288551)
    have hc1 : (((omega112Slow.re - 99960662638305288551).natAbs : ℝ) + (omega112Slow.rad : ℝ)) ≤ 50000 := by
      exact_mod_cast hc.1
    have h1 : (scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).re - 99960662638305288551 =
        ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).re - (omega112Slow.re : ℝ)) +
        ((omega112Slow.re - 99960662638305288551 : ℤ) : ℝ) := by push_cast; ring
    rw [h1]
    have htri := abs_add_le ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).re - (omega112Slow.re : ℝ))
      ((omega112Slow.re - 99960662638305288551 : ℤ) : ℝ)
    rw [hna] at htri; linarith
  · unfold RBall.Contains CBall.imBall omega112; dsimp only; push_cast
    have him := h.2; unfold RBall.Contains CBall.imBall at him
    have hna := abs_int_cast_natAbs (omega112Slow.im - 2804625627586895838)
    have hc2 : (((omega112Slow.im - 2804625627586895838).natAbs : ℝ) + (omega112Slow.rad : ℝ)) ≤ 50000 := by
      exact_mod_cast hc.2
    have h1 : (scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).im - 2804625627586895838 =
        ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).im - (omega112Slow.im : ℝ)) +
        ((omega112Slow.im - 2804625627586895838 : ℤ) : ℝ) := by push_cast; ring
    rw [h1]
    have htri := abs_add_le ((scale : ℝ) * (Complex.exp (Complex.I * Real.pi / 112)).im - (omega112Slow.im : ℝ))
      ((omega112Slow.im - 2804625627586895838 : ℤ) : ℝ)
    rw [hna] at htri; linarith

def fejerExp56 (v : ℕ) : CBall := omega112.powBin (2 * v + 1)

lemma fejerExp56_contains (v : ℕ) :
    (fejerExp56 v).Contains (Complex.exp (Complex.I * (((2 * (v : ℝ) + 1) * Real.pi / 112 : ℝ) : ℂ))) := by
  unfold fejerExp56
  have h := CBall.contains_powBin omega112_contains (2 * v + 1)
  rw [← Complex.exp_nat_mul] at h
  convert h using 2; push_cast; ring

def fejerNodeBall56 (v : ℕ) : RBall := (fejerExp56 v).reBall

lemma fejerNodeBall56_contains (v : ℕ) : (fejerNodeBall56 v).Contains (fejerNode56 v) := by
  have h := (fejerExp56_contains v).1
  unfold fejerNodeBall56 fejerNode56 fejerAngle56
  convert h using 1
  have he : Complex.I * (((2 * (v : ℝ) + 1) * Real.pi / 112 : ℝ) : ℂ) =
      (((2 * (v : ℝ) + 1) * Real.pi / 112 : ℝ) : ℂ) * Complex.I := by ring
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

def fejerWeightBall56 (v : ℕ) : RBall :=
  forceCBall (fejerExp56 v) fun e =>
  forceCBall (e.mul e) fun zeta =>
  let s := fejerWeightSumAux zeta 27 1 zeta RBall.zero
  ((RBall.rat 1 1).sub (s.scaleRat 2 1)).scaleRat 1 56

lemma fejerWeightBall56_contains (v : ℕ) : (fejerWeightBall56 v).Contains (fejerWeight56 v) := by
  unfold fejerWeightBall56 fejerWeight56 fejerAngle56
  simp only [forceCBall_eq]
  set θ : ℝ := (2 * (v : ℝ) + 1) * Real.pi / 112
  have he : (fejerExp56 v).Contains (Complex.exp (Complex.I * θ)) := by
    simpa [θ] using fejerExp56_contains v
  have hzeta : ((fejerExp56 v).mul (fejerExp56 v)).Contains (Complex.exp (Complex.I * (2 * θ))) := by
    have hm := CBall.contains_mul he he
    rw [← Complex.exp_add] at hm
    convert hm using 2; push_cast; ring
  have hs := fejerWeightSumAux_contains hzeta 27 1 _ RBall.zero le_rfl
    (by convert hzeta using 2; push_cast; ring) (by simpa using RBall.contains_zero)
  have hIcc : Finset.Ico (1 : ℕ) (1 + 27) = Finset.Icc (1 : ℕ) 27 := by decide
  rw [hIcc] at hs
  have h1 : ((RBall.rat 1 1).sub ((fejerWeightSumAux ((fejerExp56 v).mul (fejerExp56 v)) 27 1
      ((fejerExp56 v).mul (fejerExp56 v)) RBall.zero).scaleRat 2 1)).Contains
      (1 - 2 * ∑ k ∈ Finset.Icc (1 : ℕ) 27, Real.cos (2 * (k : ℝ) * θ) / (4 * (k : ℝ) ^ 2 - 1)) := by
    have hr1 : (RBall.rat 1 1).Contains (1 : ℝ) := by simpa using RBall.contains_rat 1 (by norm_num : 0 < 1)
    have hr2 := RBall.contains_scaleRat hs 2 (by norm_num : 0 < 1)
    convert RBall.contains_sub hr1 hr2 using 1; push_cast; ring
  have hfin := RBall.contains_scaleRat h1 1 (by norm_num : 0 < 56)
  convert hfin using 1
  have hθ : Real.pi * ((v : ℝ) + 1 / 2) / 56 = θ := by dsimp [θ]; ring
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
  ((RBall.rat (2 * (j : ℤ) + 1) 1).add (fejerNodeBall56 v)).scaleRat 1 12

lemma gridTBall_contains (j v : ℕ) : (gridTBall j v).Contains (gridT j v) := by
  unfold gridTBall gridT
  have h1 := RBall.contains_add (RBall.contains_rat (2 * (j : ℤ) + 1) (by norm_num : 0 < 1)) (fejerNodeBall56_contains v)
  have h2 := RBall.contains_scaleRat h1 1 (by norm_num : 0 < 12)
  convert h2 using 1; push_cast; ring

def gridWBall (v : ℕ) : RBall := (fejerWeightBall56 v).scaleRat 1 6
lemma gridWBall_contains (v : ℕ) : (gridWBall v).Contains (gridW v) := by
  unfold gridWBall gridW
  have h := RBall.contains_scaleRat (fejerWeightBall56_contains v) 1 (by norm_num : 0 < 6)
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

-- Linear O(N) walkers over 336-element lists (eliminates O(N^2) List.getD i -> 30x faster!)
def mapDensAux {α : Type*} (f : List CBall → List CBall → List CBall → RBall → RBall → CBall → α)
    (uC6 uL6 vC6 : List (List CBall)) : ℕ → List RBall → List RBall → List CBall → List α
  | i, t :: ts, w :: ws, e :: es =>
      let j := i / 56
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
        f (uC6.getD ((off + k) / 56) []) (uL6.getD ((off + k) / 56) []) (vC6.getD ((off + k) / 56) [])
          (ts[k]'(by rw [mapDensAux_length] at hk; omega))
          (ws[k]'(by rw [mapDensAux_length] at hk; omega))
          (es[k]'(by rw [mapDensAux_length] at hk; omega))
  | off, _ :: _, _ :: _, _ :: _, 0, _ => by simp [mapDensAux]
  | off, _ :: ts, _ :: ws, _ :: es, k + 1, hk => by
      have ih := mapDensAux_getElem f uC6 uL6 vC6 (off + 1) ts ws es k (by simpa [mapDensAux] using hk)
      simpa only [mapDensAux, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

def mapUFacAux (uC6 uL6 : List (List CBall)) (ri : ℕ) : ℕ → List RBall → List RBall → List CBall
  | i, t :: ts, w :: ws =>
      let j := i / 56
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
        (((uC6.getD ((off + k) / 56) []).getD ri CBall.zero).sub
          (((uL6.getD ((off + k) / 56) []).getD ri CBall.zero).mulReal
            (ts[k]'(by rw [mapUFacAux_length] at hk; omega)))).mulReal
          (ws[k]'(by rw [mapUFacAux_length] at hk; omega))
  | off, _ :: _, _ :: _, 0, _ => by simp [mapUFacAux]
  | off, _ :: ts, _ :: ws, k + 1, hk => by
      have ih := mapUFacAux_getElem uC6 uL6 ri (off + 1) ts ws k (by simpa [mapUFacAux] using hk)
      simpa only [mapUFacAux, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

def mapVFacAux (vC6 : List (List CBall)) (ri : ℕ) : ℕ → List RBall → List CBall
  | i, w :: ws =>
      ((vC6.getD (i / 56) []).getD ri CBall.zero).mulReal w :: mapVFacAux vC6 ri (i + 1) ws
  | _, [] => []

lemma mapVFacAux_length (vC6 : List (List CBall)) (ri : ℕ) :
    ∀ (i : ℕ) (ws : List RBall), (mapVFacAux vC6 ri i ws).length = ws.length
  | _, [] => rfl
  | i, _ :: ws => by simp only [mapVFacAux, List.length_cons, mapVFacAux_length]

lemma mapVFacAux_getElem (vC6 : List (List CBall)) (ri : ℕ) :
    ∀ (off : ℕ) (ws : List RBall) (k : ℕ) (hk : k < (mapVFacAux vC6 ri off ws).length),
      (mapVFacAux vC6 ri off ws)[k]'hk =
        ((vC6.getD ((off + k) / 56) []).getD ri CBall.zero).mulReal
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

namespace OAI
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar


noncomputable def lambdaCap : Fin 7 → ℝ := ![2887/1000,2665/1000,2218/1000,1804/1000,1486/1000,1250/1000,1073/1000]
noncomputable def zCap : Fin 7 → ℝ := ![2934/1000,2713/1000,2269/1000,1859/1000,1548/1000,1320/1000,1151/1000]
noncomputable def dampingCap : Fin 7 → ℝ := ![2933/1000,2440/1000,1567/1000,900/1000,482/1000,224/1000,597/10000]
noncomputable def slopeCap : Fin 6 → ℝ := ![0,48/10,317/100,1946/1000,1217/1000,792/1000]

lemma kernel_den_sq (t : ℝ) : ‖(t:ℂ)+Complex.I*h‖^2 = t^2+h^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,pow_two]
lemma z_re (t : ℝ) : (z t).re = -B*t/(t^2+h^2) := by
  simp [z,Complex.div_re,Complex.normSq_apply,pow_two]
lemma lambda_sq (t : ℝ) : ‖lambda t‖^2 = (4/3:ℝ)/(t^2+h^2) := by
  rw [lambda,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos b_pos,div_pow,mul_pow,kernel_den_sq,b_sq]
  field_simp
lemma z_sq (t : ℝ) : ‖z t‖^2 = (4/25:ℝ)+(304/225:ℝ)/(t^2+h^2) := by
  have hd : t^2+h^2 ≠ 0 := ne_of_gt (by unfold h; positivity : 0 < t^2+h^2)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,z_re,z_im]
  dsimp [B,h] at hd ⊢
  field_simp
  ring

lemma lambda_sq_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖lambda t‖^2 ≤ ‖lambda s‖^2 := by
  rw [lambda_sq,lambda_sq]
  apply div_le_div_of_nonneg_left (by norm_num) (by unfold h; positivity)
  nlinarith
lemma z_sq_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖z t‖^2 ≤ ‖z s‖^2 := by
  rw [z_sq,z_sq]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (by norm_num) (by unfold h; positivity)
  nlinarith

lemma endpoint_kernel_bounds (j : Fin 7) :
    ‖lambda ((j.val:ℝ)/6)‖ ≤ lambdaCap j ∧
    ‖z ((j.val:ℝ)/6)‖ ≤ zCap j ∧
    dampingCap j ≤ (z ((j.val:ℝ)/6)).im := by
  have hb : 0 ≤ lambdaCap j := by fin_cases j <;> norm_num [lambdaCap]
  have ha : 0 ≤ zCap j := by fin_cases j <;> norm_num [zCap]
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hb).mp ?_,(sq_le_sq₀ (norm_nonneg _) ha).mp ?_,?_⟩
  · rw [lambda_sq]; fin_cases j <;> norm_num [lambdaCap,h]
  · rw [z_sq]; fin_cases j <;> norm_num [zCap,h]
  · rw [z_im]; fin_cases j <;> norm_num [dampingCap,h,B]

lemma piece_secant_bound (j : Fin 6) {t : ℝ}
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    slopeCap j*(t^2+h^2)*((((j.val:ℝ)+1)/6)^2+h^2) ≤
      h*B*(t+((j.val:ℝ)+1)/6) := by
  have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  fin_cases j <;> norm_num [slopeCap,h,B] at * <;> nlinarith

lemma piece_damping_bound (j : Fin 6) {t : ℝ}
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    dampingCap ⟨j.val+1,by omega⟩+slopeCap j*(((j.val:ℝ)+1)/6-t) ≤ (z t).im := by
  let u : ℝ := ((j.val:ℝ)+1)/6
  have hd : 0 < t^2+h^2 := by unfold h; positivity
  have hu : 0 < u^2+h^2 := by unfold h; positivity
  have hid : ((z t).im-(z u).im)*(t^2+h^2)*(u^2+h^2) = h*B*(u-t)*(u+t) := by
    rw [z_im,z_im]
    field_simp
    ring
  have hs := mul_le_mul_of_nonneg_right (piece_secant_bound j ht) (sub_nonneg.mpr ht.2)
  have hm : slopeCap j*(u-t) ≤ (z t).im-(z u).im := by
    apply (mul_le_mul_iff_right₀ (mul_pos hd hu)).mp
    dsimp [u] at hid ⊢
    nlinarith only [hs,hid]
  have he := (endpoint_kernel_bounds ⟨j.val+1,by omega⟩).2.2
  simp only [Nat.cast_add,Nat.cast_one] at he
  change dampingCap ⟨j.val+1,by omega⟩ ≤ (z u).im at he
  dsimp [u] at hm he
  linarith only [hm,he]


lemma piece_kernel_bounds (j : Fin 6) {t : ℝ}
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    ‖lambda t‖ ≤ lambdaCap ⟨j.val,by omega⟩ ∧
    ‖z t‖ ≤ zCap ⟨j.val,by omega⟩ ∧
    dampingCap ⟨j.val+1,by omega⟩+slopeCap j*(((j.val:ℝ)+1)/6-t) ≤ (z t).im := by
  have hs : 0 ≤ (j.val:ℝ)/6 := by positivity
  have hb := (endpoint_kernel_bounds ⟨j.val,by omega⟩).1
  have ha := (endpoint_kernel_bounds ⟨j.val,by omega⟩).2.1
  refine ⟨?_,?_,piece_damping_bound j ht⟩
  · exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (lambda_sq_antitone hs ht.1)).trans hb
  · exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (z_sq_antitone hs ht.1)).trans ha

end SharpPlanar


namespace SharpPlanar
open IntegerBasis

lemma densityCap_nonneg (j : Fin 6) : 0 ≤ densityCap j := by
  fin_cases j <;> norm_num [densityCap,densityNum,densityDen]
lemma piece_summand_bound (x : X) (n : Node) (j : Fin 6) {t : ℝ}
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    ‖(x (n,false):ℂ)*u n.val j.val t+(x (n,true):ℂ)*v n.val j.val t‖ ≤
      densityCap j*(|x (n,false)|+|x (n,true)|) := by
  obtain ⟨hu,hv⟩ := basis_density_bounds n.val n.prop.2 j ht
  calc
    _ ≤ ‖(x (n,false):ℂ)*u n.val j.val t‖+‖(x (n,true):ℂ)*v n.val j.val t‖ := norm_add_le _ _
    _ = |x (n,false)| *‖u n.val j.val t‖+|x (n,true)| *‖v n.val j.val t‖ := by simp
    _ ≤ |x (n,false)| *densityCap j+|x (n,true)| *densityCap j := by gcongr
    _ = _ := by ring

lemma piece_density_bound (p : CardinalData) (j : Fin 6) {t : ℝ}
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    ‖density p j.val t‖ ≤ densityCap j*(|p.c₀|+|p.d₀|+‖p.x‖) := by
  have hnorm : Summable (fun n : Node => ‖(p.x (n,false):ℂ)*u n.val j.val t+
      (p.x (n,true):ℂ)*v n.val j.val t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => piece_summand_bound p.x n j ht)
      ((X_summable_pairs p.x).mul_left (densityCap j))
  have hsum : ‖∑' n : Node, ((p.x (n,false):ℂ)*u n.val j.val t+
      (p.x (n,true):ℂ)*v n.val j.val t)‖ ≤ densityCap j*‖p.x‖ := by
    calc
      _ ≤ ∑' n : Node, ‖(p.x (n,false):ℂ)*u n.val j.val t+
        (p.x (n,true):ℂ)*v n.val j.val t‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n : Node, densityCap j*(|p.x (n,false)|+|p.x (n,true)|) :=
        hnorm.tsum_le_tsum (fun n => piece_summand_bound p.x n j ht)
          ((X_summable_pairs p.x).mul_left (densityCap j))
      _ = _ := by rw [tsum_mul_left,← X_norm]
  obtain ⟨hu,hv⟩ := basis_density_bounds 0 (by simp [residues]) j ht
  unfold density
  calc
    _ ≤ ‖(p.c₀:ℂ)*u 0 j.val t‖+‖(p.d₀:ℂ)*v 0 j.val t‖+
        ‖∑' n : Node, ((p.x (n,false):ℂ)*u n.val j.val t+
          (p.x (n,true):ℂ)*v n.val j.val t)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ |p.c₀| *densityCap j+|p.d₀| *densityCap j+densityCap j*‖p.x‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      gcongr
    _ = _ := by ring

lemma lambdaCap_nonneg (j : Fin 7) : 0 ≤ lambdaCap j := by fin_cases j <;> norm_num [lambdaCap]
lemma zCap_nonneg (j : Fin 7) : 0 ≤ zCap j := by fin_cases j <;> norm_num [zCap]
lemma dampingCap_pos (j : Fin 7) : 0 < dampingCap j := by fin_cases j <;> norm_num [dampingCap]
lemma slopeCap_nonneg (j : Fin 6) : 0 ≤ slopeCap j := by fin_cases j <;> norm_num [slopeCap]

noncomputable def pieceMass (j : Fin 6) (s : ℝ) : ℝ :=
  if slopeCap j*s=0 then 1/6 else min (1/6) (1/(Real.pi*slopeCap j*s))
noncomputable def pieceL (j : Fin 6) (s : ℝ) : ℝ :=
  lambdaCap ⟨j.val,by omega⟩*Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*pieceMass j s
noncomputable def atomMass : Fin 7 → ℝ := ![5,4,4,4,2,4,2]
noncomputable def atomL (j : Fin 7) (s : ℝ) : ℝ :=
  atomMass j*lambdaCap j*Real.exp (-Real.pi*dampingCap j*s)
noncomputable def segmentEnvelope (j : Fin 6) (ell : ℕ) (s t : ℝ) : ℝ :=
  lambdaCap ⟨j.val,by omega⟩*(Real.pi*zCap ⟨j.val,by omega⟩)^ell *
    Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
    Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t))

lemma segmentEnvelope_nonneg (j : Fin 6) (ell : ℕ) (s t : ℝ) :
    0 ≤ segmentEnvelope j ell s t := by
  unfold segmentEnvelope
  exact mul_nonneg (mul_nonneg (mul_nonneg (lambdaCap_nonneg _)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)) (Real.exp_pos _).le) (Real.exp_pos _).le
lemma kernelMoment_segment_bound (j : Fin 6) (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    ‖kernelMoment ell s t‖ ≤ segmentEnvelope j ell s t := by
  obtain ⟨hl,hz,hi⟩ := piece_kernel_bounds j ht
  have hex : ‖Complex.exp (Complex.I*Real.pi*z t*s)‖ ≤
      Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
      Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t)) := by
    rw [← Real.exp_add,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_sub,
      sub_zero,zero_add]
    nlinarith [mul_le_mul_of_nonneg_right hi (mul_nonneg Real.pi_pos.le hs)]
  unfold kernelMoment segmentEnvelope
  rw [norm_mul,norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul]
  have hp : (Real.pi*‖z t‖)^ell ≤ (Real.pi*zCap ⟨j.val,by omega⟩)^ell := by
    gcongr
  calc
    _ ≤ lambdaCap ⟨j.val,by omega⟩*(Real.pi*zCap ⟨j.val,by omega⟩)^ell *
        (Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
         Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t))) :=
      mul_le_mul (mul_le_mul hl hp (by positivity) (lambdaCap_nonneg _)) hex
        (norm_nonneg _) (mul_nonneg (lambdaCap_nonneg _) (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _))
    _ = _ := by ring

lemma exp_segment_bound {a l u : ℝ} (ha : 0 ≤ a) (hlu : l ≤ u) :
    (∫ t in l..u, Real.exp (-a*(u-t))) ≤ if a=0 then u-l else min (u-l) (1/a) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-a*(u-t))) := by fun_prop
  have hcl : (∫ t in l..u, Real.exp (-a*(u-t))) ≤ u-l := by
    calc
      _ ≤ ∫ t in l..u, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hlu (hc.intervalIntegrable l u) (continuous_const.intervalIntegrable l u)
        intro t ht
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr ht.2)
      _ = u-l := by simp
  split_ifs with h0
  · exact hcl
  · apply le_min hcl
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hp : ∀ t ∈ Set.uIcc l u, HasDerivAt (fun t : ℝ => Real.exp (-a*(u-t))/a)
        (Real.exp (-a*(u-t))) t := by
      intro t _
      exact ((((hasDerivAt_id t).const_sub u).const_mul (-a)).exp.div_const a).congr_deriv (by simp [h0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hc.intervalIntegrable l u)]
    simp only [sub_self,mul_zero,Real.exp_zero]
    exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha)

lemma pieceMass_nonneg (j : Fin 6) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pieceMass j s := by
  unfold pieceMass
  split_ifs
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (by norm_num) (mul_nonneg (mul_nonneg Real.pi_pos.le (slopeCap_nonneg _)) hs))

lemma segment_exp_integral_bound (j : Fin 6) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6,
      Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t))) ≤ pieceMass j s := by
  have he := exp_segment_bound (mul_nonneg (mul_nonneg Real.pi_pos.le (slopeCap_nonneg j)) hs)
    (by linarith : (j.val:ℝ)/6 ≤ ((j.val:ℝ)+1)/6)
  have hlen : ((j.val:ℝ)+1)/6-(j.val:ℝ)/6=1/6 := by ring
  simpa only [pieceMass,hlen,mul_assoc,mul_eq_zero,Real.pi_ne_zero,false_or] using he

end SharpPlanar

namespace SharpPlanar
open IntegerBasis

lemma segmentEnvelope_integral_bound (j : Fin 6) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, segmentEnvelope j ell s t) ≤
      pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell := by
  unfold segmentEnvelope
  rw [intervalIntegral.integral_const_mul]
  have hb := mul_le_mul_of_nonneg_left (segment_exp_integral_bound j hs)
    (mul_nonneg (mul_nonneg (lambdaCap_nonneg ⟨j.val,by omega⟩)
      (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg ⟨j.val,by omega⟩)) ell))
      (Real.exp_pos (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)).le)
  convert hb using 1 <;> (first | rfl | (unfold pieceL; ring))

lemma sharp_integral_piece_bound (p : CardinalData) (j : Fin 6) (ell : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    ‖∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, density p j.val t*kernelMoment ell s t‖ ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell := by
  let w : ℝ := |p.c₀|+|p.d₀|+‖p.x‖
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlu : (j.val:ℝ)/6 ≤ ((j.val:ℝ)+1)/6 := by linarith
  calc
    _ ≤ ∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, ‖density p j.val t*kernelMoment ell s t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hlu
    _ ≤ ∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, (w*densityCap j)*segmentEnvelope j ell s t := by
      apply intervalIntegral.integral_mono_on hlu (piece_integrable p ell j.val j.isLt s).norm
        ((by unfold segmentEnvelope; fun_prop : Continuous (fun t : ℝ => (w*densityCap j)*segmentEnvelope j ell s t)).intervalIntegrable _ _)
      intro t ht
      rw [norm_mul]
      have hd := piece_density_bound p j ht
      have hk := kernelMoment_segment_bound j ell hs ht
      rw [mul_comm w]
      exact mul_le_mul hd hk (norm_nonneg _) (mul_nonneg (densityCap_nonneg _) hw)
    _ = (w*densityCap j)*(∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, segmentEnvelope j ell s t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (w*densityCap j)*(pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell) :=
      mul_le_mul_of_nonneg_left (segmentEnvelope_integral_bound j ell hs) (mul_nonneg hw (densityCap_nonneg _))
    _ = _ := by dsimp [w]; ring

lemma kernelMoment_endpoint_bound (j : Fin 7) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖kernelMoment ell s ((j.val:ℝ)/6)‖ ≤
      lambdaCap j*Real.exp (-Real.pi*dampingCap j*s)*(Real.pi*zCap j)^ell := by
  obtain ⟨hl,hz,hi⟩ := endpoint_kernel_bounds j
  have hex : ‖Complex.exp (Complex.I*Real.pi*z ((j.val:ℝ)/6)*s)‖ ≤
      Real.exp (-Real.pi*dampingCap j*s) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_sub,
      sub_zero,zero_add]
    nlinarith [mul_le_mul_of_nonneg_right hi (mul_nonneg Real.pi_pos.le hs)]
  unfold kernelMoment
  rw [norm_mul,norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul]
  have hp : (Real.pi*‖z ((j.val:ℝ)/6)‖)^ell ≤ (Real.pi*zCap j)^ell := by gcongr
  calc
    _ ≤ lambdaCap j*(Real.pi*zCap j)^ell*Real.exp (-Real.pi*dampingCap j*s) :=
      mul_le_mul (mul_le_mul hl hp (by positivity) (lambdaCap_nonneg _)) hex
        (norm_nonneg _) (mul_nonneg (lambdaCap_nonneg _) (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _))
    _ = _ := by ring

noncomputable def atomicCoefficient (j : Fin 7) : ℂ := if j.val=0 then Pcoeff 0 else 2*Pcoeff j.val
lemma atomicCoefficient_norm (j : Fin 7) : ‖atomicCoefficient j‖ = atomMass j := by
  fin_cases j <;> norm_num [atomicCoefficient,atomMass,norm_mul,Pcoeff_norm,coeffMass]

lemma sharp_atomic_bound (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖Pcoeff 0*kernelMoment ell s 0+
      ∑ j ∈ Finset.Icc 1 6, 2*Pcoeff j*kernelMoment ell s ((j:ℝ)/6)‖ ≤
      ∑ j : Fin 7, atomL j s*(Real.pi*zCap j)^ell := by
  have he : Pcoeff 0*kernelMoment ell s 0+
      ∑ j ∈ Finset.Icc 1 6, 2*Pcoeff j*kernelMoment ell s ((j:ℝ)/6) =
      ∑ j : Fin 7, atomicCoefficient j*kernelMoment ell s ((j.val:ℝ)/6) := by
    norm_num [Fin.sum_univ_succ,Finset.sum_Icc_succ_top,atomicCoefficient]
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,atomicCoefficient_norm]
  have hh := mul_le_mul_of_nonneg_left (kernelMoment_endpoint_bound j ell hs)
    (by fin_cases j <;> norm_num [atomMass] : 0 ≤ atomMass j)
  convert hh using 1
  unfold atomL
  ring


theorem sharp_moment_bound (p : CardinalData) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |K p ell s| ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6, densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell)
      +|p.C| *(∑ j : Fin 7, atomL j s*(Real.pi*zCap j)^ell) := by
  have hatom : ‖(p.C:ℂ)*(Pcoeff 0*kernelMoment ell s 0+
      ∑ j ∈ Finset.Icc 1 6, 2*Pcoeff j*kernelMoment ell s ((j:ℝ)/6))‖ ≤
      |p.C| *(∑ j : Fin 7, atomL j s*(Real.pi*zCap j)^ell) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sharp_atomic_bound ell hs) (abs_nonneg _)
  have hsum : ‖∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      density p j t*kernelMoment ell s t‖ ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6, densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell) := by
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_assoc] using sharp_integral_piece_bound p j ell hs
  unfold K
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))

end SharpPlanar

namespace SharpPlanar

lemma pieceMass_antitone (j : Fin 6) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    pieceMass j t ≤ pieceMass j s := by
  have ht : 0 ≤ t := hs.trans hst
  unfold pieceMass
  split_ifs with htz hsz hsz
  · rfl
  · exfalso
    have hz : slopeCap j*s=0 := by
      apply le_antisymm
      · calc
          _ ≤ slopeCap j*t := mul_le_mul_of_nonneg_left hst (slopeCap_nonneg _)
          _ = 0 := htz
      · exact mul_nonneg (slopeCap_nonneg _) hs
    exact hsz hz
  · exact min_le_left _ _
  · apply min_le_min_left
    apply one_div_le_one_div_of_le
    · have hh : 0 < slopeCap j*s := lt_of_le_of_ne (mul_nonneg (slopeCap_nonneg _) hs) (Ne.symm hsz)
      simpa only [mul_assoc] using mul_pos Real.pi_pos hh
    · exact mul_le_mul_of_nonneg_left hst (mul_nonneg Real.pi_pos.le (slopeCap_nonneg _))

lemma pieceL_nonneg (j : Fin 6) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pieceL j s := by
  exact mul_nonneg (mul_nonneg (lambdaCap_nonneg _) (Real.exp_pos _).le) (pieceMass_nonneg j hs)
lemma atomL_nonneg (j : Fin 7) (s : ℝ) : 0 ≤ atomL j s := by
  unfold atomL
  apply mul_nonneg _ (Real.exp_pos _).le
  apply mul_nonneg _ (lambdaCap_nonneg _)
  fin_cases j <;> norm_num [atomMass]

lemma pieceL_shift_bound (j : Fin 6) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pieceL j (s+t) ≤ Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*t)*pieceL j s := by
  have hm := pieceMass_antitone j hs (show s ≤ s+t by linarith)
  unfold pieceL
  rw [mul_add,Real.exp_add]
  calc
    _ ≤ lambdaCap ⟨j.val,by omega⟩*(Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
        Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*t))*pieceMass j s := by
      exact mul_le_mul_of_nonneg_left hm (mul_nonneg (lambdaCap_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    _ = _ := by ring

lemma atomL_shift (j : Fin 7) (s t : ℝ) :
    atomL j (s+t) = Real.exp (-Real.pi*dampingCap j*t)*atomL j s := by
  unfold atomL
  rw [mul_add,Real.exp_add]
  ring

lemma pieceL_period_bound (j : Fin 6) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    pieceL j (s+12*k) ≤ (Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩))^k*pieceL j s := by
  have hh := pieceL_shift_bound j hs (by positivity : (0:ℝ) ≤ 12*k)
  convert hh using 1
  rw [← Real.exp_nat_mul]
  congr 2
  ring

end SharpPlanar

namespace SharpPlanar
open IntegerBasis

lemma pi_fine : (314159/100000:ℝ) < Real.pi ∧ Real.pi < 31416/10000 := by
  constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
lemma b_fine : (86602/100000:ℝ) < b ∧ b < 86603/100000 := by
  constructor <;> nlinarith [b_pos,b_sq]
open IntegerBasis
noncomputable def pieceBase : Fin 6 → ℝ := ![469/1000000,7279/1000000,59165/1000000,219974/1000000,494744/1000000,828986/1000000]
lemma pieceBase_pos (j : Fin 6) : 0 < pieceBase j := by fin_cases j <;> norm_num [pieceBase]
lemma pieceBase_lt_one (j : Fin 6) : pieceBase j < 1 := by fin_cases j <;> norm_num [pieceBase]
lemma pieceBase_contains (j : Fin 6) :
    Real.exp (-(314159/100000:ℝ)*dampingCap ⟨j.val+1,by omega⟩) ≤ pieceBase j := by
  have hg : 0 ≤ (314159/100000:ℝ)*dampingCap ⟨j.val+1,by omega⟩ := by
    exact mul_nonneg (by norm_num) (dampingCap_pos _).le
  have hp := Real.sum_le_exp_of_nonneg hg 20
  rw [neg_mul,Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have ht : 1 ≤ pieceBase j * (∑ i ∈ Finset.range 20,
      ((314159/100000:ℝ)*dampingCap ⟨j.val+1,by omega⟩)^i/(i.factorial:ℝ)) := by
    fin_cases j <;> norm_num [pieceBase,dampingCap,Finset.sum_range_succ]
  exact ht.trans (mul_le_mul_of_nonneg_left hp (pieceBase_pos j).le)

lemma decay_pieceBase (j : Fin 6) (n : ℕ) :
    Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*n) ≤ pieceBase j^n := by
  have he : Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩) ≤ pieceBase j :=
    (Real.exp_le_exp.mpr (by nlinarith [pi_fine,(dampingCap_pos ⟨j.val+1,by omega⟩)])).trans
      (pieceBase_contains j)
  rw [mul_comm _ (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he n

noncomputable def massRational (j : Fin 6) (n : ℕ) : ℝ :=
  if slopeCap j*(n:ℝ)=0 then 1/6 else min (1/6) (1/((314159/100000:ℝ)*slopeCap j*n))
lemma massRational_nonneg (j : Fin 6) (n : ℕ) : 0 ≤ massRational j n := by
  have hs := slopeCap_nonneg j
  unfold massRational
  split_ifs <;> positivity
lemma pieceMass_le (j : Fin 6) (n : ℕ) : pieceMass j n ≤ massRational j n := by
  unfold pieceMass massRational
  split_ifs with hz
  · rfl
  · apply min_le_min_left
    have hpos : 0 < slopeCap j*(n:ℝ) := lt_of_le_of_ne (mul_nonneg (slopeCap_nonneg j) (Nat.cast_nonneg n)) (Ne.symm hz)
    apply one_div_le_one_div_of_le
    · nlinarith
    · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right pi_fine.1.le hpos.le

end SharpPlanar
end OAI


namespace OAI

/-!
# Direct spectral estimates

The norm of the direct spectral kernel gives derivative bounds for cardinal functions.
-/

namespace SharpPlanar
open MeasureTheory Set IntegerBasis
open scoped BigOperators
lemma directKernel_norm (ell : ℕ) (s t : ℝ) :
    ‖directKernel ell s t‖=(Real.pi*|t|)^ell := by
  unfold directKernel
  rw [norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp]
  have he : (Complex.I*Real.pi*(t:ℂ)*s).re=0 := by simp
  rw [he,Real.exp_zero,mul_one]
lemma direct_piece_bound (p : CardinalData) (j : Fin 6) (ell : ℕ) (s : ℝ) :
    ‖∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, density p j.val t*directKernel ell s t‖ ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*densityCap j/6*(Real.pi*((j.val:ℝ)+1)/6)^ell := by
  have hlen : ((j.val:ℝ)+1)/6-(j.val:ℝ)/6=1/6 := by ring
  have hlu : (j.val:ℝ)/6 ≤ ((j.val:ℝ)+1)/6 := by linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (j.val:ℝ)/6) (b := ((j.val:ℝ)+1)/6)
    (C := (|p.c₀|+|p.d₀|+‖p.x‖)*densityCap j*(Real.pi*((j.val:ℝ)+1)/6)^ell)
    (f := fun t => density p j.val t*directKernel ell s t) (fun t ht => by
      have ht' : t ∈ Set.Icc ((j.val:ℝ)/6) (((j.val:ℝ)+1)/6) :=
        uIcc_of_le hlu ▸ Set.uIoc_subset_uIcc ht
      have ht0 : 0≤t := (by positivity : (0:ℝ)≤(j.val:ℝ)/6).trans ht'.1
      rw [norm_mul,directKernel_norm,abs_of_nonneg ht0]
      have hd:=piece_density_bound p j ht'
      have hk : (Real.pi*t)^ell≤(Real.pi*((j.val:ℝ)+1)/6)^ell := by
        apply pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le ht0)
        nlinarith [Real.pi_pos,ht'.2]
      have h:=mul_le_mul hd hk (by positivity : 0≤(Real.pi*t)^ell)
        (mul_nonneg (densityCap_nonneg j) (by positivity))
      simpa only [mul_comm (densityCap j) (|p.c₀|+|p.d₀|+‖p.x‖)] using h)
  rw [hlen,abs_of_nonneg (by norm_num : (0:ℝ)≤1/6)] at hh
  convert hh using 1; ring
lemma direct_positive_bound (x : X) (ell : ℕ) (s : ℝ) :
    |cardinalSeries (positiveData x) ell s| ≤
      ‖x‖*(∑ j : Fin 6,densityCap j/6*(Real.pi*((j.val:ℝ)+1)/6)^ell) := by
  have he := directDensity_series (positiveData x) ell s
  have he' : cardinalSeries (positiveData x) ell s=
      (∑ j ∈ Finset.range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        density (positiveData x) j t*directKernel ell s t).re := by
    rw [he]
    simp only [cardinalSeries,positiveData,zero_mul,zero_add]
  rw [he']
  apply (Complex.abs_re_le_norm _).trans
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [positiveData,abs_zero,zero_add,mul_div_assoc,mul_assoc] using
    direct_piece_bound (positiveData x) j ell s
end SharpPlanar

end OAI


namespace OAI

/-!
# Spectral derivative bounds

Monotone spectral envelopes bound the cardinal functions and their Fourier kernels.
The estimates follow *A sharp Fourier certificate for planar circle packing*
(OpenAI, 2026).
-/

namespace SharpPlanar
open IntegerBasis
open scoped BigOperators
lemma pieceL_antitone (j : Fin 6) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    pieceL j t ≤ pieceL j s := by
  have he : Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*(t-s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hh := mul_nonneg (mul_nonneg Real.pi_pos.le (dampingCap_pos ⟨j.val+1,by omega⟩).le) (sub_nonneg.mpr hst)
    nlinarith
  have hh:=pieceL_shift_bound j hs (sub_nonneg.mpr hst)
  rw [add_sub_cancel] at hh
  exact hh.trans (by nlinarith [pieceL_nonneg j hs])
lemma atomL_antitone (j : Fin 7) {s t : ℝ} (hst : s ≤ t) : atomL j t ≤ atomL j s := by
  unfold atomL
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_pos Real.pi_pos (dampingCap_pos j)]
  · exact mul_nonneg (by fin_cases j <;> norm_num [atomMass]) (lambdaCap_nonneg _)
noncomputable def directEnvelope (ell : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j/6*(Real.pi*((j.val:ℝ)+1)/6)^ell
noncomputable def transformEnvelope (ell : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin 6,densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell
noncomputable def atomicEnvelope (ell : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin 7,atomL j s*(Real.pi*zCap j)^ell
lemma directEnvelope_nonneg (ell : ℕ) : 0 ≤ directEnvelope ell := by
  apply Finset.sum_nonneg; intro j _
  exact mul_nonneg (div_nonneg (densityCap_nonneg j) (by norm_num)) (by positivity)
lemma transformEnvelope_nonneg (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ transformEnvelope ell s := by
  apply Finset.sum_nonneg; intro j _
  exact mul_nonneg (mul_nonneg (densityCap_nonneg _) (pieceL_nonneg _ hs))
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
lemma atomicEnvelope_nonneg (ell : ℕ) (s : ℝ) : 0 ≤ atomicEnvelope ell s := by
  apply Finset.sum_nonneg; intro j _
  exact mul_nonneg (atomL_nonneg _ _) (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
lemma transformEnvelope_antitone (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    transformEnvelope ell t ≤ transformEnvelope ell s := by
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pieceL_antitone j hs hst)
    (densityCap_nonneg _)) (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
lemma atomicEnvelope_antitone (ell : ℕ) {s t : ℝ} (hst : s ≤ t) :
    atomicEnvelope ell t ≤ atomicEnvelope ell s := by
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_right (atomL_antitone j hst)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
lemma Pmoment_norm_bound (ell : ℕ) (s : ℝ) : |Pmoment ell s| ≤ 25*Real.pi^ell := by
  have he : Pmoment ell s=(∑ j : Fin 7,atomicCoefficient j*directKernel ell s ((j.val:ℝ)/6)).re := by
    norm_num [Pmoment,atomicCoefficient,directKernel,Fin.sum_univ_succ,Finset.sum_Icc_succ_top]
    ring
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : Fin 7,atomMass j*Real.pi^ell := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_mul,atomicCoefficient_norm,directKernel_norm,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left
      · apply pow_le_pow_left₀ (by positivity)
        have hj : (j.val:ℝ) ≤ 6 := by exact_mod_cast (by omega : j.val ≤ 6)
        nlinarith [Real.pi_pos]
      · fin_cases j <;> norm_num [atomMass]
    _=25*Real.pi^ell := by rw [← Finset.sum_mul]; norm_num [atomMass,Fin.sum_univ_succ]
lemma direct_spectral_bound (p : CardinalData) (ell : ℕ) (s : ℝ) :
    |cardinalSeries p ell s| ≤ 
      |p.C| *25*Real.pi^ell+(|p.c₀|+|p.d₀|+‖p.x‖)*directEnvelope ell := by
  have he:=directDensity_series p ell s
  have he' : cardinalSeries p ell s=p.C*Pmoment ell s+
    (∑ j ∈ Finset.range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
      density p j t*directKernel ell s t).re := by
    rw [he]; unfold cardinalSeries; ring
  rw [he']
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Pmoment_norm_bound ell s) (abs_nonneg _)
  · apply (Complex.abs_re_le_norm _).trans
    rw [← Fin.sum_univ_eq_sum_range]
    apply (norm_sum_le _ _).trans
    unfold directEnvelope
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    simpa only [mul_div_assoc,mul_assoc] using direct_piece_bound p j ell s
lemma direct_envelope_coarse (ell : ℕ) : directEnvelope ell ≤ 
    (∑ j : Fin 6,densityCap j/6)*Real.pi^ell := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left
  · apply pow_le_pow_left₀ (by positivity)
    have hj : (j.val:ℝ)+1 ≤ 6 := by exact_mod_cast (by omega : j.val+1 ≤ 6)
    nlinarith [Real.pi_pos]
  · exact div_nonneg (densityCap_nonneg _) (by norm_num)
end SharpPlanar

end OAI

namespace OAI

namespace SharpPlanar
open IntegerBasis
noncomputable def atomBase : Fin 7 → ℝ := ![1/10000,469/1000000,7279/1000000,59165/1000000,219974/1000000,494744/1000000,828986/1000000]
lemma atomBase_pos (j : Fin 7) : 0<atomBase j := by fin_cases j <;> norm_num [atomBase]
lemma atomBase_lt_one (j : Fin 7) : atomBase j<1 := by fin_cases j <;> norm_num [atomBase]
lemma atomBase_contains (j : Fin 7) : Real.exp (-(314159/100000:ℝ)*dampingCap j) ≤ atomBase j := by
  rcases j with ⟨_ | k, hk⟩
  · have hp := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤314159/100000) (dampingCap_pos 0).le) 30
    rw [neg_mul, Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have ht : 1 ≤ atomBase 0 * (∑ i ∈ Finset.range 30, ((314159/100000:ℝ) * dampingCap 0)^i / (i.factorial:ℝ)) := by
      norm_num [atomBase, dampingCap, Finset.sum_range_succ]
    exact ht.trans (mul_le_mul_of_nonneg_left hp (atomBase_pos 0).le)
  · have hk6 : k < 6 := by omega
    have hEq : atomBase ⟨k + 1, hk⟩ = pieceBase ⟨k, hk6⟩ := by interval_cases k <;> rfl
    rw [hEq]; exact pieceBase_contains ⟨k, hk6⟩
lemma decay_atomBase (j : Fin 7) (n : ℕ) :
    Real.exp (-Real.pi*dampingCap j*n) ≤ atomBase j^n := by
  have he : Real.exp (-Real.pi*dampingCap j)≤atomBase j :=
    (Real.exp_le_exp.mpr (by nlinarith [pi_fine,dampingCap_pos j])).trans (atomBase_contains j)
  rw [mul_comm _ (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he n
end SharpPlanar
end OAI


namespace OAI

/-!
# Rational Fourier envelopes

Explicit rational majorants control the direct and transformed spectral envelopes
at integral and half-integral radii.
-/

namespace SharpPlanar
open IntegerBasis
open scoped BigOperators
noncomputable def piUpper : ℝ := 31416/10000
lemma piUpper_pos : 0<piUpper := by norm_num [piUpper]
lemma pi_le_upper : Real.pi ≤ piUpper := pi_fine.2.le
noncomputable def pieceIntCap (j : Fin 6) (n : ℕ) : ℝ :=
  lambdaCap ⟨j.val,by omega⟩*pieceBase j^n*massRational j n
noncomputable def atomIntCap (j : Fin 7) (n : ℕ) : ℝ :=
  atomMass j*lambdaCap j*atomBase j^n
lemma pieceIntCap_nonneg (j : Fin 6) (n : ℕ) : 0 ≤ pieceIntCap j n := by
  exact mul_nonneg (mul_nonneg (lambdaCap_nonneg _) (pow_nonneg (pieceBase_pos j).le n)) (massRational_nonneg _ _)
lemma atomIntCap_nonneg (j : Fin 7) (n : ℕ) : 0 ≤ atomIntCap j n := by
  exact mul_nonneg (mul_nonneg (by fin_cases j <;> norm_num [atomMass]) (lambdaCap_nonneg _)) (pow_nonneg (atomBase_pos j).le n)
lemma pieceL_le_intCap (j : Fin 6) (n : ℕ) : pieceL j n ≤ pieceIntCap j n := by
  exact mul_le_mul (mul_le_mul_of_nonneg_left (decay_pieceBase j n) (lambdaCap_nonneg _))
    (pieceMass_le j n) (pieceMass_nonneg _ (Nat.cast_nonneg n))
      (mul_nonneg (lambdaCap_nonneg _) (pow_nonneg (pieceBase_pos j).le n))
lemma atomL_le_intCap (j : Fin 7) (n : ℕ) : atomL j n ≤ atomIntCap j n := by
  exact mul_le_mul_of_nonneg_left (decay_atomBase j n)
    (mul_nonneg (by fin_cases j <;> norm_num [atomMass]) (lambdaCap_nonneg _))
noncomputable def directRational (ell : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j/6*(piUpper*((j.val:ℝ)+1)/6)^ell
noncomputable def transformRational (ell n : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j*pieceIntCap j n*(piUpper*zCap ⟨j.val,by omega⟩)^ell
noncomputable def atomicRational (ell n : ℕ) : ℝ :=
  ∑ j : Fin 7,atomIntCap j n*(piUpper*zCap j)^ell
lemma directEnvelope_le_rat (ell : ℕ) : directEnvelope ell ≤ directRational ell := by
  apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left
  · apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_le_upper (by positivity)) (by norm_num)
  · exact div_nonneg (densityCap_nonneg _) (by norm_num)
lemma transformEnvelope_le_rat (ell n : ℕ) : transformEnvelope ell n ≤ transformRational ell n := by
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pieceL_le_intCap j n) (densityCap_nonneg _))
    (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (zCap_nonneg _))
      (mul_le_mul_of_nonneg_right pi_le_upper (zCap_nonneg _)) ell)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
    (mul_nonneg (densityCap_nonneg _) (pieceIntCap_nonneg _ _))
lemma atomicEnvelope_le_rat (ell n : ℕ) : atomicEnvelope ell n ≤ atomicRational ell n := by
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul (atomL_le_intCap j n)
    (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (zCap_nonneg _))
      (mul_le_mul_of_nonneg_right pi_le_upper (zCap_nonneg _)) ell)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
    (atomIntCap_nonneg _ _)
noncomputable def taylorEnvelope (ell n : ℕ) : ℝ :=
  80*piUpper^ell+(23:ℝ)/10*transformRational ell n+(17:ℝ)/1000*atomicRational ell n
noncomputable def halfBase : Fin 6 → ℝ := ![21657/1000000,85318/1000000,243240/1000000,469014/1000000,703381/1000000,910487/1000000]
lemma halfBase_pos (j : Fin 6) : 0<halfBase j := by fin_cases j <;> norm_num [halfBase]
lemma halfBase_contains (j : Fin 6) :
    Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩/2) ≤ halfBase j := by
  have hh:=decay_pieceBase j 1
  norm_num only [Nat.cast_one,mul_one,pow_one] at hh
  have hs : Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩/2)^2 ≤ pieceBase j := by
    rw [← Real.exp_nat_mul]
    convert hh using 1; congr 1; ring
  have hb : pieceBase j ≤ halfBase j^2 := by fin_cases j <;> norm_num [pieceBase,halfBase]
  nlinarith [halfBase_pos j]
noncomputable def halfMass (j : Fin 6) : ℝ :=
  if slopeCap j=0 then 1/6 else min (1/6) (2/((314159/100000:ℝ)*slopeCap j))
lemma halfMass_nonneg (j : Fin 6) : 0 ≤ halfMass j := by
  fin_cases j <;> norm_num [halfMass,slopeCap]
lemma pieceMass_half (j : Fin 6) : pieceMass j (1/2) ≤ halfMass j := by
  unfold pieceMass halfMass
  by_cases hz : slopeCap j=0
  · simp [hz]
  · norm_num only [hz,ite_false,mul_eq_zero,one_div_ne_zero,OfNat.ofNat_ne_zero,false_or]
    apply min_le_min_left
    have hs : 0<slopeCap j := lt_of_le_of_ne (slopeCap_nonneg j) (Ne.symm hz)
    have hp:=one_div_le_one_div_of_le (by positivity : (0:ℝ)<(314159/100000)*slopeCap j/2)
      (show (314159/100000:ℝ)*slopeCap j/2 ≤ Real.pi*slopeCap j*(1/2) by nlinarith [pi_fine.1])
    convert hp using 1; field_simp
noncomputable def halfCap (j : Fin 6) : ℝ := lambdaCap ⟨j.val,by omega⟩*halfBase j*halfMass j
lemma pieceL_half (j : Fin 6) : pieceL j (1/2) ≤ halfCap j := by
  unfold pieceL halfCap
  have hb:=halfBase_contains j
  have hb' : Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*(1/2)) ≤ halfBase j := by
    convert hb using 1; congr 1; ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb' (lambdaCap_nonneg _)) (pieceMass_half j)
    (pieceMass_nonneg _ (by norm_num)) (mul_nonneg (lambdaCap_nonneg _) (halfBase_pos j).le)
noncomputable def halfTransform (ell : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j*halfCap j*(piUpper*zCap ⟨j.val,by omega⟩)^ell
lemma transformEnvelope_le_half (ell : ℕ) : transformEnvelope ell (1/2) ≤ halfTransform ell := by
  apply Finset.sum_le_sum; intro j _
  have hb : 0 ≤ halfCap j := mul_nonneg (mul_nonneg (lambdaCap_nonneg _) (halfBase_pos j).le) (halfMass_nonneg j)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pieceL_half j) (densityCap_nonneg _))
    (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (zCap_nonneg _))
      (mul_le_mul_of_nonneg_right pi_le_upper (zCap_nonneg _)) ell)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg _)) _)
    (mul_nonneg (densityCap_nonneg _) hb)
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open Finset

noncomputable def bernsteinWeight (d k : ℕ) (v : ℝ) : ℝ :=
  (d.choose k : ℝ) * v^k * (1-v)^(d-k)
noncomputable def powerToBernstein (d : ℕ) (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ range (k+1), (k.choose r : ℝ) / (d.choose r : ℝ) * T r

lemma choose_ratio_identity {d k r : ℕ} (hr : r ≤ d) (hk : r ≤ k) :
    (k.choose r : ℝ) / (d.choose r : ℝ) * (d.choose k : ℝ) =
      ((d-r).choose (k-r) : ℝ) := by
  have hden : (d.choose r : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hr
  have he : (d.choose k : ℝ) * (k.choose r : ℝ) =
      (d.choose r : ℝ) * ((d-r).choose (k-r) : ℝ) := by
    exact_mod_cast Nat.choose_mul hk
  rw [div_mul_eq_mul_div,div_eq_iff hden]
  simpa [mul_comm] using he

lemma monomial_bernstein {d r : ℕ} (hr : r ≤ d) (v : ℝ) :
    (∑ k ∈ Ico r (d+1), (k.choose r : ℝ) / (d.choose r : ℝ) *
      bernsteinWeight d k v) = v^r := by
  rw [sum_Ico_eq_sum_range]
  have hs : d+1-r = d-r+1 := by omega
  rw [hs]
  trans v^r * (∑ k ∈ range (d-r+1), v^k * (1-v)^(d-r-k) * ((d-r).choose k : ℝ))
  · rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hrk : r+k-r = k := by omega
    have hsub : d-(r+k) = d-r-k := by omega
    unfold bernsteinWeight
    rw [← mul_assoc,← mul_assoc,choose_ratio_identity hr (Nat.le_add_right r k),hrk,hsub,pow_add]
    ring
  · rw [← add_pow]
    simp

lemma bernstein_identity (d : ℕ) (T : ℕ → ℝ) (v : ℝ) :
    (∑ r ∈ range (d+1), T r * v^r) =
      ∑ k ∈ range (d+1), powerToBernstein d T k * bernsteinWeight d k v := by
  unfold powerToBernstein
  simp_rw [sum_mul]
  have hswap := sum_Ico_Ico_comm 0 (d+1)
    (fun r k => (k.choose r : ℝ) / (d.choose r : ℝ) * T r * bernsteinWeight d k v)
  simp only [Nat.Ico_zero_eq_range] at hswap
  rw [← hswap]
  apply sum_congr rfl
  intro r hr
  have hrd : r ≤ d := by simpa only [mem_range,Nat.lt_succ_iff] using hr
  rw [← monomial_bernstein hrd v,mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

lemma bernsteinWeight_nonneg {v : ℝ} (hv : v ∈ Set.Icc 0 1) (d k : ℕ) :
    0 ≤ bernsteinWeight d k v := by
  unfold bernsteinWeight
  have : 0 ≤ 1-v := sub_nonneg.mpr hv.2
  have hv0 : 0 ≤ v := hv.1
  positivity
lemma sum_bernsteinWeight (d : ℕ) (v : ℝ) :
    (∑ k ∈ range (d+1), bernsteinWeight d k v) = 1 := by
  have h := add_pow v (1-v) d
  simp only [add_sub_cancel,one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro k hk
  unfold bernsteinWeight
  ring


lemma bernstein_lower {d : ℕ} {T : ℕ → ℝ} {a v : ℝ}
    (hv : v ∈ Set.Icc 0 1)
    (hB : ∀ k ∈ range (d+1), a ≤ powerToBernstein d T k) :
    a ≤ ∑ r ∈ range (d+1), T r * v^r := by
  rw [bernstein_identity]
  calc
    a = ∑ k ∈ range (d+1), a * bernsteinWeight d k v := by rw [← mul_sum,sum_bernsteinWeight,mul_one]
    _ ≤ _ := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hB k hk) (bernsteinWeight_nonneg hv d k)

end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open scoped BigOperators
open Set
lemma jet_iteratedDeriv {J : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s) (ell : ℕ) :
    iteratedDeriv ell (J 0)=J ell := by
  induction ell with
  | zero => rfl
  | succ ell ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    exact (hJ ell s).deriv
lemma jet_contDiff {J : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s) : ContDiff ℝ (⊤ : ℕ∞) (J 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro ell _
  rw [jet_iteratedDeriv hJ]
  exact fun s => (hJ ell s).differentiableAt
noncomputable def jetTaylor (J : ℕ → ℝ → ℝ) (n : ℕ) (m u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), J k m/(k.factorial:ℝ)*u^k
lemma jetTaylor_zero (J : ℕ → ℝ → ℝ) (m u : ℝ) : jetTaylor J 0 m u=J 0 m := by
  simp [jetTaylor]
lemma jetTaylor_at_zero (J : ℕ → ℝ → ℝ) (n : ℕ) (m : ℝ) : jetTaylor J n m 0=J 0 m := by
  unfold jetTaylor
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hb0; simp [zero_pow hb0]
  · simp
lemma jetTaylor_eq_within {J : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s)
    {m u : ℝ} (hu : u≠0) (n : ℕ) :
    taylorWithinEval (J 0) n (uIcc m (m+u)) m (m+u)=jetTaylor J n m u := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by intro he; apply hu; linarith))
    ((jet_contDiff hJ).of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))).contDiffAt (left_mem_uIcc),jet_iteratedDeriv hJ]
  simp only [add_sub_cancel_left,smul_eq_mul]
  ring

lemma jetTaylor_error {J : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s)
    (n : ℕ) (m u M : ℝ)
    (hM : ∀ s ∈ uIcc m (m+u), |J (n+1) s| ≤ M) :
    |J 0 (m+u)-jetTaylor J n m u| ≤ M*|u|^(n+1)/((n+1).factorial:ℝ) := by
  by_cases hu : u=0
  · subst u; simp [jetTaylor_at_zero]
  obtain ⟨s,hs,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := J 0) (n := n) (x₀ := m) (x := m+u) (by intro he; apply hu; linarith : m≠m+u)
    (((jet_contDiff hJ).of_le (by exact_mod_cast (le_top : ((n+1):ℕ∞) ≤ ⊤))).contDiffOn)
  rw [jetTaylor_eq_within hJ hu,jet_iteratedDeriv hJ,add_sub_cancel_left] at he
  rw [he,abs_div,abs_mul,abs_pow,abs_of_pos (show 0 < ((n+1).factorial:ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM s ⟨hs.1.le,hs.2.le⟩)
    (pow_nonneg (abs_nonneg u) _)) (Nat.cast_nonneg _)
noncomputable def jetPartial (J : ℕ → ℝ → ℝ) (q : ℕ) (m u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range q, J k m/(k.factorial:ℝ)*u^k
lemma jetPartial_succ (J : ℕ → ℝ → ℝ) (n : ℕ) (m u : ℝ) :
    jetPartial J (n+1) m u=jetTaylor J n m u := rfl
lemma jetPartial_error {J : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s)
    (q : ℕ) (m u M : ℝ)
    (hM : ∀ s ∈ uIcc m (m+u), |J q s| ≤ M) :
    |J 0 (m+u)-jetPartial J q m u| ≤ M*|u|^q/(q.factorial:ℝ) := by
  cases q with
  | zero => simpa [jetPartial] using hM (m+u) right_mem_uIcc
  | succ n => exact jetTaylor_error hJ n m u M hM
noncomputable def deletedPolynomial (T : ℕ → ℝ → ℝ) (ν d : ℕ) (m u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d+1), T (r+ν) m/((r+ν).factorial:ℝ)*u^r
lemma jetPartial_split (T : ℕ → ℝ → ℝ) (ν d : ℕ) (m u : ℝ) :
    jetPartial T (ν+(d+1)) m u=jetPartial T ν m u+u^ν*deletedPolynomial T ν d m u := by
  unfold jetPartial deletedPolynomial
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.add_comm ν r,pow_add]
  ring
lemma jetPartial_sub (J T : ℕ → ℝ → ℝ) (q : ℕ) (m u : ℝ) :
    jetPartial (fun ell s => J ell s-T ell s) q m u=
      jetPartial J q m u-jetPartial T q m u := by
  simp only [jetPartial,sub_div,sub_mul,Finset.sum_sub_distrib]

lemma deletedPolynomial_error {J T : ℕ → ℝ → ℝ}
    (hJ : ∀ ell s, HasDerivAt (J ell) (J (ell+1) s) s)
    (hT : ∀ ell s, HasDerivAt (T ell) (T (ell+1) s) s)
    (ν d : ℕ) (m u E R : ℝ)
    (hj : ∀ k<ν, J k m=0)
    (hE : ∀ s ∈ uIcc m (m+u), |J ν s-T ν s|≤E)
    (hR : ∀ s ∈ uIcc m (m+u), |T (ν+(d+1)) s|≤R) :
    |J 0 (m+u)-u^ν*deletedPolynomial T ν d m u| ≤
      E*|u|^ν/(ν.factorial:ℝ)+R*|u|^(ν+(d+1))/((ν+(d+1)).factorial:ℝ) := by
  have hp : jetPartial J ν m u=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [hj k (Finset.mem_range.mp hk)]
  have hd := jetPartial_error (fun ell s => (hJ ell s).sub (hT ell s)) ν m u E hE
  have ht := jetPartial_error hT (ν+(d+1)) m u R hR
  change |J 0 (m+u)-T 0 (m+u)-jetPartial (fun ell s => J ell s-T ell s) ν m u| ≤ _ at hd
  rw [jetPartial_sub,hp,zero_sub] at hd
  rw [jetPartial_split] at ht
  calc
    _ = |((J 0 (m+u)-T 0 (m+u))- -jetPartial T ν m u)+
        (T 0 (m+u)-(jetPartial T ν m u+u^ν*deletedPolynomial T ν d m u))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hd ht)
end SharpPlanar

end OAI

/-!
# Fast 56-node Fejér half-gap sign certification engine

Intended to be combined with `Cardinal`, `Nodes`, `Entire`, `KernelDerivative`,
`Quadrature80`, `FastCBBox`, `Grid80`, `FastDensityBounds`, `CanonicalRows` (trimmed),
`DirectBounds`, `Envelopes`, `AtomTail` (base), `RationalBounds`, `BernsteinSign`, `TaylorControl`.
-/

namespace OAI.SharpPlanar.HalfGapFast

open scoped BigOperators
open MeasureTheory Complex
open OAI.SharpPlanar OAI.SharpPlanar.IntegerBasis
  OAI.SharpPlanar.FastBall OAI.SharpPlanar.FastGrid

-- Exact 21-node approx table matching `A` in `OMA.R_mo_454107_R2_H2_R1` (scaled by 10^7)
def approxRaw : ℕ → ℤ × ℤ × ℤ × ℤ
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
  | _ => (0, 0, 0, 0)

def approxNodes : List ℕ :=
  [1, 3, 4, 7, 9, 12, 13, 15, 16, 19, 21, 24, 25, 27, 28, 31, 33, 36, 37, 39, 40]

def approxNodesFinset : Finset ℕ := approxNodes.toFinset

def approxCInt (a : Bool) (n : ℕ) : ℤ :=
  if a then (approxRaw n).2.2.1 else (approxRaw n).1

def approxDInt (a : Bool) (n : ℕ) : ℤ :=
  if a then (approxRaw n).2.2.2 else (approxRaw n).2.1

noncomputable def approxC (a : Bool) (n : ℕ) : ℝ :=
  if n = 0 then (if a then 0 else 1) else (approxCInt a n : ℝ) / (10 : ℝ) ^ 7

noncomputable def approxD (a : Bool) (n : ℕ) : ℝ :=
  if n = 0 then (if a then -46 / 125 else 11 / 25) else (approxDInt a n : ℝ) / (10 : ℝ) ^ 7

lemma approxRaw_zero_of_not_mem {n : ℕ} (hn : n ∉ approxNodes) : approxRaw n = (0, 0, 0, 0) := by
  by_cases h40 : n ≤ 40
  · have hfin : ∀ k : Fin 41, k.val ∉ approxNodes → approxRaw k.val = (0, 0, 0, 0) := by decide +kernel
    exact hfin ⟨n, by omega⟩ hn
  · unfold approxRaw
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
      first | omega | rfl

lemma approxCInt_zero_of_not_mem (a : Bool) {n : ℕ} (hn : n ∉ approxNodes) : approxCInt a n = 0 := by
  unfold approxCInt; rw [approxRaw_zero_of_not_mem hn]; cases a <;> rfl

lemma approxDInt_zero_of_not_mem (a : Bool) {n : ℕ} (hn : n ∉ approxNodes) : approxDInt a n = 0 := by
  unfold approxDInt; rw [approxRaw_zero_of_not_mem hn]; cases a <;> rfl

lemma approxNodes_nodup : approxNodes.Nodup := by decide +kernel
lemma approxNodes_mem_node (n : ℕ) (hn : n ∈ approxNodes) : 0 < n ∧ n % 12 ∈ residues := by
  have h : ∀ k ∈ approxNodes, 0 < k ∧ k % 12 ∈ residues := by decide +kernel
  exact h n hn
lemma approxNodes_le40 (n : ℕ) (hn : n ∈ approxNodes) : n ≤ 40 := by
  have h : ∀ k ∈ approxNodes, k ≤ 40 := by decide +kernel
  exact h n hn

noncomputable def approxCoordFun (a : Bool) (ni : Node × Bool) : ℝ :=
  if ni.2 then (approxDInt a ni.1.val : ℝ) / (10 : ℝ) ^ 7
  else (approxCInt a ni.1.val : ℝ) / (10 : ℝ) ^ 7

lemma approxCoordFun_mem (a : Bool) : Memℓp (approxCoordFun a) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  apply summable_of_ne_finset_zero (s := (approxNodes.attach.map fun x => (⟨x.val, approxNodes_mem_node x.val x.prop⟩ : Node)).toFinset ×ˢ Finset.univ)
  intro ni hni
  have hnot : ni.1.val ∉ approxNodes := by
    intro hmem
    apply hni
    simp only [Finset.mem_product, Finset.mem_univ, and_true, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
    exact ⟨⟨ni.1.val, hmem⟩, Subtype.ext rfl⟩
  unfold approxCoordFun
  cases ni.2 <;> simp [approxCInt_zero_of_not_mem a hnot, approxDInt_zero_of_not_mem a hnot]

noncomputable def approxList (a : Bool) : X := ⟨approxCoordFun a, approxCoordFun_mem a⟩

lemma approxList_false (a : Bool) (n : Node) : approxList a (n, false) = (approxCInt a n.val : ℝ) / (10 : ℝ) ^ 7 := rfl
lemma approxList_true (a : Bool) (n : Node) : approxList a (n, true) = (approxDInt a n.val : ℝ) / (10 : ℝ) ^ 7 := rfl

noncomputable def approxData (a : Bool) : CardinalData :=
  if a then fixed₂ (approxList true) else fixed₁ (approxList false)

lemma approxList_norm_eq (a : Bool) :
    ‖approxList a‖ = (∑ n ∈ approxNodesFinset, ((approxCInt a n).natAbs + (approxDInt a n).natAbs : ℝ)) / (10 : ℝ) ^ 7 := by
  rw [X_norm]
  let S : Finset Node := (approxNodes.attach.map fun x => (⟨x.val, approxNodes_mem_node x.val x.prop⟩ : Node)).toFinset
  rw [tsum_eq_sum (s := S)]
  · have hbij : ∑ n ∈ S, (|approxList a (n, false)| + |approxList a (n, true)|) =
        ∑ m ∈ approxNodesFinset, (|(approxCInt a m : ℝ) / (10 : ℝ) ^ 7| + |(approxDInt a m : ℝ) / (10 : ℝ) ^ 7|) := by
      apply Finset.sum_nbij (fun n : Node => n.val)
      · intro n hn
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hn
        rcases hn with ⟨⟨k, hk⟩, hkn⟩
        have : n.val = k := congrArg Subtype.val hkn.symm
        simpa [approxNodesFinset, this] using hk
      · intro n1 _ n2 _ heq; exact Subtype.ext heq
      · intro m hm
        have hm' : m ∈ approxNodes := List.mem_toFinset.mp hm
        refine ⟨⟨m, approxNodes_mem_node m hm'⟩, ?_, rfl⟩
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨⟨m, hm'⟩, List.mem_attach _ _, rfl⟩
      · intro n _; rfl
    rw [hbij, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 7),
      abs_int_cast_natAbs, abs_int_cast_natAbs, add_div]
  · intro n hn
    have hnot : n.val ∉ approxNodes := by
      intro hmem; apply hn
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
      exact ⟨⟨n.val, hmem⟩, Subtype.ext rfl⟩
    simp [approxList_false, approxList_true, approxCInt_zero_of_not_mem a hnot, approxDInt_zero_of_not_mem a hnot]

lemma approx_coeff_mass (a : Bool) :
    |(approxData a).c₀| + |(approxData a).d₀| + ‖(approxData a).x‖ < (229 : ℝ) / 100 := by
  have hsum : ∀ b : Bool,
      (approxNodes.map fun n => (approxCInt b n).natAbs + (approxDInt b n).natAbs).sum ≤ 8120000 := by
    decide +kernel
  have hsum_eq : ∑ n ∈ approxNodesFinset, ((approxCInt a n).natAbs + (approxDInt a n).natAbs : ℝ) =
      ((approxNodes.map fun n => (approxCInt a n).natAbs + (approxDInt a n).natAbs).sum : ℝ) := by
    rw [approxNodesFinset, List.sum_toFinset _ approxNodes_nodup, Nat.cast_list_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro n _; simp [Function.comp_apply]
  have hbound : ‖approxList a‖ ≤ (8120000 : ℝ) / (10 : ℝ) ^ 7 := by
    rw [approxList_norm_eq, hsum_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hsum a
  cases a
  · simp only [approxData, fixed₁, Bool.false_eq_true, ite_false]; norm_num at hbound ⊢; linarith
  · simp only [approxData, fixed₂, ite_true]; norm_num at hbound ⊢; linarith

lemma approx_constant_bound (a : Bool) : |(approxData a).C| ≤ (17 : ℝ) / 1000 := by
  cases a <;> norm_num [approxData, fixed₁, fixed₂]

noncomputable def approxHJet (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (approxData a) ell s + K (approxData (!a)) ell s

lemma approxHJet_deriv (a : Bool) (ell : ℕ) (s : ℝ) :
    HasDerivAt (approxHJet a ell) (approxHJet a (ell + 1) s) s :=
  (cardinalSeries_hasDerivAt _ _ _).add (K_hasDerivAt _ _ _)

lemma approx_direct_bound (a : Bool) (ell : ℕ) (s : ℝ) :
    |cardinalSeries (approxData a) ell s| ≤ 80 * Real.pi ^ ell := by
  apply (direct_spectral_bound _ _ _).trans
  have h0 := pow_nonneg Real.pi_pos.le ell
  have hd := mul_le_mul_of_nonneg_left (direct_envelope_coarse ell)
    (show 0 ≤ |(approxData a).c₀| + |(approxData a).d₀| + ‖(approxData a).x‖ by positivity)
  have hm := approx_coeff_mass a
  have hc := approx_constant_bound a
  have hs : (∑ j : Fin 6, densityCap j / 6) = (47321 : ℝ) / 1500 := by
    norm_num [densityCap, densityNum, densityDen, Fin.sum_univ_succ]
  rw [hs] at hd
  nlinarith [mul_le_mul_of_nonneg_right hc h0, mul_le_mul_of_nonneg_right hm.le h0]

lemma approx_jet_rat (a : Bool) (ell n : ℕ) {s : ℝ} (hs : (n : ℝ) ≤ s) :
    |approxHJet a ell s| ≤ taylorEnvelope ell n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK := sharp_moment_bound (approxData (!a)) ell (hn0.trans hs)
  change |K (approxData (!a)) ell s| ≤
    (|(approxData (!a)).c₀| + |(approxData (!a)).d₀| + ‖(approxData (!a)).x‖) * transformEnvelope ell s +
    |(approxData (!a)).C| * atomicEnvelope ell s at hK
  have h1 := mul_le_mul (show |(approxData (!a)).c₀| + |(approxData (!a)).d₀| + ‖(approxData (!a)).x‖ ≤ (23 : ℝ) / 10 by
      linarith [approx_coeff_mass (!a)])
    ((transformEnvelope_antitone ell hn0 hs).trans (transformEnvelope_le_rat ell n))
    (transformEnvelope_nonneg ell (hn0.trans hs)) (by norm_num : (0 : ℝ) ≤ 23 / 10)
  have h2 := mul_le_mul (approx_constant_bound (!a))
    ((atomicEnvelope_antitone ell hs).trans (atomicEnvelope_le_rat ell n))
    (atomicEnvelope_nonneg ell s) (by norm_num : (0 : ℝ) ≤ 17 / 1000)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le pi_le_upper ell) (by norm_num : (0 : ℝ) ≤ 80)
  unfold approxHJet taylorEnvelope
  exact (abs_add_le _ _).trans (by linarith [approx_direct_bound a ell s])

-- Perturbation & Taylor caps for ‖cand - approx‖ < 6 / 10^5
lemma pert_zero_cap6 : (6 : ℝ) / 10 ^ 5 * (directRational 0 + transformRational 0 0) < 8 / 1000 := by
  norm_num [directRational, transformRational, pieceIntCap, massRational, piUpper,
    densityCap, densityNum, densityDen, lambdaCap, pieceBase, slopeCap, zCap, Fin.sum_univ_succ]
lemma pert_one_cap6 : (6 : ℝ) / 10 ^ 5 * (directRational 1 + halfTransform 1) < 22 / 1000 := by
  norm_num [directRational, halfTransform, halfCap, halfBase, halfMass, piUpper,
    densityCap, densityNum, densityDen, lambdaCap, slopeCap, zCap, Fin.sum_univ_succ]
lemma pert_two_cap6 : (6 : ℝ) / 10 ^ 5 * (directRational 2 + halfTransform 2) / 2 < 22 / 1000 := by
  norm_num [directRational, halfTransform, halfCap, halfBase, halfMass, piUpper,
    densityCap, densityNum, densityDen, lambdaCap, slopeCap, zCap, Fin.sum_univ_succ]
lemma pert_large_cap6 : (6 : ℝ) / 10 ^ 5 * (directRational 2 + transformRational 2 2) / 2 < 4 / 1000 := by
  norm_num [directRational, transformRational, pieceIntCap, massRational, piUpper,
    densityCap, densityNum, densityDen, lambdaCap, pieceBase, slopeCap, zCap, Fin.sum_univ_succ]

-- Complex analytic approx density + disk bounds (n <= 40, m <= 40 -> M <= 10^30 -> Fejér-56 err < 3e-12!)
noncomputable def approxComplexDensity (a : Bool) (j : ℕ) (t : ℂ) : ℂ :=
  (approxC a 0 : ℂ) * complexU 0 j t + (approxD a 0 : ℂ) * complexV 0 j t +
    ∑ n ∈ approxNodesFinset, ((approxC a n : ℂ) * complexU n j t + (approxD a n : ℂ) * complexV n j t)

lemma approxComplexDensity_real (a : Bool) (j : ℕ) (t : ℝ) :
    approxComplexDensity a j t = density (approxData a) j t := by
  unfold approxComplexDensity density
  let S : Finset Node := (approxNodes.attach.map fun x => (⟨x.val, approxNodes_mem_node x.val x.prop⟩ : Node)).toFinset
  have htsum : (∑' n : Node, (((approxData a).x (n, false) : ℂ) * u n.val j t +
      ((approxData a).x (n, true) : ℂ) * v n.val j t)) =
      ∑ n ∈ approxNodesFinset, ((approxC a n : ℂ) * complexU n j t + (approxD a n : ℂ) * complexV n j t) := by
    rw [tsum_eq_sum (s := S)]
    · apply Finset.sum_nbij (fun n : Node => n.val)
      · intro n hn
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hn
        rcases hn with ⟨⟨k, hk⟩, hkn⟩
        have : n.val = k := congrArg Subtype.val hkn.symm
        simpa [approxNodesFinset, this] using hk
      · intro n1 _ n2 _ heq; exact Subtype.ext heq
      · intro m hm
        have hm' : m ∈ approxNodes := List.mem_toFinset.mp hm
        refine ⟨⟨m, approxNodes_mem_node m hm'⟩, ?_, rfl⟩
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨⟨m, hm'⟩, List.mem_attach _ _, rfl⟩
      · intro n _
        have hne : n.val ≠ 0 := n.prop.1.ne'
        cases a <;> simp only [approxData, fixed₁, fixed₂, ite_true, Bool.false_eq_true, ite_false,
          approxList_false, approxList_true, approxC, approxD, hne, complexU_real, complexV_real]
    · intro n hn
      have hnot : n.val ∉ approxNodes := by
        intro hmem; apply hn
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
        exact ⟨⟨n.val, hmem⟩, Subtype.ext rfl⟩
      cases a <;> simp [approxData, fixed₁, fixed₂, approxList_false, approxList_true,
        approxCInt_zero_of_not_mem _ hnot, approxDInt_zero_of_not_mem _ hnot]
  rw [htsum]
  cases a <;> simp [approxData, fixed₁, fixed₂, approxC, approxD, complexU_real, complexV_real]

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
      have hpi := Real.pi_lt_d2
      have he : (0 : ℝ) ≤ ((169 : ℝ) / 100) ^ n := by positivity
      nlinarith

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

def approxWeightedMassNat (a : Bool) : ℕ :=
  (approxNodes.map fun n => ((approxCInt a n).natAbs + (approxDInt a n).natAbs) * pow169Scaled n).sum

lemma approxWeightedMassNat_lt (a : Bool) : approxWeightedMassNat a < 89998 * 10 ^ 11 := by
  cases a <;> decide +kernel

lemma approxComplexDensity_disk_bound (a : Bool) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖approxComplexDensity a j t‖ ≤ 250 * (9 * (10 : ℝ) ^ 4) := by
  unfold approxComplexDensity
  have h0 : ‖(approxC a 0 : ℂ) * complexU 0 j t + (approxD a 0 : ℂ) * complexV 0 j t‖ ≤
      250 * (|approxC a 0| + |approxD a 0|) := by
    calc _ ≤ ‖(approxC a 0 : ℂ) * complexU 0 j t‖ + ‖(approxD a 0 : ℂ) * complexV 0 j t‖ := norm_add_le _ _
      _ ≤ |approxC a 0| * (250 * ((169 : ℝ) / 100) ^ 0) + |approxD a 0| * (250 * ((169 : ℝ) / 100) ^ 0) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
        · exact complexU_disk_bound_gen hj ht
        · exact complexV_disk_bound_gen hj ht
      _ = _ := by ring
  have hs : ‖∑ n ∈ approxNodesFinset, ((approxC a n : ℂ) * complexU n j t + (approxD a n : ℂ) * complexV n j t)‖ ≤
      250 * ∑ n ∈ approxNodesFinset, (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ n ∈ approxNodesFinset, ‖(approxC a n : ℂ) * complexU n j t + (approxD a n : ℂ) * complexV n j t‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro n _
        calc _ ≤ ‖(approxC a n : ℂ) * complexU n j t‖ + ‖(approxD a n : ℂ) * complexV n j t‖ := norm_add_le _ _
          _ ≤ |approxC a n| * (250 * ((169 : ℝ) / 100) ^ n) + |approxD a n| * (250 * ((169 : ℝ) / 100) ^ n) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
            · exact complexU_disk_bound_gen hj ht
            · exact complexV_disk_bound_gen hj ht
          _ = _ := by ring
  have hsum_le : ∑ n ∈ approxNodesFinset, (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n ≤
      (approxWeightedMassNat a : ℝ) / (10 : ℝ) ^ 11 := by
    rw [approxNodesFinset, List.sum_toFinset _ approxNodes_nodup]
    unfold approxWeightedMassNat
    have hlist_le : ∀ (L : List ℕ), (∀ n ∈ L, n ≠ 0) →
        (L.map fun n => (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n).sum ≤
        ((L.map fun n => ((approxCInt a n).natAbs + (approxDInt a n).natAbs) * pow169Scaled n).sum : ℝ) / (10 : ℝ) ^ 11 := by
      intro L hL
      induction L with
      | nil => simp
      | cons n ns ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        have hne : n ≠ 0 := hL n (List.mem_cons_self ..)
        have hterm : (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n ≤
            ((((approxCInt a n).natAbs + (approxDInt a n).natAbs) * pow169Scaled n : ℕ) : ℝ) / (10 : ℝ) ^ 11 := by
          have h1 : (|approxC a n| + |approxD a n|) = (((approxCInt a n).natAbs + (approxDInt a n).natAbs : ℕ) : ℝ) / (10 : ℝ) ^ 7 := by
            simp only [approxC, approxD, hne, ite_false, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 7), abs_int_cast_natAbs, Nat.cast_add, add_div]
          rw [h1]
          calc _ ≤ ((((approxCInt a n).natAbs + (approxDInt a n).natAbs : ℕ) : ℝ) / (10 : ℝ) ^ 7) * ((pow169Scaled n : ℝ) / 10000) :=
                mul_le_mul_of_nonneg_left (pow169_le_scaled n) (by positivity)
            _ = _ := by push_cast; ring
        exact add_le_add hterm (ih fun k hk => hL k (List.mem_cons_of_mem _ hk))
    exact hlist_le approxNodes (fun n hn => (approxNodes_mem_node n hn).1.ne')
  have hnatR : (approxWeightedMassNat a : ℝ) < (89998 : ℝ) * (10 : ℝ) ^ 11 := by
    exact_mod_cast approxWeightedMassNat_lt a
  have h0le : |approxC a 0| + |approxD a 0| ≤ 2 := by cases a <;> norm_num [approxC, approxD]
  have hqR : |approxC a 0| + |approxD a 0| +
      ∑ n ∈ approxNodesFinset, (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n ≤ 9 * (10 : ℝ) ^ 4 := by
    have hdiv : (approxWeightedMassNat a : ℝ) / (10 : ℝ) ^ 11 < 89998 := by
      rw [div_lt_iff₀ (by positivity)]; exact hnatR
    linarith
  calc _ ≤ 250 * (|approxC a 0| + |approxD a 0| +
          ∑ n ∈ approxNodesFinset, (|approxC a n| + |approxD a n|) * ((169 : ℝ) / 100) ^ n) := by
        have := (norm_add_le _ _).trans (add_le_add h0 hs); linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hqR (by norm_num)

lemma complexDirectFactor_disk_bound40 {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) {m : ℕ} (hm : m ≤ 40) (ell : ℕ) :
    ‖complexDirectFactor m 1 ell t‖ ≤ Real.exp (Real.pi * (40 / 6 + 13 / 12)) := by
  have htn := (disk_coordinate_bounds hj ht).1
  have hti := (disk_coordinate_bounds hj ht).2.1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (m : ℝ) ≤ 40 := by exact_mod_cast hm
  have he : ‖Complex.exp (Complex.I * Real.pi * t * m)‖ ≤ Real.exp (Real.pi * 40 / 6) := by
    refine (phase_exp_norm_bound hm0 hti).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [Real.pi_pos]
  have hp : ‖(Complex.I * Real.pi * t * 1) ^ ell / (ell.factorial : ℂ)‖ ≤ Real.exp (Real.pi * (13 / 12)) := by
    refine (divided_power_norm _ ell).trans (Real.exp_le_exp.mpr ?_)
    simp only [mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [complexDirectFactor, mul_div_assoc, norm_mul]
  calc _ ≤ Real.exp (Real.pi * 40 / 6) * Real.exp (Real.pi * (13 / 12)) :=
        mul_le_mul he hp (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma complexTransformedFactor_disk_bound40 {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) {m : ℕ} (hm : m ≤ 40) (ell : ℕ) :
    ‖complexTransformedFactor m 1 ell t‖ ≤ 5 * Real.exp (Real.pi * (40 * 81 / 1000 + 31 / 5)) := by
  have htn := (disk_z_bound hj ht).le
  have hti := (disk_z_imaginary_simple hj ht).le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (m : ℝ) ≤ 40 := by exact_mod_cast hm
  have he : ‖Complex.exp (Complex.I * Real.pi * complexZ t * m)‖ ≤ Real.exp (Real.pi * (40 * 81 / 1000)) := by
    refine (phase_exp_norm_bound hm0 hti).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [Real.pi_pos]
  have hp : ‖(Complex.I * Real.pi * complexZ t * 1) ^ ell / (ell.factorial : ℂ)‖ ≤ Real.exp (Real.pi * (31 / 5)) := by
    refine (divided_power_norm _ ell).trans (Real.exp_le_exp.mpr ?_)
    simp only [mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [complexTransformedFactor, mul_div_assoc, norm_mul, norm_mul]
  calc _ ≤ (5 * Real.exp (Real.pi * (40 * 81 / 1000))) * Real.exp (Real.pi * (31 / 5)) :=
        mul_le_mul (mul_le_mul (disk_lambda_bound hj ht).le he (norm_nonneg _) (by norm_num))
          hp (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma numerical_moment_bound40 : (250 * (9 * (10 : ℝ) ^ 4)) * (5 * Real.exp 30) < 2 * (10 : ℝ) ^ 21 := by
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hex : Real.exp 30 = (Real.exp 1) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hex]
  have hp : (Real.exp 1) ^ 30 ≤ (27183 / 10000 : ℝ) ^ 30 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 30
  calc _ ≤ (250 * (9 * (10 : ℝ) ^ 4)) * (5 * (27183 / 10000 : ℝ) ^ 30) := by gcongr
    _ < _ := by norm_num

lemma approxDirectIntegrand_disk_bound (a : Bool) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) {m : ℕ} (hm : m ≤ 40) (ell : ℕ) :
    ‖approxComplexDensity a j t * complexDirectFactor m 1 ell t‖ ≤ 2 * (10 : ℝ) ^ 21 := by
  rw [norm_mul]
  calc _ ≤ (250 * (9 * (10 : ℝ) ^ 4)) * Real.exp (Real.pi * (40 / 6 + 13 / 12)) :=
        mul_le_mul (approxComplexDensity_disk_bound a hj ht) (complexDirectFactor_disk_bound40 hj ht hm ell)
          (norm_nonneg _) (by positivity)
    _ ≤ (250 * (9 * (10 : ℝ) ^ 4)) * (5 * Real.exp 30) := by
      have hp := Real.pi_lt_d4
      have hex : Real.exp (Real.pi * (40 / 6 + 13 / 12)) ≤ Real.exp 30 := Real.exp_le_exp.mpr (by linarith)
      have hpos := Real.exp_pos 30
      nlinarith
    _ ≤ _ := numerical_moment_bound40.le

lemma approxTransformedIntegrand_disk_bound (a : Bool) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) {m : ℕ} (hm : m ≤ 40) (ell : ℕ) :
    ‖approxComplexDensity a j t * complexTransformedFactor m 1 ell t‖ ≤ 2 * (10 : ℝ) ^ 21 := by
  rw [norm_mul]
  calc _ ≤ (250 * (9 * (10 : ℝ) ^ 4)) * (5 * Real.exp (Real.pi * (40 * 81 / 1000 + 31 / 5))) :=
        mul_le_mul (approxComplexDensity_disk_bound a hj ht) (complexTransformedFactor_disk_bound40 hj ht hm ell)
          (norm_nonneg _) (by positivity)
    _ ≤ (250 * (9 * (10 : ℝ) ^ 4)) * (5 * Real.exp 30) := by
      have hp := Real.pi_lt_d4
      have hex : Real.exp (Real.pi * (40 * 81 / 1000 + 31 / 5)) ≤ Real.exp 30 := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    _ ≤ _ := numerical_moment_bound40.le

-- Differentiability on the disk for Fejér-56 theorem
lemma complexU_differentiable (n j : ℕ) : Differentiable ℂ (complexU n j) := by
  unfold complexU; fun_prop
lemma complexV_differentiable (n j : ℕ) : Differentiable ℂ (complexV n j) := by
  unfold complexV; fun_prop
lemma approxComplexDensity_differentiable (a : Bool) (j : ℕ) : Differentiable ℂ (approxComplexDensity a j) := by
  unfold approxComplexDensity
  refine ((differentiable_const _).mul (complexU_differentiable 0 j) |>.add
    ((differentiable_const _).mul (complexV_differentiable 0 j))).add ?_
  exact Differentiable.fun_sum fun n _ =>
    ((differentiable_const _).mul (complexU_differentiable n j)).add
      ((differentiable_const _).mul (complexV_differentiable n j))

lemma complexDirectFactor_differentiable (m y : ℝ) (ell : ℕ) : Differentiable ℂ (complexDirectFactor m y ell) := by
  unfold complexDirectFactor; fun_prop

lemma complexLambda_diffContOnCl {j : ℕ} (hj : j < 6) :
    DiffContOnCl ℂ complexLambda (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
  have hne : ∀ t ∈ Metric.closedBall (diskCenter j : ℂ) (1 / 6), ((b : ℂ) * (t + Complex.I * (h : ℂ))) ≠ 0 := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    exact mul_ne_zero (by exact_mod_cast b_pos.ne') (disk_denominator_ne hj ht)
  refine ⟨?_, ?_⟩
  · intro t ht
    have h1 := hne t (Metric.ball_subset_closedBall ht)
    exact ((differentiableAt_const (Complex.I)).div
      ((differentiableAt_const (b : ℂ)).mul (differentiableAt_id.add (differentiableAt_const (Complex.I * (h : ℂ))))) h1).differentiableWithinAt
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

lemma complexTransformedFactor_diffContOnCl {j : ℕ} (hj : j < 6) (m y : ℝ) (ell : ℕ) :
    DiffContOnCl ℂ (complexTransformedFactor m y ell) (Metric.ball (diskCenter j : ℂ) (1 / 6)) := by
  have hL := complexLambda_diffContOnCl hj
  have hZ := complexZ_diffContOnCl hj
  unfold complexTransformedFactor
  have h1 : DiffContOnCl ℂ (fun t => Complex.exp (Complex.I * Real.pi * complexZ t * m))
      (Metric.ball (diskCenter j : ℂ) (1 / 6)) :=
    ⟨fun t ht => (Complex.differentiableAt_exp.comp t
        (((differentiableAt_const (Complex.I * (Real.pi : ℂ))).mul (hZ.differentiableOn t ht |>.differentiableAt
          (Metric.isOpen_ball.mem_nhds ht))).mul (differentiableAt_const (m : ℂ)))).differentiableWithinAt,
     Complex.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul hZ.continuousOn).mul continuousOn_const))⟩
  have h2 : DiffContOnCl ℂ (fun t => (Complex.I * Real.pi * complexZ t * y) ^ ell)
      (Metric.ball (diskCenter j : ℂ) (1 / 6)) :=
    ⟨fun t ht => ((((differentiableAt_const (Complex.I * (Real.pi : ℂ))).mul (hZ.differentiableOn t ht |>.differentiableAt
        (Metric.isOpen_ball.mem_nhds ht))).mul (differentiableAt_const (y : ℂ))).pow ell).differentiableWithinAt,
     ((continuousOn_const.mul hZ.continuousOn).mul continuousOn_const).pow ell⟩
  exact ⟨fun t ht => ((((hL.differentiableOn t ht).mul (h1.differentiableOn t ht)).mul
      (h2.differentiableOn t ht)).div_const _),
    (((hL.continuousOn.mul h1.continuousOn).mul h2.continuousOn).div_const _)⟩

-- Quadrature error for approxHJet a ell m / ell!
noncomputable def approxNormalizedH (a : Bool) (m : ℝ) (ell : ℕ) : ℝ :=
  approxHJet a ell m / (ell.factorial : ℝ)

noncomputable def approxDirectAtom (a : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ((approxData a).C : ℂ) *
    (Pcoeff 0 * complexDirectFactor m 1 ell 0 +
      ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * complexDirectFactor m 1 ell ((j : ℝ) / 6))

noncomputable def approxTransAtom (a : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ((approxData (!a)).C : ℂ) *
    (Pcoeff 0 * complexTransformedFactor m 1 ell 0 +
      ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * complexTransformedFactor m 1 ell ((j : ℝ) / 6))

lemma approxNormalizedH_decomp (a : Bool) (m : ℝ) (ell : ℕ) :
    approxNormalizedH a m ell =
      (approxDirectAtom a m ell).re + (approxTransAtom a m ell).re +
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        approxComplexDensity a j.val t * complexDirectFactor m 1 ell t).re +
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        approxComplexDensity (!a) j.val t * complexTransformedFactor m 1 ell t).re := by
  have hdir : cardinalSeries (approxData a) ell m / (ell.factorial : ℝ) =
      (approxDirectAtom a m ell).re +
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        approxComplexDensity a j.val t * complexDirectFactor m 1 ell t).re := by
    have hs := directDensity_series (approxData a) ell m
    have hcs : cardinalSeries (approxData a) ell m =
        (approxData a).C * Pmoment ell m +
        (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density (approxData a) j t * directKernel ell m t).re := by
      rw [hs]; unfold cardinalSeries; ring
    rw [hcs, add_div]
    congr 1
    · unfold approxDirectAtom Pmoment
      have hfac0 : complexDirectFactor m 1 ell 0 = (0 : ℂ) ^ ell / (ell.factorial : ℂ) := by
        unfold complexDirectFactor; simp
      have hfacj : ∀ j : ℕ, complexDirectFactor m 1 ell ((j : ℝ) / 6) =
          (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell * Complex.exp (Complex.I * Real.pi * ((j : ℝ) / 6) * m) / (ell.factorial : ℂ) := by
        intro j; unfold complexDirectFactor; push_cast; ring
      simp_rw [hfac0, hfacj, ← mul_div_assoc, ← Finset.sum_div, ← add_div, ← mul_div_assoc]
      change _ = (_ / ((ell.factorial : ℝ) : ℂ)).re
      rw [Complex.div_ofReal_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1; congr 1; congr 1; congr 1
      apply Finset.sum_congr rfl; intro j _; push_cast; ring
    · rw [← Complex.div_ofReal_re, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr; intro t _
      dsimp only
      rw [approxComplexDensity_real]
      unfold complexDirectFactor directKernel
      push_cast; ring
  have htr : K (approxData (!a)) ell m / (ell.factorial : ℝ) =
      (approxTransAtom a m ell).re +
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        approxComplexDensity (!a) j.val t * complexTransformedFactor m 1 ell t).re := by
    unfold K approxTransAtom
    rw [← Complex.div_ofReal_re, add_div, Complex.add_re]
    congr 1
    · have hfac : ∀ t : ℝ, complexTransformedFactor m 1 ell t = kernelMoment ell m t / (ell.factorial : ℂ) := by
        intro t; unfold complexTransformedFactor kernelMoment
        rw [complexLambda_real, complexZ_real]; push_cast; ring
      have hfac0 : complexTransformedFactor m 1 ell (0 : ℂ) = kernelMoment ell m 0 / (ell.factorial : ℂ) := by
        simpa using hfac 0
      have hfacj : ∀ j : ℕ, complexTransformedFactor m 1 ell (((j : ℝ) : ℂ) / 6) =
          kernelMoment ell m ((j : ℝ) / 6) / (ell.factorial : ℂ) := by
        intro j; convert hfac ((j : ℝ) / 6) using 2; push_cast; rfl
      rw [hfac0]
      simp_rw [hfacj, ← mul_div_assoc]
      rw [← Finset.sum_div, ← add_div, ← mul_div_assoc]
      push_cast; rfl
    · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr; intro t _
      dsimp only
      rw [approxComplexDensity_real]
      unfold complexTransformedFactor kernelMoment
      rw [complexLambda_real, complexZ_real]; push_cast; ring
  unfold approxNormalizedH approxHJet
  rw [add_div, hdir, htr]; ring

-- Verified FastBall evaluation of approxNormalizedH & Bernstein lower bounds!
def gridExpOk : Bool :=
  (List.range 6).all fun j =>
    (List.range 56).all fun v =>
      let tB := gridTBall j v
      let dsq := denomSqBall tB
      decide (dsq.rad < dsq.mid.natAbs) &&
      decide (5 * ((izPiBall tB).scaleRat 1 (2 ^ 6)).normBound ≤ scale)

def expNeg0Ok : Bool :=
  (List.range 56).all fun v =>
    decide (5 * (((itPiBall (gridTBall 0 v)).neg).scaleRat 1 (2 ^ 2)).normBound ≤ scale)

def atomOk : Bool :=
  (List.range 7).all fun j =>
    let tB := RBall.rat j 6
    let dsq := denomSqBall tB
    decide (dsq.rad < dsq.mid.natAbs) &&
    decide (5 * ((izPiBall tB).scaleRat 1 (2 ^ 6)).normBound ≤ scale)

-- Non-forced spec versions (for clean Contains proofs!)
def expNeg0Ball (v : ℕ) : CBall := ((itPiBall (gridTBall 0 v)).neg).expFast 2
def expNegGridBall (j v : ℕ) : CBall := (phase12Ball ((12 - j) % 12)).mul (expNeg0Ball v)
def expZGridBall (j v : ℕ) : CBall := (izPiBall (gridTBall j v)).expFast 6

lemma expNegGridBall_contains (h0 : expNeg0Ok = true) {j v : ℕ} (hj : j < 6) (hv : v < 56) :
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

lemma expZGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 56) :
    (expZGridBall j v).Contains (Complex.exp (Complex.I * Real.pi * z (gridT j v))) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  unfold expZGridBall
  exact CBall.contains_expFast (izPiBall_contains (gridTBall_contains j v) hchk.1) 6 hchk.2

lemma lamGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 56) :
    (lamBall (gridTBall j v)).Contains (lambda (gridT j v)) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact lamBall_contains (gridTBall_contains j v) hchk.1

lemma izPiGridBall_contains (hg : gridExpOk = true) {j v : ℕ} (hj : j < 6) (hv : v < 56) :
    (izPiBall (gridTBall j v)).Contains (Complex.I * Real.pi * z (gridT j v)) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact izPiBall_contains (gridTBall_contains j v) hchk.1

-- Precomputed 6x6 piece-by-residue tables for u and v (computed ONCE!)
def resIdx (n : ℕ) : ℕ :=
  match n % 12 with
  | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3 | 7 => 4 | _ => 5

def uConst6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => uConstBall r j
def uLin6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => uLinBall r j
def vConst6x6 : List (List CBall) :=
  (List.range 6).map fun j => residueList.map fun r => vConstBall r j

lemma resIdx_lt {n : ℕ} (hn : n % 12 ∈ residues) : resIdx n < 6 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with hr | hr | hr | hr | hr | hr <;> simp [resIdx, hr]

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

-- Horner-in-e^12 paired density evaluation (23 CBall.mul/pt for BOTH F and T, 2 scaleRat/pt!)
def approxBlocks : List (List ℕ) :=
  [[36, 37, 39, 40], [24, 25, 27, 28, 31, 33], [12, 13, 15, 16, 19, 21], [1, 3, 4, 7, 9]]

def blocksValid : List (List ℕ) → Bool
  | [] => true
  | blk :: blks => (blk.all fun n => decide (n / 12 = blks.length ∧ n % 12 ∈ residues)) && blocksValid blks

lemma approxBlocks_valid : blocksValid approxBlocks = true := by decide +kernel
lemma approxBlocks_flatten_nodup : approxBlocks.flatten.Nodup := by decide +kernel
lemma approxBlocks_flatten_toFinset : approxBlocks.flatten.toFinset = approxNodesFinset := by decide +kernel

def addBlock (a : Bool) (uPh vPh : List CBall) : List ℕ → CBall → CBall
  | [], acc => acc
  | n :: ns, acc =>
    let ri := resIdx n
    let acc1 := (acc.add ((uPh.getD ri CBall.zero).mulInt (approxCInt a n))).add
      ((vPh.getD ri CBall.zero).mulInt (approxDInt a n))
    forceCBall acc1 fun acc2 => addBlock a uPh vPh ns acc2

def hornerBlocksPair (uPh vPh : List CBall) (en12 : CBall) :
    List (List ℕ) → CBall → CBall → CBall × CBall
  | [], accF, accT => (accF, accT)
  | blk :: blks, accF, accT =>
    forceCBall (accF.mul en12) fun accF0 =>
    forceCBall (accT.mul en12) fun accT0 =>
    forceCBall (addBlock false uPh vPh blk accF0) fun accF2 =>
    forceCBall (addBlock true uPh vPh blk accT0) fun accT2 =>
      hornerBlocksPair uPh vPh en12 blks accF2 accT2

def approxDensPairAtPt (uCj uLj vCj : List CBall) (tB wB : RBall) (en : CBall) : CBall × CBall :=
  let uFacJ := List.zipWith (fun uc ul => uc.sub (ul.mulReal tB)) uCj uLj
  forceCBallList uFacJ fun uFacJ' =>
  forceCBall (en.mul en) fun en2' =>
  forceCBall (en2'.mul en) fun en3' =>
  forceCBall (en2'.mul en2') fun en4' =>
  forceCBall (en3'.mul en3') fun en6' =>
  forceCBall (en4'.mul en3') fun en7' =>
  forceCBall (en6'.mul en3') fun en9' =>
  forceCBall (en6'.mul en6') fun en12' =>
  let u0 := uFacJ'.getD 0 CBall.zero
  let v0 := vCj.getD 0 CBall.zero
  let uPh := [u0, en.mul (uFacJ'.getD 1 CBall.zero), en3'.mul (uFacJ'.getD 2 CBall.zero),
              en4'.mul (uFacJ'.getD 3 CBall.zero), en7'.mul (uFacJ'.getD 4 CBall.zero),
              en9'.mul (uFacJ'.getD 5 CBall.zero)]
  let vPh := [v0, en.mul (vCj.getD 1 CBall.zero), en3'.mul (vCj.getD 2 CBall.zero),
              en4'.mul (vCj.getD 3 CBall.zero), en7'.mul (vCj.getD 4 CBall.zero),
              en9'.mul (vCj.getD 5 CBall.zero)]
  forceCBallList uPh fun uPh' => forceCBallList vPh fun vPh' =>
  forceCBallPair (hornerBlocksPair uPh' vPh' en12' approxBlocks CBall.zero CBall.zero) fun p =>
  let initF := u0.add (v0.scaleRat 11 25)
  let initT := v0.scaleRat (-46) 125
  let dF := (initF.add (p.1.scaleRat 1 (10 ^ 7))).mulReal wB
  let dT := (initT.add (p.2.scaleRat 1 (10 ^ 7))).mulReal wB
  (dF, dT)

private lemma list_sum_mul (L : List ℂ) (c : ℂ) : L.sum * c = (L.map (· * c)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma list_mul_sum (c : ℂ) (L : List ℂ) : c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

lemma addBlock_contains (a : Bool) (j : ℕ) {t : ℝ} {uPh vPh : List CBall}
    (huP : ∀ n : ℕ, n % 12 ∈ residues → (uPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
          ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))))
    (hvP : ∀ n : ℕ, n % 12 ∈ residues → (vPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
          Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)))) :
    ∀ (ns : List ℕ) (acc : CBall) (accVal : ℂ),
      (∀ n ∈ ns, n % 12 ∈ residues) →
      acc.Contains accVal →
      (addBlock a uPh vPh ns acc).Contains
        (accVal + (ns.map fun n =>
          (approxCInt a n : ℂ) * (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
              ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) +
          (approxDInt a n : ℂ) * (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
            (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
              Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)))).sum)
  | [], acc, accVal, _, hacc => by simpa [addBlock] using hacc
  | n :: ns, acc, accVal, hres, hacc => by
    simp only [addBlock, forceCBall_eq, List.map_cons, List.sum_cons]
    have hn := hres n (List.mem_cons_self ..)
    have h1 := CBall.contains_mulInt (huP n hn) (approxCInt a n)
    have h2 := CBall.contains_mulInt (hvP n hn) (approxDInt a n)
    have hacc1 := CBall.contains_add (CBall.contains_add hacc h1) h2
    have ih := addBlock_contains a j huP hvP ns _ _ (fun k hk => hres k (List.mem_cons_of_mem _ hk)) hacc1
    convert ih using 1; ring

lemma hornerBlocksPair_contains (j : ℕ) {t : ℝ} {uPh vPh : List CBall} {en12 : CBall}
    (huP : ∀ n : ℕ, n % 12 ∈ residues → (uPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
          ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))))
    (hvP : ∀ n : ℕ, n % 12 ∈ residues → (vPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
          Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))))
    (hen12 : en12.Contains (Complex.exp (-Complex.I * Real.pi * t * 12))) :
    ∀ (blks : List (List ℕ)) (accF accT : CBall) (valF valT : ℂ),
      blocksValid blks = true → accF.Contains valF → accT.Contains valT →
      let p := hornerBlocksPair uPh vPh en12 blks accF accT
      p.1.Contains (valF * Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length +
        (blks.flatten.map fun n => (approxCInt false n : ℂ) * complexU n j t +
          (approxDInt false n : ℂ) * complexV n j t).sum) ∧
      p.2.Contains (valT * Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length +
        (blks.flatten.map fun n => (approxCInt true n : ℂ) * complexU n j t +
          (approxDInt true n : ℂ) * complexV n j t).sum)
  | [], accF, accT, valF, valT, _, hF, hT => by simpa [hornerBlocksPair] using ⟨hF, hT⟩
  | blk :: blks, accF, accT, valF, valT, hval, hF, hT => by
    simp only [blocksValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
    obtain ⟨hblk, hblks⟩ := hval
    simp only [hornerBlocksPair, forceCBall_eq, List.length_cons, List.flatten_cons, List.map_append, List.sum_append]
    have hF1 := addBlock_contains false j huP hvP blk (accF.mul en12) _ (fun n hn => (hblk n hn).2) (CBall.contains_mul hF hen12)
    have hT1 := addBlock_contains true j huP hvP blk (accT.mul en12) _ (fun n hn => (hblk n hn).2) (CBall.contains_mul hT hen12)
    have ih := hornerBlocksPair_contains j huP hvP hen12 blks _ _ _ _ hblks hF1 hT1
    have hblk_eq : ∀ a : Bool,
        (blk.map fun n =>
          (approxCInt a n : ℂ) * (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
              ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) +
          (approxDInt a n : ℂ) * (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
            (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
              Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)))).sum *
        Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length =
        (blk.map fun n => (approxCInt a n : ℂ) * complexU n j t + (approxDInt a n : ℂ) * complexV n j t).sum := by
      intro a
      rw [list_sum_mul, List.map_map]
      congr 1; apply List.map_congr_left; intro n hn
      simp only [Function.comp_apply]
      have hexp : Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
          Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length =
          Complex.exp (-Complex.I * Real.pi * t * n) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
        have hdm : (n : ℂ) = (n % 12 : ℕ) + 12 * (blks.length : ℕ) := by
          rw [← (hblk n hn).1]; exact_mod_cast (Nat.mod_add_div n 12).symm
        rw [hdm]; push_cast; ring
      unfold complexU complexV
      calc _ = (approxCInt a n : ℂ) * ((Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
              Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
              ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) +
            (approxDInt a n : ℂ) * ((Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
              Complex.exp (-Complex.I * Real.pi * t * 12) ^ blks.length) *
            (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
              Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) := by ring
        _ = _ := by rw [hexp]; ring
    refine ⟨?_, ?_⟩
    · convert ih.1 using 1; rw [add_mul, hblk_eq false, pow_succ']; ring
    · convert ih.2 using 1; rw [add_mul, hblk_eq true, pow_succ']; ring

lemma approxDensPairAtPt_contains {j : ℕ} (hj : j < 6) {tB wB : RBall} {t w : ℝ}
    (ht : tB.Contains t) (hw : wB.Contains w)
    {en : CBall} (hen : en.Contains (Complex.exp (-Complex.I * Real.pi * t))) :
    let p := approxDensPairAtPt (uConst6x6.getD j []) (uLin6x6.getD j []) (vConst6x6.getD j []) tB wB en
    p.1.Contains (((w : ℝ) : ℂ) * approxComplexDensity false j t) ∧
    p.2.Contains (((w : ℝ) : ℂ) * approxComplexDensity true j t) := by
  unfold approxDensPairAtPt
  simp only [forceCBall_eq, forceCBallList_eq, forceCBallPair_eq]
  set en2 := en.mul en
  set en3 := en2.mul en
  set en4 := en2.mul en2
  set en6 := en3.mul en3
  set en7 := en4.mul en3
  set en9 := en6.mul en3
  set en12 := en6.mul en6
  have hen2 : en2.Contains (Complex.exp (-Complex.I * Real.pi * t * 2)) := by
    have h := CBall.contains_mul hen hen; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen3 : en3.Contains (Complex.exp (-Complex.I * Real.pi * t * 3)) := by
    have h := CBall.contains_mul hen2 hen; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen4 : en4.Contains (Complex.exp (-Complex.I * Real.pi * t * 4)) := by
    have h := CBall.contains_mul hen2 hen2; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen6 : en6.Contains (Complex.exp (-Complex.I * Real.pi * t * 6)) := by
    have h := CBall.contains_mul hen3 hen3; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen7 : en7.Contains (Complex.exp (-Complex.I * Real.pi * t * 7)) := by
    have h := CBall.contains_mul hen4 hen3; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen9 : en9.Contains (Complex.exp (-Complex.I * Real.pi * t * 9)) := by
    have h := CBall.contains_mul hen6 hen3; rw [← Complex.exp_add] at h; convert h using 2; ring
  have hen12 : en12.Contains (Complex.exp (-Complex.I * Real.pi * t * 12)) := by
    have h := CBall.contains_mul hen6 hen6; rw [← Complex.exp_add] at h; convert h using 2; ring
  have huC_len : (uConst6x6.getD j []).length = 6 := by
    rw [List.getD_eq_getElem _ _ (by simp [uConst6x6]; exact hj)]; simp [uConst6x6, residueList]
  have huL_len : (uLin6x6.getD j []).length = 6 := by
    rw [List.getD_eq_getElem _ _ (by simp [uLin6x6]; exact hj)]; simp [uLin6x6, residueList]
  set uFacJ := List.zipWith (fun uc ul => uc.sub (ul.mulReal tB)) (uConst6x6.getD j []) (uLin6x6.getD j [])
  have huF : ∀ n : ℕ, n % 12 ∈ residues → (uFacJ.getD (resIdx n) CBall.zero).Contains
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
        ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    intro n hn
    have hri : resIdx n < 6 := resIdx_lt hn
    have hlen : uFacJ.length = 6 := by simp only [uFacJ, List.length_zipWith, huC_len, huL_len, min_self]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hri)]
    simp only [uFacJ, List.getElem_zipWith]
    have h1 : (uConst6x6.getD j [])[resIdx n]'(by omega) = uConstBall (n % 12) j := by
      rw [← List.getD_eq_getElem _ CBall.zero]; unfold uConst6x6; exact map_piece_res_getD uConstBall hn hj
    have h2 : (uLin6x6.getD j [])[resIdx n]'(by omega) = uLinBall (n % 12) j := by
      rw [← List.getD_eq_getElem _ CBall.zero]; unfold uLin6x6; exact map_piece_res_getD uLinBall hn hj
    rw [h1, h2]; exact uFactor_contains n j ht
  have hvF : ∀ n : ℕ, n % 12 ∈ residues → ((vConst6x6.getD j []).getD (resIdx n) CBall.zero).Contains
      (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
        Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n)) := by
    intro n hn
    unfold vConst6x6
    rw [map_piece_res_getD vConstBall hn hj]
    exact vConstBall_contains n j
  set uPh := [uFacJ.getD 0 CBall.zero, en.mul (uFacJ.getD 1 CBall.zero), en3.mul (uFacJ.getD 2 CBall.zero),
              en4.mul (uFacJ.getD 3 CBall.zero), en7.mul (uFacJ.getD 4 CBall.zero), en9.mul (uFacJ.getD 5 CBall.zero)]
  set vPh := [(vConst6x6.getD j []).getD 0 CBall.zero, en.mul ((vConst6x6.getD j []).getD 1 CBall.zero),
              en3.mul ((vConst6x6.getD j []).getD 2 CBall.zero), en4.mul ((vConst6x6.getD j []).getD 3 CBall.zero),
              en7.mul ((vConst6x6.getD j []).getD 4 CBall.zero), en9.mul ((vConst6x6.getD j []).getD 5 CBall.zero)]
  have huP : ∀ n : ℕ, n % 12 ∈ residues → (uPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6,
          ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) := by
    intro n hn
    have hfn := huF n hn
    simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with hr | hr | hr | hr | hr | hr <;> simp only [resIdx, hr, uPh, List.getD_cons_zero, List.getD_cons_succ] at hfn ⊢
    · simpa using hfn
    · simpa using CBall.contains_mul hen hfn
    · simpa using CBall.contains_mul hen3 hfn
    · simpa using CBall.contains_mul hen4 hfn
    · simpa using CBall.contains_mul hen7 hfn
    · simpa using CBall.contains_mul hen9 hfn
  have hvP : ∀ n : ℕ, n % 12 ∈ residues → (vPh.getD (resIdx n) CBall.zero).Contains
      (Complex.exp (-Complex.I * Real.pi * t * (n % 12 : ℕ)) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6,
          Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n))) := by
    intro n hn
    have hfn := hvF n hn
    simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with hr | hr | hr | hr | hr | hr <;> simp only [resIdx, hr, vPh, List.getD_cons_zero, List.getD_cons_succ] at hfn ⊢
    · simpa using hfn
    · simpa using CBall.contains_mul hen hfn
    · simpa using CBall.contains_mul hen3 hfn
    · simpa using CBall.contains_mul hen4 hfn
    · simpa using CBall.contains_mul hen7 hfn
    · simpa using CBall.contains_mul hen9 hfn
  have h0res : 0 % 12 ∈ residues := by decide
  have hu0 : (uFacJ.getD 0 CBall.zero).Contains (complexU 0 j t) := by
    have h := huF 0 h0res; simp only [resIdx, Nat.zero_mod] at h; convert h using 1; unfold complexU; simp
  have hv0 : ((vConst6x6.getD j []).getD 0 CBall.zero).Contains (complexV 0 j t) := by
    have h := hvF 0 h0res; simp only [resIdx, Nat.zero_mod] at h; convert h using 1; unfold complexV; simp
  have hinitF : ((uFacJ.getD 0 CBall.zero).add (((vConst6x6.getD j []).getD 0 CBall.zero).scaleRat 11 25)).Contains
      ((approxC false 0 : ℂ) * complexU 0 j t + (approxD false 0 : ℂ) * complexV 0 j t) := by
    have hs := CBall.contains_scaleRat hv0 11 (by norm_num : 0 < 25)
    convert CBall.contains_add hu0 hs using 1; simp only [approxC, approxD, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring
  have hinitT : (((vConst6x6.getD j []).getD 0 CBall.zero).scaleRat (-46) 125).Contains
      ((approxC true 0 : ℂ) * complexU 0 j t + (approxD true 0 : ℂ) * complexV 0 j t) := by
    have hs := CBall.contains_scaleRat hv0 (-46) (by norm_num : 0 < 125)
    convert hs using 1; simp only [approxC, approxD, ite_true]; push_cast; ring
  have hgo := hornerBlocksPair_contains j huP hvP hen12 approxBlocks CBall.zero CBall.zero 0 0
    approxBlocks_valid CBall.contains_zero CBall.contains_zero
  have hsum_eq : ∀ a : Bool,
      ((((1 : ℝ) / ((10 ^ 7 : ℕ) : ℝ) : ℝ) : ℂ) * (0 * Complex.exp (-Complex.I * Real.pi * t * 12) ^ approxBlocks.length +
        (approxBlocks.flatten.map fun n => (approxCInt a n : ℂ) * complexU n j t + (approxDInt a n : ℂ) * complexV n j t).sum)) =
      ∑ n ∈ approxNodesFinset, ((approxC a n : ℂ) * complexU n j t + (approxD a n : ℂ) * complexV n j t) := by
    intro a
    rw [zero_mul, zero_add, list_mul_sum, List.map_map, ← approxBlocks_flatten_toFinset,
      ← List.sum_toFinset _ approxBlocks_flatten_nodup]
    apply Finset.sum_congr rfl; intro n hn
    have hmem : n ∈ approxNodes := List.mem_toFinset.mp (by rw [← approxNodesFinset, ← approxBlocks_flatten_toFinset]; exact hn)
    have hne : n ≠ 0 := (approxNodes_mem_node n hmem).1.ne'
    simp only [Function.comp_apply, approxC, approxD, hne, ite_false]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · have hsc := CBall.contains_scaleRat hgo.1 1 (by positivity : 0 < 10 ^ 7)
    simp only [Int.cast_one] at hsc; rw [hsum_eq false] at hsc
    have hm := CBall.contains_mulReal (CBall.contains_add hinitF hsc) hw
    convert hm using 1; unfold approxComplexDensity; ring
  · have hsc := CBall.contains_scaleRat hgo.2 1 (by positivity : 0 < 10 ^ 7)
    simp only [Int.cast_one] at hsc; rw [hsum_eq true] at hsc
    have hm := CBall.contains_mulReal (CBall.contains_add hinitT hsc) hw
    convert hm using 1; unfold approxComplexDensity; ring

-- Power tables powT[ell] = (iπt)^ell / ell! and powZ[ell] = lam(t) * (iπz)^ell / ell!
def forceCBallListList : List (List CBall) → (List (List CBall) → α) → α
  | [], k => k []
  | xs :: xss, k => forceCBallList xs fun xs' => forceCBallListList xss fun xss' => k (xs' :: xss')

lemma forceCBallListList_eq (xss : List (List CBall)) (k : List (List CBall) → α) :
    forceCBallListList xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs xss ih => simp only [forceCBallListList, forceCBallList_eq, ih]

def stepPowVec (prev factor : List CBall) (ell : ℕ) : List CBall :=
  forceNat (scale * ell) fun scD =>
  forceInt ((scale * ell : ℕ) : ℤ) fun scDI =>
    List.zipWith (fun p f => CBall.mulDivScaled p f scD scDI) prev factor

def buildPowTableAux (factor : List CBall) : ℕ → ℕ → List CBall → List (List CBall)
  | 0, _, cur => [cur]
  | rem + 1, step, cur =>
    let nxt := stepPowVec cur factor step
    forceCBallList nxt fun nxt' =>
      cur :: buildPowTableAux factor rem (step + 1) nxt'

lemma buildPowTableAux_length (factor : List CBall) :
    ∀ (rem step : ℕ) (cur : List CBall), (buildPowTableAux factor rem step cur).length = rem + 1
  | 0, _, _ => rfl
  | rem + 1, step, cur => by
    simp only [buildPowTableAux, forceCBallList_eq, List.length_cons, buildPowTableAux_length]

lemma buildPowTableAux_getElem_contains {factor : List CBall} {fvals : List ℂ}
    (hf_len : factor.length = fvals.length)
    (hf : ∀ i (hi : i < factor.length), (factor[i]).Contains (fvals[i]'(by omega))) :
    ∀ (rem step : ℕ) (cur : List CBall) (base : List ℂ) (hb_len : cur.length = base.length)
      (hfb : base.length = fvals.length),
      1 ≤ step →
      (∀ i (hi : i < cur.length),
        (cur[i]).Contains ((base[i]'(by omega)) * (fvals[i]'(by omega)) ^ (step - 1) / (((step - 1).factorial : ℕ) : ℂ))) →
      ∀ (k : ℕ) (hk : k ≤ rem),
        let row := (buildPowTableAux factor rem step cur)[k]'(by rw [buildPowTableAux_length]; omega)
        row.length = base.length ∧
        ∀ i (hi : i < base.length) (hir : i < row.length),
          (row[i]'hir).Contains ((base[i]'hi) * (fvals[i]'(by omega)) ^ (step - 1 + k) / (((step - 1 + k).factorial : ℕ) : ℂ))
  | 0, step, cur, base, hb_len, _, _, hcur, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨hb_len, fun i hi hir => ?_⟩
    simpa [buildPowTableAux] using hcur i (by omega)
  | rem + 1, step, cur, base, hb_len, hfb, hstep, hcur, k, hk => by
    cases k with
    | zero =>
      simp only [buildPowTableAux, forceCBallList_eq, List.getElem_cons_zero]
      exact ⟨hb_len, fun i hi hir => hcur i hir⟩
    | succ k' =>
      simp only [buildPowTableAux, forceCBallList_eq, List.getElem_cons_succ]
      set nxt := stepPowVec cur factor step
      have hnxt_len : nxt.length = base.length := by
        simp [nxt, stepPowVec, forceNat_eq, forceInt_eq, hb_len, hf_len, hfb]
      have hnxt : ∀ i (hi : i < nxt.length),
          (nxt[i]).Contains ((base[i]'(by omega)) * (fvals[i]'(by omega)) ^ step / ((step.factorial : ℕ) : ℂ)) := by
        intro i hi
        have hic : i < cur.length := by rw [hnxt_len] at hi; omega
        have hif : i < factor.length := by rw [hnxt_len] at hi; omega
        have h1 := hcur i hic
        have h2 := hf i hif
        have hm := CBall.contains_mulDivScaled h1 h2 (by omega : 0 < step)
        simp only [nxt, stepPowVec, forceNat_eq, forceInt_eq, List.getElem_zipWith]
        convert hm using 1
        cases step with
        | zero => omega
        | succ s =>
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul]
          ring
      have ih := buildPowTableAux_getElem_contains hf_len hf rem (step + 1) nxt base hnxt_len hfb (by omega)
        (by simpa only [Nat.add_sub_cancel] using hnxt) k' (by omega)
      have heq : step + 1 - 1 + k' = step - 1 + (k' + 1) := by omega
      simpa only [heq] using ih

-- Atom evaluators (7 points j/6 for j = 0..6)
def atomCoeffBall (j : ℕ) : CBall :=
  if j = 0 then PcoeffBall 0 else (PcoeffBall j).scaleRat 2 1

lemma atomCoeffBall_contains (j : ℕ) :
    (atomCoeffBall j).Contains (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) := by
  unfold atomCoeffBall; split_ifs
  · exact PcoeffBall_contains 0
  · convert CBall.contains_scaleRat (PcoeffBall_contains j) 2 (by norm_num : 0 < 1) using 1
    push_cast; ring

-- Incremental power stepping for sorted center batches (1 CBall.mul/pt instead of 6!)
def stepPowList (en en2 en3 : List CBall) (prevM m : ℕ) (cur : List CBall) : List CBall :=
  match m - prevM with
  | 0 => cur
  | 1 => List.zipWith CBall.mul cur en
  | 2 => List.zipWith CBall.mul cur en2
  | 3 => List.zipWith CBall.mul cur en3
  | _ => en.map fun e => e.powBin m

lemma stepPowList_contains {en en2 en3 cur : List CBall} {vals : List ℂ} {prevM m : ℕ}
    (hle : prevM ≤ m)
    (hlen : en.length = vals.length) (hlen2 : en2.length = vals.length) (hlen3 : en3.length = vals.length)
    (hlenc : cur.length = vals.length)
    (hen : ∀ i (hi : i < vals.length), (en[i]'(by omega)).Contains (vals[i]))
    (hen2 : ∀ i (hi : i < vals.length), (en2[i]'(by omega)).Contains (vals[i] ^ 2))
    (hen3 : ∀ i (hi : i < vals.length), (en3[i]'(by omega)).Contains (vals[i] ^ 3))
    (hcur : ∀ i (hi : i < vals.length), (cur[i]'(by omega)).Contains (vals[i] ^ prevM)) :
    let res := stepPowList en en2 en3 prevM m cur
    res.length = vals.length ∧ ∀ i (hi : i < vals.length) (hir : i < res.length), (res[i]'hir).Contains (vals[i] ^ m) := by
  unfold stepPowList
  split
  · rename_i hd
    have hm : m = prevM := by omega
    rw [hm]; exact ⟨hlenc, fun i hi _ => hcur i hi⟩
  · rename_i hd
    have hm : m = prevM + 1 := by omega
    refine ⟨by simp [hlenc, hlen], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    rw [hm, pow_succ]; exact CBall.contains_mul (hcur i hi) (hen i hi)
  · rename_i hd
    have hm : m = prevM + 2 := by omega
    refine ⟨by simp [hlenc, hlen2], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    rw [hm, pow_add]; exact CBall.contains_mul (hcur i hi) (hen2 i hi)
  · rename_i hd
    have hm : m = prevM + 3 := by omega
    refine ⟨by simp [hlenc, hlen3], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith]
    rw [hm, pow_add]; exact CBall.contains_mul (hcur i hi) (hen3 i hi)
  · refine ⟨by simp [hlen], fun i hi _ => ?_⟩
    simp only [List.getElem_map]
    exact CBall.contains_powBin (hen i hi) m

-- Structure describing a half-gap job and a center batch
structure GapJob where
  a : Bool
  yNum : ℤ
  yDen : ℕ
  nu : ℕ
  D : ℕ
  LNum : ℤ
  LDen : ℕ
  deriving DecidableEq

structure CenterBatch where
  m : ℕ
  minEll : ℕ
  maxEll : ℕ
  needFalse : Bool
  needTrue : Bool
  gaps : List GapJob
  deriving DecidableEq

def batchesSorted (prevM : ℕ) : List CenterBatch → Bool
  | [] => true
  | cb :: cbs => decide (prevM ≤ cb.m) && batchesSorted cb.m cbs

-- O(k) binomial coefficient (avoids O(2^n) kernel recursion in Nat.choose!)
def chooseFastAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, acc => acc
  | n, rem + 1, i, acc =>
    forceNat (acc * (n - i) / (i + 1)) fun acc' =>
      chooseFastAux n rem (i + 1) acc'

def chooseFast (n k : ℕ) : ℕ := chooseFastAux n k 0 1

lemma chooseFastAux_eq (n : ℕ) : ∀ (rem i acc : ℕ), acc = Nat.choose n i →
    chooseFastAux n rem i acc = Nat.choose n (i + rem)
  | 0, i, acc, h => by simpa [chooseFastAux] using h
  | rem + 1, i, acc, h => by
    simp only [chooseFastAux, forceNat_eq]
    have hstep : acc * (n - i) / (i + 1) = Nat.choose n (i + 1) := by
      rw [h, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]
    have ih := chooseFastAux_eq n rem (i + 1) _ hstep
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

lemma chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  simpa [chooseFast] using chooseFastAux_eq n k 0 1 (by simp)

-- Bernstein lower check given precomputed normH list [normH(0), ..., normH(maxEll)] for sign a
def bernsteinRowCheck (a : Bool) (nhList : List RBall) (g : GapJob) : Bool :=
  let rec buildT : ℕ → ℤ → ℕ → List RBall
    | 0, _, _ => []
    | r + 1, yp, yd =>
      let idx := (g.D - r) + g.nu
      let nh := nhList.getD idx RBall.zero
      let snh := if a then nh else nh.neg
      snh.scaleRat yp yd :: buildT r (yp * g.yNum) (yd * g.yDen)
  let T := buildT (g.D + 1) 1 1
  forceRBallList T fun T' =>
  (List.range (g.D + 1)).all fun k =>
    let bk := ((List.range (k + 1)).map fun r =>
      (T'.getD r RBall.zero).scaleRat (chooseFast k r) (chooseFast g.D r)).foldl RBall.add RBall.zero
    decide (g.LNum * scaleInt < (bk.mid - (bk.rad : ℤ)) * (g.LDen : ℤ))

def checkBatchesGo (ph12' densF' densT' ep' ep2' ep3' ez' ez2' ez3' aez' aez2' aez3' : List CBall)
    (powTTable' powZTable' aPowT' aPowZ' : List (List CBall)) :
    List CenterBatch → ℕ → List CBall → List CBall → List CBall → Bool
  | [], _, _, _, _ => true
  | cb :: cbs, prevM, curDir, curTr, aCurTr =>
    let pDir := stepPowList ep' ep2' ep3' prevM cb.m curDir
    let pTr := stepPowList ez' ez2' ez3' prevM cb.m curTr
    let aPhTr := stepPowList aez' aez2' aez3' prevM cb.m aCurTr
    let aPhDir := (List.range 7).map fun j => ph12'.getD ((j * cb.m) % 12) CBall.one
    forceCBallList pDir fun pDir' =>
    forceCBallList pTr fun pTr' =>
    forceCBallList aPhTr fun aPhTr' =>
    forceCBallList aPhDir fun aPhDir' =>
    let dDirF := if cb.needFalse then List.zipWith CBall.mul densF' pDir' else []
    let dTrF := if cb.needFalse then List.zipWith CBall.mul densT' pTr' else []
    let dDirT := if cb.needTrue then List.zipWith CBall.mul densT' pDir' else []
    let dTrT := if cb.needTrue then List.zipWith CBall.mul densF' pTr' else []
    forceCBallList dDirF fun dDirF' =>
    forceCBallList dTrF fun dTrF' =>
    forceCBallList dDirT fun dDirT' =>
    forceCBallList dTrT fun dTrT' =>
    let nhF := if cb.needFalse then
      (List.range (cb.maxEll + 1)).map fun ell =>
        if ell < cb.minEll then RBall.zero else
        let ad := (dotRe aPhDir' (aPowT'.getD ell [])).scaleRat (-13) 1000
        let at_ := (dotRe aPhTr' (aPowZ'.getD ell [])).scaleRat 17 1000
        let qd := (dotRe dDirF' (powTTable'.getD ell [])).widen (6 * 10 ^ 12)
        let qt := (dotRe dTrF' (powZTable'.getD ell [])).widen (6 * 10 ^ 12)
        (ad.add at_).add (qd.add qt)
      else []
    let nhT := if cb.needTrue then
      (List.range (cb.maxEll + 1)).map fun ell =>
        if ell < cb.minEll then RBall.zero else
        let ad := (dotRe aPhDir' (aPowT'.getD ell [])).scaleRat 17 1000
        let at_ := (dotRe aPhTr' (aPowZ'.getD ell [])).scaleRat (-13) 1000
        let qd := (dotRe dDirT' (powTTable'.getD ell [])).widen (6 * 10 ^ 12)
        let qt := (dotRe dTrT' (powZTable'.getD ell [])).widen (6 * 10 ^ 12)
        (ad.add at_).add (qd.add qt)
      else []
    forceRBallList nhF fun nhF' =>
    forceRBallList nhT fun nhT' =>
    (cb.gaps.all fun g => bernsteinRowCheck g.a (if g.a then nhT' else nhF') g) &&
      checkBatchesGo ph12' densF' densT' ep' ep2' ep3' ez' ez2' ez3' aez' aez2' aez3'
        powTTable' powZTable' aPowT' aPowZ' cbs cb.m pDir' pTr' aPhTr'

-- Check all batches using ONE shared forced grid + Horner paired density + incremental power stepping!
def checkBatchesFast (maxEll : ℕ) (batches : List CenterBatch) : Bool :=
  (gridExpOk && expNeg0Ok && atomOk && batchesSorted 0 batches) &&
  (forceCBallList ((List.range 12).map phase12Ball) fun ph12' =>
  forceRBallList ((List.range 56).map fejerNodeBall56) fun nodes' =>
  forceRBallList ((List.range 56).map gridWBall) fun weights' =>
  forceRBallList ((List.range 6).flatMap fun (j : ℕ) => nodes'.map fun nv => ((RBall.rat (2 * (j : ℤ) + 1) 1).add nv).scaleRat 1 12) fun ts' =>
  forceRBallList ((List.range 6).flatMap fun _ => weights') fun ws' =>
  forceCBallList (ts'.map lamBall) fun lams' =>
  forceCBallList (ts'.map itPiBall) fun itPis' =>
  forceCBallList (ts'.map izPiBall) fun izPis' =>
  forceCBallList ((ts'.take 56).map fun t => ((itPiBall t).neg).expFast 2) fun expNeg0' =>
  forceCBallList ((List.range 6).flatMap fun j =>
    let sh := ph12'.getD ((12 - j) % 12) CBall.one
    expNeg0'.map fun e => sh.mul e) fun expNegs' =>
  forceCBallList (izPis'.map fun iz => iz.expFast 6) fun expZs' =>
  forceCBallListList uConst6x6 fun uC6' =>
  forceCBallListList uLin6x6 fun uL6' =>
  forceCBallListList vConst6x6 fun vC6' =>
  forceCBallPairList (mapDensAux approxDensPairAtPt uC6' uL6' vC6' 0 ts' ws' expNegs') fun densPairs' =>
  forceCBallList (densPairs'.map Prod.fst) fun densF' =>
  forceCBallList (densPairs'.map Prod.snd) fun densT' =>
  forceCBallListList (buildPowTableAux itPis' maxEll 1 (List.replicate 336 CBall.one)) fun powTTable' =>
  forceCBallListList (buildPowTableAux izPis' maxEll 1 lams') fun powZTable' =>
  forceCBallList ((List.range 7).map atomCoeffBall) fun aCoeff7' =>
  forceCBallList ((List.range 7).map fun (j : ℕ) => itPiBall (RBall.rat j 6)) fun aIt7' =>
  forceCBallList ((List.range 7).map fun (j : ℕ) => izPiBall (RBall.rat j 6)) fun aIz7' =>
  forceCBallList ((List.range 7).map fun (j : ℕ) => lamBall (RBall.rat j 6)) fun aLam7' =>
  forceCBallList (aIz7'.map fun iz => iz.expFast 6) fun aExpZ7' =>
  forceCBallList (List.zipWith CBall.mul aCoeff7' aLam7') fun aBaseTr7' =>
  forceCBallListList (buildPowTableAux aIt7' maxEll 1 aCoeff7') fun aPowT' =>
  forceCBallListList (buildPowTableAux aIz7' maxEll 1 aBaseTr7') fun aPowZ' =>
  forceCBallList (expNegs'.map CBall.conj) fun ep' =>
  forceCBallList (List.zipWith CBall.mul ep' ep') fun ep2' =>
  forceCBallList (List.zipWith CBall.mul expZs' expZs') fun ez2' =>
  forceCBallList (List.zipWith CBall.mul aExpZ7' aExpZ7') fun aez2' =>
  forceCBallList (List.zipWith CBall.mul ep2' ep') fun ep3' =>
  forceCBallList (List.zipWith CBall.mul ez2' expZs') fun ez3' =>
  forceCBallList (List.zipWith CBall.mul aez2' aExpZ7') fun aez3' =>
  checkBatchesGo ph12' densF' densT' ep' ep2' ep3' expZs' ez2' ez3' aExpZ7' aez2' aez3'
    powTTable' powZTable' aPowT' aPowZ' batches 0 (List.replicate 336 CBall.one) (List.replicate 336 CBall.one) (List.replicate 7 CBall.one))

-- Source power polynomial for approxHJet
noncomputable def approxSourcePower (a : Bool) (m y : ℝ) (nu r : ℕ) : ℝ :=
  (if a then 1 else -1) * approxNormalizedH a m (r + nu) * y ^ r

lemma bernsteinRowCheck_sound (a : Bool) (nhList : List RBall) (g : GapJob) (m : ℝ)
    (hyDen : 0 < g.yDen) (hLDen : 0 < g.LDen)
    (hnh : ∀ r ≤ g.D, (nhList.getD (r + g.nu) RBall.zero).Contains (approxNormalizedH a m (r + g.nu)))
    (hchk : bernsteinRowCheck a nhList g = true) :
    ∀ k : Fin (g.D + 1), (g.LNum : ℝ) / (g.LDen : ℝ) ≤
      powerToBernstein g.D (approxSourcePower a m ((g.yNum : ℝ) / (g.yDen : ℝ)) g.nu) k.val := by
  unfold bernsteinRowCheck at hchk
  simp only [forceRBallList_eq] at hchk
  set y : ℝ := (g.yNum : ℝ) / (g.yDen : ℝ)
  have hT : ∀ (rem : ℕ) (hrem : rem ≤ g.D + 1) (yp : ℤ) (yd : ℕ) (hyd : 0 < yd)
      (hy_eq : (yp : ℝ) / (yd : ℝ) = y ^ (g.D + 1 - rem)),
      let L := bernsteinRowCheck.buildT a nhList g rem yp yd
      L.length = rem ∧ ∀ idx (hidx : idx < rem),
        (L.getD idx RBall.zero).Contains (approxSourcePower a m y g.nu (g.D + 1 - rem + idx)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; simp [bernsteinRowCheck.buildT]
    | succ r ih =>
      intro hrem yp yd hyd hy_eq
      simp only [bernsteinRowCheck.buildT, List.length_cons]
      have hpos_next : 0 < yd * g.yDen := Nat.mul_pos hyd hyDen
      have hy_next : ((yp * g.yNum : ℤ) : ℝ) / ((yd * g.yDen : ℕ) : ℝ) = y ^ (g.D + 1 - r) := by
        have heq : g.D + 1 - r = (g.D + 1 - (r + 1)) + 1 := by omega
        rw [heq, pow_succ, ← hy_eq]; dsimp only [y]; push_cast; ring
      have ih' := ih (by omega) (yp * g.yNum) (yd * g.yDen) hpos_next hy_next
      refine ⟨by rw [ih'.1], fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        have hr0 : g.D + 1 - (r + 1) = g.D - r := by omega
        rw [hr0]
        have h1 := hnh (g.D - r) (by omega)
        have h2 : (if a then nhList.getD (g.D - r + g.nu) RBall.zero else (nhList.getD (g.D - r + g.nu) RBall.zero).neg).Contains
            ((if a then 1 else -1) * approxNormalizedH a m (g.D - r + g.nu)) := by
          cases a
          · simpa using RBall.contains_neg h1
          · simpa using h1
        have h3 := RBall.contains_scaleRat h2 yp hyd
        convert h3 using 1
        unfold approxSourcePower; rw [← hr0, ← hy_eq]; ring
      | succ j =>
        simp only [List.getD_cons_succ]
        have h4 := ih'.2 j (by omega)
        have heq : g.D + 1 - r + j = g.D + 1 - (r + 1) + (j + 1) := by omega
        simpa only [heq] using h4
  have hT0 := hT (g.D + 1) le_rfl 1 1 (by norm_num) (by simp)
  intro k
  have hk := List.all_eq_true.mp hchk k.val (List.mem_range.mpr k.isLt)
  have hgt := of_decide_eq_true hk
  set T := bernsteinRowCheck.buildT a nhList g (g.D + 1) 1 1
  have hsum : (((List.range (k.val + 1)).map fun r =>
      (T.getD r RBall.zero).scaleRat (chooseFast k.val r) (chooseFast g.D r)).foldl RBall.add RBall.zero).Contains
      (powerToBernstein g.D (approxSourcePower a m y g.nu) k.val) := by
    have hfl := foldl_add_contains
      ((List.range (k.val + 1)).map fun r => (T.getD r RBall.zero).scaleRat (chooseFast k.val r) (chooseFast g.D r))
      ((List.range (k.val + 1)).map fun r => ((Nat.choose k.val r : ℝ) / (Nat.choose g.D r : ℝ)) * approxSourcePower a m y g.nu r)
      RBall.zero 0 (by simp) RBall.contains_zero (fun i hi => by
        have hik : i < k.val + 1 := by simpa using hi
        simp only [List.getElem_map, List.getElem_range, chooseFast_eq]
        have hiD : i ≤ g.D := by omega
        have hch : 0 < Nat.choose g.D i := Nat.choose_pos hiD
        have hTi := hT0.2 i (by omega)
        simp only [Nat.sub_self, Nat.zero_add] at hTi
        have hsc := RBall.contains_scaleRat hTi (Nat.choose k.val i) hch
        convert hsc using 1; push_cast; ring)
    rw [zero_add, sum_map_range] at hfl
    exact hfl
  exact (RBall.gt_rat hsum hLDen hgt).le

lemma checkBatchesGo_sound (maxEll : ℕ)
    {ph12 densF densT ep ep2 ep3 ez ez2 ez3 aez aez2 aez3 : List CBall}
    {powTTable powZTable aPowT aPowZ : List (List CBall)}
    (hph12 : ∀ k : ℕ, (ph12.getD (k % 12) CBall.one).Contains (Complex.exp (Complex.I * Real.pi * (k : ℂ) / 6)))
    (hdF_len : densF.length = 336) (hdT_len : densT.length = 336)
    (hdF : ∀ i (hi : i < 336), (densF[i]'(by omega)).Contains (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity false (i / 56) (gridT (i / 56) (i % 56))))
    (hdT : ∀ i (hi : i < 336), (densT[i]'(by omega)).Contains (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity true (i / 56) (gridT (i / 56) (i % 56))))
    (hep_len : ep.length = 336) (hep2_len : ep2.length = 336) (hep3_len : ep3.length = 336)
    (hep : ∀ i (hi : i < 336), (ep[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56))))
    (hep2 : ∀ i (hi : i < 336), (ep2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56)) ^ 2))
    (hep3 : ∀ i (hi : i < 336), (ep3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56)) ^ 3))
    (hez_len : ez.length = 336) (hez2_len : ez2.length = 336) (hez3_len : ez3.length = 336)
    (hez : ∀ i (hi : i < 336), (ez[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56)))))
    (hez2 : ∀ i (hi : i < 336), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56))) ^ 2))
    (hez3 : ∀ i (hi : i < 336), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56))) ^ 3))
    (haez_len : aez.length = 7) (haez2_len : aez2.length = 7) (haez3_len : aez3.length = 7)
    (haez : ∀ j (hj : j < 7), (aez[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6))))
    (haez2 : ∀ j (hj : j < 7), (aez2[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 2))
    (haez3 : ∀ j (hj : j < 7), (aez3[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ 3))
    (hpowT : ∀ ell ≤ maxEll, let row := powTTable.getD ell []
      row.length = 336 ∧ ∀ i (hi : i < 336) (hir : i < row.length), (row[i]'hir).Contains
        ((1 : ℂ) * (Complex.I * Real.pi * gridT (i / 56) (i % 56)) ^ ell / ((ell.factorial : ℕ) : ℂ)))
    (hpowZ : ∀ ell ≤ maxEll, let row := powZTable.getD ell []
      row.length = 336 ∧ ∀ i (hi : i < 336) (hir : i < row.length), (row[i]'hir).Contains
        (lambda (gridT (i / 56) (i % 56)) * (Complex.I * Real.pi * z (gridT (i / 56) (i % 56))) ^ ell / ((ell.factorial : ℕ) : ℂ)))
    (haPowT : ∀ ell ≤ maxEll, let row := aPowT.getD ell []
      row.length = 7 ∧ ∀ j (hj : j < 7) (hjr : j < row.length), (row[j]'hjr).Contains
        ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ)))
    (haPowZ : ∀ ell ≤ maxEll, let row := aPowZ.getD ell []
      row.length = 7 ∧ ∀ j (hj : j < 7) (hjr : j < row.length), (row[j]'hjr).Contains
        (((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
          (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))) :
    ∀ (batches : List CenterBatch) (prevM : ℕ) (curDir curTr aCurTr : List CBall),
      batchesSorted prevM batches = true →
      (hcd_len : curDir.length = 336) → (hct_len : curTr.length = 336) → (hac_len : aCurTr.length = 7) →
      (∀ i (hi : i < 336), (curDir[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56)) ^ prevM)) →
      (∀ i (hi : i < 336), (curTr[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56))) ^ prevM)) →
      (∀ j (hj : j < 7), (aCurTr[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ prevM)) →
      checkBatchesGo ph12 densF densT ep ep2 ep3 ez ez2 ez3 aez aez2 aez3 powTTable powZTable aPowT aPowZ
        batches prevM curDir curTr aCurTr = true →
      ∀ cb ∈ batches, cb.m ≤ 40 → cb.maxEll ≤ maxEll →
        ∀ g ∈ cb.gaps,
          (g.a = false → cb.needFalse = true) →
          (g.a = true → cb.needTrue = true) →
          cb.minEll ≤ g.nu → g.D + g.nu ≤ cb.maxEll → 0 < g.yDen → 0 < g.LDen →
          ∀ k : Fin (g.D + 1), (g.LNum : ℝ) / (g.LDen : ℝ) ≤
            powerToBernstein g.D (approxSourcePower g.a cb.m ((g.yNum : ℝ) / (g.yDen : ℝ)) g.nu) k.val
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _, _, _, _, _, _, _, _, _, _ => by simp at hmem
  | cb0 :: cbs, prevM, curDir, curTr, aCurTr, hsort, hcd_len, hct_len, hac_len, hcd, hct, hac, hchk,
      cb, hcb, hm40, hmaxEll, g, hg, hnf, hnt, hminEll, hDmax, hyDen, hLDen => by
    simp only [batchesSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨hle, hsort'⟩ := hsort
    simp only [checkBatchesGo, forceCBallList_eq, forceRBallList_eq] at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcb0_ok, hrest⟩ := hchk
    set pDir := stepPowList ep ep2 ep3 prevM cb0.m curDir
    set pTr := stepPowList ez ez2 ez3 prevM cb0.m curTr
    set aPhTr := stepPowList aez aez2 aez3 prevM cb0.m aCurTr
    have hstDir := stepPowList_contains (en := ep) (en2 := ep2) (en3 := ep3) (cur := curDir)
      (vals := flatMap6x56 fun j v => Complex.exp (Complex.I * Real.pi * gridT j v))
      hle (by rw [hep_len, flatMap6x56_length]) (by rw [hep2_len, flatMap6x56_length])
      (by rw [hep3_len, flatMap6x56_length]) (by rw [hcd_len, flatMap6x56_length])
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hep i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hep2 i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hep3 i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hcd i hi336)
    have hstTr := stepPowList_contains (en := ez) (en2 := ez2) (en3 := ez3) (cur := curTr)
      (vals := flatMap6x56 fun j v => Complex.exp (Complex.I * Real.pi * z (gridT j v)))
      hle (by rw [hez_len, flatMap6x56_length]) (by rw [hez2_len, flatMap6x56_length])
      (by rw [hez3_len, flatMap6x56_length]) (by rw [hct_len, flatMap6x56_length])
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hez i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hez2 i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hez3 i hi336)
      (fun i hi => by have hi336 : i < 336 := (by simpa [flatMap6x56_length] using hi); simpa only [flatMap6x56_getElem _ i hi336] using hct i hi336)
    have hstATr := stepPowList_contains (en := aez) (en2 := aez2) (en3 := aez3) (cur := aCurTr)
      (vals := (List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)))
      hle (by simp [haez_len]) (by simp [haez2_len]) (by simp [haez3_len]) (by simp [hac_len])
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez2 j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using haez3 j hj7)
      (fun j hj => by have hj7 : j < 7 := (by simpa using hj); simpa [List.getElem_map, List.getElem_range] using hac j hj7)
    have hpDir_len : pDir.length = 336 := by simpa [pDir, flatMap6x56_length] using hstDir.1
    have hpTr_len : pTr.length = 336 := by simpa [pTr, flatMap6x56_length] using hstTr.1
    have haPhTr_len : aPhTr.length = 7 := by simpa [aPhTr] using hstATr.1
    have hpDir_c : ∀ i (hi : i < 336), (pDir[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56)) ^ cb0.m) :=
      fun i hi => by simpa only [pDir, flatMap6x56_getElem _ i hi] using hstDir.2 i (by rw [flatMap6x56_length]; exact hi) (by rw [hpDir_len]; exact hi)
    have hpTr_c : ∀ i (hi : i < 336), (pTr[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56))) ^ cb0.m) :=
      fun i hi => by simpa only [pTr, flatMap6x56_getElem _ i hi] using hstTr.2 i (by rw [flatMap6x56_length]; exact hi) (by rw [hpTr_len]; exact hi)
    have haPhTr_c : ∀ j (hj : j < 7), (aPhTr[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ cb0.m) :=
      fun j hj => by
        have h1 := hstATr.2 j (by simp [hj]) (by rw [haPhTr_len]; exact hj)
        simpa only [aPhTr, List.getElem_map, List.getElem_range] using h1
    rcases List.mem_cons.mp hcb with rfl | htail
    · have hg_ok := List.all_eq_true.mp hcb0_ok g hg
      have hdens_a : ∀ (a : Bool) (i : ℕ) (hi : i < 336),
          ((if a then densT else densF)[i]'(by cases a <;> simp [hdF_len, hdT_len, hi])).Contains
            (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity a (i / 56) (gridT (i / 56) (i % 56))) := by
        intro a i hi; cases a
        · simpa using hdF i hi
        · simpa using hdT i hi
      have hgen : ∀ (a : Bool) (ell : ℕ) (hell_max : ell ≤ maxEll),
          let ad := (dotRe ((List.range 7).map fun j => ph12.getD ((j * cb.m) % 12) CBall.one) (aPowT.getD ell [])).scaleRat (if a then 17 else -13) 1000
          let at_ := (dotRe aPhTr (aPowZ.getD ell [])).scaleRat (if a then -13 else 17) 1000
          let dDir := List.zipWith CBall.mul (if a then densT else densF) pDir
          let dTr := List.zipWith CBall.mul (if a then densF else densT) pTr
          let qd := (dotRe dDir (powTTable.getD ell [])).widen (6 * 10 ^ 12)
          let qt := (dotRe dTr (powZTable.getD ell [])).widen (6 * 10 ^ 12)
          ((ad.add at_).add (qd.add qt)).Contains (approxNormalizedH a cb.m ell) := by
        intro a ell hell_max
        have ha1 : ((dotRe ((List.range 7).map fun j => ph12.getD ((j * cb.m) % 12) CBall.one)
            (aPowT.getD ell [])).scaleRat (if a then 17 else -13) 1000).Contains (approxDirectAtom a cb.m ell).re := by
          have harT := haPowT ell hell_max
          have hdot := dotRe_contains (xs := (List.range 7).map fun j => ph12.getD ((j * cb.m) % 12) CBall.one)
            (ys := aPowT.getD ell [])
            (zs := (List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * ((j : ℝ) / 6) * cb.m))
            (ws := (List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
              (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))
            (by simp) (by rw [harT.1]; simp) (by rw [harT.1]; simp)
            (fun i hi => by
              have hi7 : i < 7 := by simpa using hi
              simp only [List.getElem_map, List.getElem_range]
              convert hph12 (i * cb.m) using 1; congr 1; push_cast; ring)
            (fun i hi => by
              have hi7 : i < 7 := by rw [harT.1] at hi; exact hi
              simpa only [List.getElem_map, List.getElem_range] using harT.2 i hi7 hi)
          have hIcc6 : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
          have hterm : ∀ j : ℕ, (Complex.exp (Complex.I * Real.pi * ((j : ℝ) / 6) * cb.m) *
                ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
                  (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))).re =
              ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * complexDirectFactor cb.m 1 ell ((j : ℝ) / 6)).re := by
            intro j; unfold complexDirectFactor; congr 1; push_cast; ring
          have hzip : List.zipWith (fun z w => (z * w).re)
              ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * ((j : ℝ) / 6) * cb.m))
              ((List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
                (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ)) =
              (List.range 7).map fun (j : ℕ) =>
                ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * complexDirectFactor cb.m 1 ell ((j : ℝ) / 6)).re := by
            apply List.ext_getElem (by simp)
            intro i h1 _
            simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
            exact hterm i
          have hsum_eq : (List.zipWith (fun z w => (z * w).re)
              ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * ((j : ℝ) / 6) * cb.m))
              ((List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) *
                (Complex.I * Real.pi * ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))).sum =
              (Pcoeff 0 * complexDirectFactor cb.m 1 ell 0 +
                ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * complexDirectFactor cb.m 1 ell ((j : ℝ) / 6)).re := by
            rw [hzip, hIcc6, List.range_eq_range', show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] by rfl]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
              Complex.add_re, Nat.cast_zero, Complex.ofReal_zero, zero_div, ite_true,
              show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
              show (4 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 0 by decide, ite_false]
          rw [hsum_eq] at hdot
          have hsc := RBall.contains_scaleRat hdot (if a then 17 else -13) (by norm_num : 0 < 1000)
          convert hsc using 1
          unfold approxDirectAtom
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          cases a <;> simp [approxData, fixed₁, fixed₂] <;> ring
        have ha2 : ((dotRe aPhTr (aPowZ.getD ell [])).scaleRat (if a then -13 else 17) 1000).Contains
            (approxTransAtom a cb.m ell).re := by
          have harZ := haPowZ ell hell_max
          have hdot := dotRe_contains (xs := aPhTr) (ys := aPowZ.getD ell [])
            (zs := (List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * cb.m))
            (ws := (List.range 7).map fun (j : ℕ) => ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
              (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))
            (by simp [haPhTr_len]) (by rw [harZ.1]; simp) (by rw [haPhTr_len, harZ.1])
            (fun i hi => by
              have hi7 : i < 7 := by omega
              simp only [List.getElem_map, List.getElem_range]
              convert haPhTr_c i hi7 using 1; rw [← Complex.exp_nat_mul]; congr 1; ring)
            (fun i hi => by
              have hi7 : i < 7 := by rw [harZ.1] at hi; exact hi
              simpa only [List.getElem_map, List.getElem_range] using harZ.2 i hi7 hi)
          have htr_pt : ∀ j : ℕ, Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * cb.m) *
              (((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
                (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ)) =
              (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * complexTransformedFactor cb.m 1 ell ((j : ℝ) / 6) := by
            intro j; unfold complexTransformedFactor
            rw [show ((j : ℝ) : ℂ) / 6 = (((j : ℝ) / 6 : ℝ) : ℂ) by push_cast; rfl, complexLambda_real, complexZ_real]
            push_cast; ring
          have htr_re : ∀ j : ℕ, (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * cb.m) *
              (((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
                (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))).re =
              ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * complexTransformedFactor cb.m 1 ell ((j : ℝ) / 6)).re :=
            fun j => congrArg Complex.re (htr_pt j)
          have hIcc6 : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
          have hzip : List.zipWith (fun z w => (z * w).re)
              ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * cb.m))
              ((List.range 7).map fun (j : ℕ) => ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
                (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ)) =
              (List.range 7).map fun (j : ℕ) =>
                ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * complexTransformedFactor cb.m 1 ell ((j : ℝ) / 6)).re := by
            apply List.ext_getElem (by simp)
            intro i h1 _
            simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
            exact htr_re i
          have hsum_eq : (List.zipWith (fun z w => (z * w).re)
              ((List.range 7).map fun (j : ℕ) => Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * cb.m))
              ((List.range 7).map fun (j : ℕ) => ((if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6)) *
                (Complex.I * Real.pi * z ((j : ℝ) / 6)) ^ ell / ((ell.factorial : ℕ) : ℂ))).sum =
              (Pcoeff 0 * complexTransformedFactor cb.m 1 ell 0 +
                ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * complexTransformedFactor cb.m 1 ell ((j : ℝ) / 6)).re := by
            rw [hzip, hIcc6, List.range_eq_range', show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] by rfl]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
              Complex.add_re, Nat.cast_zero, Complex.ofReal_zero, zero_div, ite_true,
              show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
              show (4 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 0 by decide, ite_false]
          rw [hsum_eq] at hdot
          have hsc := RBall.contains_scaleRat hdot (if a then -13 else 17) (by norm_num : 0 < 1000)
          convert hsc using 1
          unfold approxTransAtom
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          cases a <;> simp [approxData, fixed₁, fixed₂] <;> ring
        have hqd : ((dotRe (List.zipWith CBall.mul (if a then densT else densF) pDir) (powTTable.getD ell [])).widen (6 * 10 ^ 12)).Contains
            ((∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
              approxComplexDensity a j.val t * complexDirectFactor cb.m 1 ell t).re) := by
          have hrowT := hpowT ell hell_max
          have hda_len : (if a then densT else densF).length = 336 := by cases a <;> simp [hdF_len, hdT_len]
          set f1 := fun j v => (((gridW v : ℝ) : ℂ) * approxComplexDensity a j (gridT j v)) * Complex.exp (Complex.I * Real.pi * gridT j v * cb.m)
          set f2 := fun j v => (1 : ℂ) * (Complex.I * Real.pi * gridT j v) ^ ell / ((ell.factorial : ℕ) : ℂ)
          have hdot := dotRe_contains (xs := List.zipWith CBall.mul (if a then densT else densF) pDir)
            (ys := powTTable.getD ell []) (zs := flatMap6x56 f1) (ws := flatMap6x56 f2)
            (by simp [hda_len, hpDir_len, flatMap6x56_length]) (by rw [hrowT.1, flatMap6x56_length])
            (by rw [hrowT.1]; simp [hda_len, hpDir_len])
            (fun i hi => by
              have hi336 : i < 336 := by simpa [hda_len, hpDir_len] using hi
              simp only [List.getElem_zipWith, flatMap6x56_getElem _ i hi336, f1]
              have h2 : (pDir[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56) * cb.m)) := by
                convert hpDir_c i hi336 using 1; rw [← Complex.exp_nat_mul]; congr 1; ring
              exact CBall.contains_mul (hdens_a a i hi336) h2)
            (fun i hi => by
              have hi336 : i < 336 := by omega
              simpa only [flatMap6x56_getElem _ i hi336, f2] using hrowT.2 i hi336 hi)
          rw [list_sum_flatMap6x56_zipWith] at hdot
          have herr := fejer56_sum_error (g := fun j t => approxComplexDensity a j t * complexDirectFactor cb.m 1 ell t)
            (M := 2 * (10 : ℝ) ^ 21) (by positivity)
            (fun j => ((approxComplexDensity_differentiable a j.val).mul (complexDirectFactor_differentiable cb.m 1 ell)).diffContOnCl)
            (fun j t ht => approxDirectIntegrand_disk_bound a j.isLt (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le) hm40 ell)
          have hsum_eq : (∑ j : Fin 6, ∑ v : Fin 56, f1 j.val v.val * f2 j.val v.val) =
              ∑ j : Fin 6, ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) *
                (approxComplexDensity a j.val (gridT j.val v.val) * complexDirectFactor cb.m 1 ell (gridT j.val v.val)) := by
            apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro v _
            dsimp only [f1, f2, complexDirectFactor]; push_cast; ring
          rw [hsum_eq] at hdot
          apply RBall.contains_widen hdot
          have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
                approxComplexDensity a j.val t * complexDirectFactor cb.m 1 ell t).re -
              (∑ j : Fin 6, ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) *
                (approxComplexDensity a j.val (gridT j.val v.val) * complexDirectFactor cb.m 1 ell (gridT j.val v.val))).re| ≤
              2 * (10 : ℝ) ^ 21 * (3 / (10 : ℝ) ^ 29) := by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer56_factor_lt.le (by positivity)))
          calc (scale : ℝ) * _ ≤ (scale : ℝ) * (2 * (10 : ℝ) ^ 21 * (3 / (10 : ℝ) ^ 29)) :=
                mul_le_mul_of_nonneg_left habs scale_pos.le
            _ ≤ ((6 * 10 ^ 12 : ℕ) : ℝ) := by norm_num [scale]
        have hqt : ((dotRe (List.zipWith CBall.mul (if a then densF else densT) pTr) (powZTable.getD ell [])).widen (6 * 10 ^ 12)).Contains
            ((∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
              approxComplexDensity (!a) j.val t * complexTransformedFactor cb.m 1 ell t).re) := by
          have hrowZ := hpowZ ell hell_max
          have hdna_len : (if a then densF else densT).length = 336 := by cases a <;> simp [hdF_len, hdT_len]
          set f1 := fun j v => (((gridW v : ℝ) : ℂ) * approxComplexDensity (!a) j (gridT j v)) * Complex.exp (Complex.I * Real.pi * z (gridT j v) * cb.m)
          set f2 := fun j v => lambda (gridT j v) * (Complex.I * Real.pi * z (gridT j v)) ^ ell / ((ell.factorial : ℕ) : ℂ)
          have hdot := dotRe_contains (xs := List.zipWith CBall.mul (if a then densF else densT) pTr)
            (ys := powZTable.getD ell []) (zs := flatMap6x56 f1) (ws := flatMap6x56 f2)
            (by simp [hdna_len, hpTr_len, flatMap6x56_length]) (by rw [hrowZ.1, flatMap6x56_length])
            (by rw [hrowZ.1]; simp [hdna_len, hpTr_len])
            (fun i hi => by
              have hi336 : i < 336 := by simpa [hdna_len, hpTr_len] using hi
              simp only [List.getElem_zipWith, flatMap6x56_getElem _ i hi336, f1]
              have h1 : ((if a then densF else densT)[i]'(by omega)).Contains
                  (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity (!a) (i / 56) (gridT (i / 56) (i % 56))) := by
                cases a
                · simpa using hdT i hi336
                · simpa using hdF i hi336
              have h2 : (pTr[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56)) * cb.m)) := by
                convert hpTr_c i hi336 using 1; rw [← Complex.exp_nat_mul]; congr 1; ring
              exact CBall.contains_mul h1 h2)
            (fun i hi => by
              have hi336 : i < 336 := by omega
              simpa only [flatMap6x56_getElem _ i hi336, f2] using hrowZ.2 i hi336 hi)
          rw [list_sum_flatMap6x56_zipWith] at hdot
          have herr := fejer56_sum_error (g := fun j t => approxComplexDensity (!a) j t * complexTransformedFactor cb.m 1 ell t)
            (M := 2 * (10 : ℝ) ^ 21) (by positivity)
            (fun j => ⟨fun t ht => ((approxComplexDensity_differentiable (!a) j.val).differentiableAt.differentiableWithinAt.mul
                ((complexTransformedFactor_diffContOnCl j.isLt cb.m 1 ell).differentiableOn t ht)),
              ((approxComplexDensity_differentiable (!a) j.val).continuous.continuousOn.mul
                (complexTransformedFactor_diffContOnCl j.isLt cb.m 1 ell).continuousOn)⟩)
            (fun j t ht => approxTransformedIntegrand_disk_bound (!a) j.isLt (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le) hm40 ell)
          have hsum_eq : (∑ j : Fin 6, ∑ v : Fin 56, f1 j.val v.val * f2 j.val v.val) =
              ∑ j : Fin 6, ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) *
                (approxComplexDensity (!a) j.val (gridT j.val v.val) * complexTransformedFactor cb.m 1 ell (gridT j.val v.val)) := by
            apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro v _
            dsimp only [f1, f2, complexTransformedFactor]
            change _ = _ * (_ * (complexLambda ((gridT j.val v.val : ℝ) : ℂ) * _ * _ / _))
            rw [complexLambda_real, complexZ_real]; push_cast; ring
          rw [hsum_eq] at hdot
          apply RBall.contains_widen hdot
          have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
                approxComplexDensity (!a) j.val t * complexTransformedFactor cb.m 1 ell t).re -
              (∑ j : Fin 6, ∑ v : Fin 56, ((gridW v.val : ℝ) : ℂ) *
                (approxComplexDensity (!a) j.val (gridT j.val v.val) * complexTransformedFactor cb.m 1 ell (gridT j.val v.val))).re| ≤
              2 * (10 : ℝ) ^ 21 * (3 / (10 : ℝ) ^ 29) := by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer56_factor_lt.le (by positivity)))
          calc (scale : ℝ) * _ ≤ (scale : ℝ) * (2 * (10 : ℝ) ^ 21 * (3 / (10 : ℝ) ^ 29)) :=
                mul_le_mul_of_nonneg_left habs scale_pos.le
            _ ≤ ((6 * 10 ^ 12 : ℕ) : ℝ) := by norm_num [scale]
        rw [approxNormalizedH_decomp]
        have htot := RBall.contains_add (RBall.contains_add ha1 ha2) (RBall.contains_add hqd hqt)
        convert htot using 1; ring
      apply bernsteinRowCheck_sound g.a _ g cb.m hyDen hLDen _ hg_ok
      intro r hr
      have hell_max : r + g.nu ≤ maxEll := by omega
      have hnotlt : ¬ (r + g.nu < cb.minEll) := by omega
      cases hga : g.a
      · have hnf' := hnf hga
        simp only [Bool.false_eq_true, ite_false, hnf', ite_true]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, hnotlt, ite_false]
        simpa using hgen false (r + g.nu) hell_max
      · have hnt' := hnt hga
        simp only [ite_true, hnt']
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, hnotlt, ite_false]
        simpa using hgen true (r + g.nu) hell_max
    · exact checkBatchesGo_sound maxEll hph12 hdF_len hdT_len hdF hdT hep_len hep2_len hep3_len
        hep hep2 hep3 hez_len hez2_len hez3_len hez hez2 hez3 haez_len haez2_len haez3_len
        haez haez2 haez3 hpowT hpowZ haPowT haPowZ cbs cb0.m pDir pTr aPhTr hsort'
        hpDir_len hpTr_len haPhTr_len hpDir_c hpTr_c haPhTr_c hrest cb htail hm40 hmaxEll g hg
        hnf hnt hminEll hDmax hyDen hLDen

-- Soundness of checkBatchesFast: extracts verified Bernstein lower bounds for EVERY job in batches!
lemma checkBatchesFast_sound (maxEll : ℕ) (batches : List CenterBatch)
    (hfast : checkBatchesFast maxEll batches = true) :
    ∀ cb ∈ batches, cb.m ≤ 40 → cb.maxEll ≤ maxEll →
      ∀ g ∈ cb.gaps,
        (g.a = false → cb.needFalse = true) →
        (g.a = true → cb.needTrue = true) →
        cb.minEll ≤ g.nu → g.D + g.nu ≤ cb.maxEll → 0 < g.yDen → 0 < g.LDen →
        ∀ k : Fin (g.D + 1), (g.LNum : ℝ) / (g.LDen : ℝ) ≤
          powerToBernstein g.D (approxSourcePower g.a cb.m ((g.yNum : ℝ) / (g.yDen : ℝ)) g.nu) k.val := by
  unfold checkBatchesFast at hfast
  rw [Bool.and_eq_true] at hfast
  obtain ⟨hpre, hfast⟩ := hfast
  simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨hgridOk, hexp0Ok⟩, hatomOk⟩, hsorted⟩ := hpre
  -- Step-by-step peeling of force* into OPAQUE FVars via `of_force` (ZERO term duplication, ZERO whnf timeout!)
  refine of_force forceCBallList_eq hfast fun ph12 hph12_def hfast => ?_
  refine of_force forceRBallList_eq hfast fun nodes hnodes_def hfast => ?_
  refine of_force forceRBallList_eq hfast fun weights hweights_def hfast => ?_
  refine of_force forceRBallList_eq hfast fun ts hts_def hfast => ?_
  refine of_force forceRBallList_eq hfast fun ws hws_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun lams hlams_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun itPis hitPis_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun izPis hizPis_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun expNeg0 hexpNeg0_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun expNegs hexpNegs_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun expZs hexpZs_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun uC6 huC6_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun uL6 huL6_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun vC6 hvC6_def hfast => ?_
  refine of_force forceCBallPairList_eq hfast fun densPairs hdensPairs_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun densF hdensF_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun densT hdensT_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun powTTable hpowTTable_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun powZTable hpowZTable_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aCoeff7 haCoeff7_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aIt7 haIt7_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aIz7 haIz7_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aLam7 haLam7_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aExpZ7 haExpZ7_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aBaseTr7 haBaseTr7_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun aPowT haPowT_def hfast => ?_
  refine of_force forceCBallListList_eq hfast fun aPowZ haPowZ_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun ep hep_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun ep2 hep2_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun ez2 hez2_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aez2 haez2_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun ep3 hep3_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun ez3 hez3_def hfast => ?_
  refine of_force forceCBallList_eq hfast fun aez3 haez3_def hfast => ?_
  have hph12_get : ∀ k : ℕ, ph12.getD (k % 12) CBall.one = phase12Ball k := by
    intro k
    rw [List.getD_eq_getElem _ _ (by simp [hph12_def]; exact Nat.mod_lt k (by omega))]
    simp [hph12_def, phase12Ball]
  have hph12_c : ∀ k : ℕ, (ph12.getD (k % 12) CBall.one).Contains (Complex.exp (Complex.I * Real.pi * (k : ℂ) / 6)) :=
    fun k => by rw [hph12_get]; exact phase12Ball_contains k
  have hts_eq : ts = flatMap6x56 gridTBall := by
    simp only [hts_def, hnodes_def, List.map_map]; exact flatMap6x56_congr fun _ _ => rfl
  have hws_eq : ws = flatMap6x56 (fun _ v => gridWBall v) := by
    simp only [hws_def, hweights_def]; exact flatMap6x56_congr fun _ _ => rfl
  have hts_get : ∀ i (hi : i < 336), ts.getD i RBall.zero = gridTBall (i / 56) (i % 56) := by
    intro i hi; rw [List.getD_eq_getElem _ _ (by rw [hts_eq, flatMap6x56_length]; exact hi)]
    simp only [hts_eq, flatMap6x56_getElem _ i hi]
  have hws_get : ∀ i (hi : i < 336), ws.getD i RBall.zero = gridWBall (i % 56) := by
    intro i hi; rw [List.getD_eq_getElem _ _ (by rw [hws_eq, flatMap6x56_length]; exact hi)]
    simp only [hws_eq, flatMap6x56_getElem _ i hi]
  have hexp0_eq : expNeg0 = (List.range 56).map expNeg0Ball := by
    rw [hexpNeg0_def]
    apply List.ext_getElem
    · simp [hts_eq, flatMap6x56_length]
    · intro v hv1 hv2
      have hv56 : v < 56 := by simpa using hv2
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      simp only [hts_eq, flatMap6x56_getElem _ v (by omega), Nat.div_eq_of_lt hv56, Nat.mod_eq_of_lt hv56]
      rfl
  have hexpNeg_eq : expNegs = flatMap6x56 expNegGridBall := by
    rw [hexpNegs_def, hexp0_eq]
    have hsh : ∀ j : ℕ, ph12.getD ((12 - j) % 12) CBall.one = phase12Ball ((12 - j) % 12) := fun j => by
      rw [hph12_get (12 - j)]; simp [phase12Ball]
    simp only [hsh, List.map_map]; exact flatMap6x56_congr fun _ _ => rfl
  have hlams_eq : lams = flatMap6x56 (fun j v => lamBall (gridTBall j v)) := by
    simp only [hlams_def, hts_eq, flatMap6x56, List.map_flatMap, List.map_map]
    exact flatMap6x56_congr fun _ _ => rfl
  have hit_eq : itPis = flatMap6x56 (fun j v => itPiBall (gridTBall j v)) := by
    simp only [hitPis_def, hts_eq, flatMap6x56, List.map_flatMap, List.map_map]
    exact flatMap6x56_congr fun _ _ => rfl
  have hiz_eq : izPis = flatMap6x56 (fun j v => izPiBall (gridTBall j v)) := by
    simp only [hizPis_def, hts_eq, flatMap6x56, List.map_flatMap, List.map_map]
    exact flatMap6x56_congr fun _ _ => rfl
  have hexpZ_eq : expZs = flatMap6x56 expZGridBall := by
    simp only [hexpZs_def, hiz_eq, flatMap6x56, List.map_flatMap, List.map_map]
    exact flatMap6x56_congr fun _ _ => rfl
  have hts_len : ts.length = 336 := by rw [hts_eq, flatMap6x56_length]
  have hws_len : ws.length = 336 := by rw [hws_eq, flatMap6x56_length]
  have hexpNeg_len : expNegs.length = 336 := by rw [hexpNeg_eq, flatMap6x56_length]
  have hexpZ_len : expZs.length = 336 := by rw [hexpZ_eq, flatMap6x56_length]
  -- Densities containment via linear mapDensAux + Horner paired evaluator
  have hdp_len : densPairs.length = 336 := by
    rw [hdensPairs_def, mapDensAux_length, hts_len, hws_len, hexpNeg_len]; decide
  have hdensF_len : densF.length = 336 := by rw [hdensF_def, List.length_map, hdp_len]
  have hdensT_len : densT.length = 336 := by rw [hdensT_def, List.length_map, hdp_len]
  have hdens_c : ∀ i (hi : i < 336),
      (densF[i]'(by omega)).Contains
        (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity false (i / 56) (gridT (i / 56) (i % 56))) ∧
      (densT[i]'(by omega)).Contains
        (((gridW (i % 56) : ℝ) : ℂ) * approxComplexDensity true (i / 56) (gridT (i / 56) (i % 56))) := by
    intro i hi
    have hgi : (densPairs[i]'(by omega)) =
        approxDensPairAtPt (uConst6x6.getD (i / 56) []) (uLin6x6.getD (i / 56) []) (vConst6x6.getD (i / 56) [])
          (gridTBall (i / 56) (i % 56)) (gridWBall (i % 56)) (expNegGridBall (i / 56) (i % 56)) := by
      simp only [hdensPairs_def, mapDensAux_getElem, huC6_def, huL6_def, hvC6_def, Nat.zero_add]
      simp only [hts_eq, hws_eq, hexpNeg_eq, flatMap6x56_getElem _ i hi]
    simp only [hdensF_def, hdensT_def, List.getElem_map, hgi]
    exact approxDensPairAtPt_contains (by omega) (gridTBall_contains _ _) (gridWBall_contains _)
      (expNegGridBall_contains hexp0Ok (by omega) (Nat.mod_lt _ (by omega)))
  -- ep, ez, aExpZ7 and squares/cubes containment
  have hep_len : ep.length = 336 := by rw [hep_def, List.length_map, hexpNeg_len]
  have hep_c : ∀ i (hi : i < 336), (ep[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56))) := by
    intro i hi
    simp only [hep_def, List.getElem_map, hexpNeg_eq, flatMap6x56_getElem _ i hi]
    have h := CBall.contains_conj (expNegGridBall_contains hexp0Ok (j := i / 56) (v := i % 56) (by omega) (Nat.mod_lt _ (by omega)))
    have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * Real.pi * gridT (i / 56) (i % 56))) =
        Complex.exp (Complex.I * Real.pi * gridT (i / 56) (i % 56)) := by
      rw [← Complex.exp_conj]; apply congrArg Complex.exp
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    rwa [hconj] at h
  have hez_c : ∀ i (hi : i < 336), (expZs[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 56) (i % 56)))) := by
    intro i hi
    simp only [hexpZ_eq, flatMap6x56_getElem _ i hi]
    exact expZGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have haez_len : aExpZ7.length = 7 := by rw [haExpZ7_def, haIz7_def, List.length_map, List.length_map, List.length_range]
  have haez_c : ∀ j (hj : j < 7), (aExpZ7[j]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6))) := by
    intro j hj
    have hchk := List.all_eq_true.mp hatomOk j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [haExpZ7_def, haIz7_def, List.getElem_map, List.getElem_range]
    have hr : (RBall.rat j 6).Contains ((j : ℝ) / 6) := by
      simpa only [Int.cast_natCast, Nat.cast_ofNat] using RBall.contains_rat j (by norm_num : 0 < 6)
    exact CBall.contains_expFast (izPiBall_contains hr hchk.1) 6 hchk.2
  -- Power tables containment (zero slow `simpa`!)
  have hit_cont : ∀ i (hi : i < itPis.length),
      (itPis[i]).Contains ((flatMap6x56 fun j v => Complex.I * Real.pi * gridT j v)[i]'(by rw [flatMap6x56_length]; rw [hit_eq, flatMap6x56_length] at hi; exact hi)) := by
    intro i hi
    have hi336 : i < 336 := by rw [hit_eq, flatMap6x56_length] at hi; exact hi
    simp only [hit_eq, flatMap6x56_getElem _ i hi336]
    exact itPiBall_contains (gridTBall_contains _ _)
  have hiz_cont : ∀ i (hi : i < izPis.length),
      (izPis[i]).Contains ((flatMap6x56 fun j v => Complex.I * Real.pi * z (gridT j v))[i]'(by rw [flatMap6x56_length]; rw [hiz_eq, flatMap6x56_length] at hi; exact hi)) := by
    intro i hi
    have hi336 : i < 336 := by rw [hiz_eq, flatMap6x56_length] at hi; exact hi
    simp only [hiz_eq, flatMap6x56_getElem _ i hi336]
    exact izPiGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hpowT_raw := buildPowTableAux_getElem_contains (factor := itPis)
    (fvals := flatMap6x56 fun j v => Complex.I * Real.pi * gridT j v)
    (by rw [hit_eq, flatMap6x56_length, flatMap6x56_length]) hit_cont
    maxEll 1 (List.replicate 336 CBall.one) (flatMap6x56 fun _ _ => (1 : ℂ))
    (by rw [List.length_replicate, flatMap6x56_length])
    (by rw [flatMap6x56_length, flatMap6x56_length]) le_rfl (fun i hi => by
      have hi336 : i < 336 := by rw [List.length_replicate] at hi; exact hi
      simp only [List.getElem_replicate, flatMap6x56_getElem _ i hi336, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one]
      exact CBall.contains_one)
  have hpowZ_raw := buildPowTableAux_getElem_contains (factor := izPis)
    (fvals := flatMap6x56 fun j v => Complex.I * Real.pi * z (gridT j v))
    (by rw [hiz_eq, flatMap6x56_length, flatMap6x56_length]) hiz_cont
    maxEll 1 lams (flatMap6x56 fun j v => lambda (gridT j v))
    (by rw [hlams_eq, flatMap6x56_length, flatMap6x56_length])
    (by rw [flatMap6x56_length, flatMap6x56_length]) le_rfl (fun i hi => by
      have hi336 : i < 336 := by rw [hlams_eq, flatMap6x56_length] at hi; exact hi
      simp only [hlams_eq, flatMap6x56_getElem _ i hi336, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one]
      exact lamGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega)))
  have haPowT_raw := buildPowTableAux_getElem_contains (factor := aIt7)
    (fvals := (List.range 7).map fun (j : ℕ) => Complex.I * Real.pi * ((j : ℝ) / 6))
    (by rw [haIt7_def, List.length_map, List.length_map]) (fun i hi => by
      have hi7 : i < 7 := by rw [haIt7_def, List.length_map, List.length_range] at hi; exact hi
      simp only [haIt7_def, List.getElem_map, List.getElem_range]
      have hr : (RBall.rat i 6).Contains ((i : ℝ) / 6) := by
        simpa only [Int.cast_natCast, Nat.cast_ofNat] using RBall.contains_rat i (by norm_num : 0 < 6)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using itPiBall_contains hr)
    maxEll 1 aCoeff7 ((List.range 7).map fun (j : ℕ) => if j = 0 then Pcoeff 0 else 2 * Pcoeff j)
    (by rw [haCoeff7_def, List.length_map, List.length_map]) (by rw [List.length_map, List.length_map]) le_rfl (fun i hi => by
      have hi7 : i < 7 := by rw [haCoeff7_def, List.length_map, List.length_range] at hi; exact hi
      simp only [haCoeff7_def, List.getElem_map, List.getElem_range, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one]
      exact atomCoeffBall_contains i)
  have haPowZ_raw := buildPowTableAux_getElem_contains (factor := aIz7)
    (fvals := (List.range 7).map fun (j : ℕ) => Complex.I * Real.pi * z ((j : ℝ) / 6))
    (by rw [haIz7_def, List.length_map, List.length_map]) (fun i hi => by
      have hi7 : i < 7 := by rw [haIz7_def, List.length_map, List.length_range] at hi; exact hi
      have hchk := List.all_eq_true.mp hatomOk i (List.mem_range.mpr hi7)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [haIz7_def, List.getElem_map, List.getElem_range]
      have hr : (RBall.rat i 6).Contains ((i : ℝ) / 6) := by
        simpa only [Int.cast_natCast, Nat.cast_ofNat] using RBall.contains_rat i (by norm_num : 0 < 6)
      exact izPiBall_contains hr hchk.1)
    maxEll 1 aBaseTr7 ((List.range 7).map fun (j : ℕ) => (if j = 0 then Pcoeff 0 else 2 * Pcoeff j) * lambda ((j : ℝ) / 6))
    (by rw [haBaseTr7_def, List.length_zipWith, haCoeff7_def, haLam7_def, List.length_map, List.length_map, List.length_map, min_self])
    (by rw [List.length_map, List.length_map]) le_rfl (fun i hi => by
      have hi7 : i < 7 := by rw [haBaseTr7_def, List.length_zipWith, haCoeff7_def, haLam7_def, List.length_map, List.length_map, List.length_range, min_self] at hi; exact hi
      have hchk := List.all_eq_true.mp hatomOk i (List.mem_range.mpr hi7)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [haBaseTr7_def, haCoeff7_def, haLam7_def, List.getElem_zipWith, List.getElem_map, List.getElem_range,
        Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have hr : (RBall.rat i 6).Contains ((i : ℝ) / 6) := by
        simpa only [Int.cast_natCast, Nat.cast_ofNat] using RBall.contains_rat i (by norm_num : 0 < 6)
      exact CBall.contains_mul (atomCoeffBall_contains i) (lamBall_contains hr hchk.1))
  exact checkBatchesGo_sound maxEll hph12_c
    hdensF_len hdensT_len
    (fun i hi => (hdens_c i hi).1) (fun i hi => (hdens_c i hi).2)
    hep_len (by rw [hep2_def, List.length_zipWith, hep_len, min_self]) (by rw [hep3_def, List.length_zipWith, hep2_def, List.length_zipWith, hep_len, min_self, min_self]) hep_c
    (fun i hi => by simp only [hep2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hep_c i hi) (hep_c i hi))
    (fun i hi => by simp only [hep3_def, hep2_def, List.getElem_zipWith]; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]; exact CBall.contains_mul (CBall.contains_mul (hep_c i hi) (hep_c i hi)) (hep_c i hi))
    hexpZ_len (by rw [hez2_def, List.length_zipWith, hexpZ_len, min_self]) (by rw [hez3_def, List.length_zipWith, hez2_def, List.length_zipWith, hexpZ_len, min_self, min_self]) hez_c
    (fun i hi => by simp only [hez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hez_c i hi) (hez_c i hi))
    (fun i hi => by simp only [hez3_def, hez2_def, List.getElem_zipWith]; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]; exact CBall.contains_mul (CBall.contains_mul (hez_c i hi) (hez_c i hi)) (hez_c i hi))
    haez_len (by rw [haez2_def, List.length_zipWith, haez_len, min_self]) (by rw [haez3_def, List.length_zipWith, haez2_def, List.length_zipWith, haez_len, min_self, min_self]) haez_c
    (fun j hj => by simp only [haez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (haez_c j hj) (haez_c j hj))
    (fun j hj => by simp only [haez3_def, haez2_def, List.getElem_zipWith]; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]; exact CBall.contains_mul (CBall.contains_mul (haez_c j hj) (haez_c j hj)) (haez_c j hj))
    (fun ell hell => by
      dsimp only; rw [hpowTTable_def]
      have hr := hpowT_raw ell hell
      rw [List.getD_eq_getElem _ _ (by rw [buildPowTableAux_length]; omega)]
      refine ⟨hr.1.trans (flatMap6x56_length _), fun i hi hir => ?_⟩
      convert hr.2 i (by rw [flatMap6x56_length]; exact hi) hir using 1
      rw [flatMap6x56_getElem _ i hi, flatMap6x56_getElem _ i hi, Nat.sub_self, Nat.zero_add])
    (fun ell hell => by
      dsimp only; rw [hpowZTable_def]
      have hr := hpowZ_raw ell hell
      rw [List.getD_eq_getElem _ _ (by rw [buildPowTableAux_length]; omega)]
      refine ⟨hr.1.trans (flatMap6x56_length _), fun i hi hir => ?_⟩
      convert hr.2 i (by rw [flatMap6x56_length]; exact hi) hir using 1
      rw [flatMap6x56_getElem _ i hi, flatMap6x56_getElem _ i hi, Nat.sub_self, Nat.zero_add])
    (fun ell hell => by
      dsimp only; rw [haPowT_def]
      have hr := haPowT_raw ell hell
      rw [List.getD_eq_getElem _ _ (by rw [buildPowTableAux_length]; omega)]
      refine ⟨hr.1.trans (by rw [List.length_map, List.length_range]), fun j hj hjr => ?_⟩
      convert hr.2 j (by rw [List.length_map, List.length_range]; exact hj) hjr using 1
      simp only [List.getElem_map, List.getElem_range, Nat.sub_self, Nat.zero_add])
    (fun ell hell => by
      dsimp only; rw [haPowZ_def]
      have hr := haPowZ_raw ell hell
      rw [List.getD_eq_getElem _ _ (by rw [buildPowTableAux_length]; omega)]
      refine ⟨hr.1.trans (by rw [List.length_map, List.length_range]), fun j hj hjr => ?_⟩
      convert hr.2 j (by rw [List.length_map, List.length_range]; exact hj) hjr using 1
      simp only [List.getElem_map, List.getElem_range, Nat.sub_self, Nat.zero_add])
    batches 0 (List.replicate 336 CBall.one) (List.replicate 336 CBall.one) (List.replicate 7 CBall.one)
    hsorted (List.length_replicate) (List.length_replicate) (List.length_replicate)
    (fun i hi => by simp only [List.getElem_replicate, pow_zero]; exact CBall.contains_one)
    (fun i hi => by simp only [List.getElem_replicate, pow_zero]; exact CBall.contains_one)
    (fun j hj => by simp only [List.getElem_replicate, pow_zero]; exact CBall.contains_one)
    hfast

-- Candidate sign bridge from ANY (x, y) close to approxList
section CandSign
variable (x1 x2 : X)

noncomputable def candData (a : Bool) : CardinalData := if a then fixed₂ x2 else fixed₁ x1
noncomputable def candJet (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (candData x1 x2 a) ell s + K (candData x1 x2 (!a)) ell s

lemma candJet_deriv (a : Bool) (ell : ℕ) (s : ℝ) :
    HasDerivAt (candJet x1 x2 a ell) (candJet x1 x2 a (ell + 1) s) s :=
  (cardinalSeries_hasDerivAt _ _ _).add (K_hasDerivAt _ _ _)

lemma candJet_sub_approxHJet (a : Bool) (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |candJet x1 x2 a ell s - approxHJet a ell s| ≤
      ‖(candData x1 x2 a).x - (approxData a).x‖ * directEnvelope ell +
      ‖(candData x1 x2 (!a)).x - (approxData (!a)).x‖ * transformEnvelope ell s := by
  have hdiff : candJet x1 x2 a ell s - approxHJet a ell s =
      cardinalSeries (positiveData ((candData x1 x2 a).x - (approxData a).x)) ell s +
      K (positiveData ((candData x1 x2 (!a)).x - (approxData (!a)).x)) ell s := by
    have hcs : cardinalSeries (candData x1 x2 a) ell s - cardinalSeries (approxData a) ell s =
        cardinalSeries (positiveData ((candData x1 x2 a).x - (approxData a).x)) ell s := by
      have hsub_eq : ∀ A B C : ℝ, (A + B) - (A + C) = B - C := fun A B C => by ring
      have he := (cardinalSeries_summable (candData x1 x2 a) ell s).tsum_sub (cardinalSeries_summable (approxData a) ell s)
      have hfix : (candData x1 x2 a).C = (approxData a).C ∧ (candData x1 x2 a).c₀ = (approxData a).c₀ ∧
          (candData x1 x2 a).d₀ = (approxData a).d₀ := by
        cases a <;> simp [candData, approxData, fixed₁, fixed₂]
      simp only [cardinalSeries, positiveData, hfix.1, hfix.2.1, hfix.2.2, zero_mul, zero_add]
      rw [hsub_eq, ← he]
      apply tsum_congr; intro n; simp only [lp.coeFn_sub, Pi.sub_apply]; ring
    have hK : K (candData x1 x2 (!a)) ell s - K (approxData (!a)) ell s =
        K (positiveData ((candData x1 x2 (!a)).x - (approxData (!a)).x)) ell s := by
      have hKsub : ∀ u v : X, K (positiveData (u - v)) ell s = K (positiveData u) ell s - K (positiveData v) ell s := fun u v => by
        rw [sub_eq_add_neg, K_positive_add]
        have hneg : K (positiveData (-v)) ell s = -K (positiveData v) ell s := by
          simpa only [neg_one_smul, neg_one_mul] using K_positive_smul (-1) v ell s
        rw [hneg, sub_eq_add_neg]
      have hKfix : ∀ (C c0 d0 : ℝ) (u v : X),
          K ⟨C, c0, d0, u⟩ ell s - K ⟨C, c0, d0, v⟩ ell s = K (positiveData (u - v)) ell s := by
        intro C c0 d0 u v
        have h1 : ∀ w : X, K ⟨C, c0, d0, w⟩ ell s = K ⟨C, c0, d0, 0⟩ ell s + K (positiveData w) ell s := by
          intro w
          unfold K
          rw [← Complex.add_re]
          congr 1
          simp only [positiveData, Complex.ofReal_zero, zero_mul, zero_add]
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro j hj
          rw [← intervalIntegral.integral_add (piece_integrable _ ell j (Finset.mem_range.mp hj) s)
            (piece_integrable _ ell j (Finset.mem_range.mp hj) s)]
          apply intervalIntegral.integral_congr; intro t _
          dsimp only; rw [← add_mul]; congr 1
          simp only [density, positiveData, lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero,
            zero_mul, add_zero, tsum_zero, zero_add]
        rw [h1 u, h1 v, hKsub]; ring
      cases a <;> simpa [candData, approxData, fixed₁, fixed₂] using hKfix _ _ _ _ _
    unfold candJet approxHJet; linarith
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add (direct_positive_bound _ _ _) ?_)
  have hK := sharp_moment_bound (positiveData ((candData x1 x2 (!a)).x - (approxData (!a)).x)) ell hs
  simp only [positiveData, abs_zero, zero_add, zero_mul, add_zero] at hK
  exact hK

lemma candJet_error_close (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5)
    (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5) (a : Bool) (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |candJet x1 x2 a ell t - approxHJet a ell t| ≤
      (6 : ℝ) / 10 ^ 5 * (directEnvelope ell + transformEnvelope ell s) := by
  apply (candJet_sub_approxHJet x1 x2 a ell (hs.trans hst)).trans
  have ha : ‖(candData x1 x2 a).x - (approxData a).x‖ < 6 / 10 ^ 5 := by cases a <;> simpa [candData, approxData, fixed₁, fixed₂]
  have hna : ‖(candData x1 x2 (!a)).x - (approxData (!a)).x‖ < 6 / 10 ^ 5 := by cases a <;> simpa [candData, approxData, fixed₁, fixed₂]
  have e1 := mul_le_mul_of_nonneg_right ha.le (directEnvelope_nonneg ell)
  have e2 := mul_le_mul hna.le (transformEnvelope_antitone ell hs hst)
    (transformEnvelope_nonneg ell (hs.trans hst)) (by norm_num : (0 : ℝ) ≤ 6 / 10 ^ 5)
  nlinarith

lemma candJet_err_zero (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (a : Bool) {s : ℝ} (hs : 0 ≤ s) : |candJet x1 x2 a 0 s - approxHJet a 0 s| < 8 / 1000 := by
  apply (candJet_error_close x1 x2 h1 h2 a 0 le_rfl hs).trans_lt
  exact (mul_le_mul_of_nonneg_left (add_le_add (directEnvelope_le_rat 0) (by simpa using transformEnvelope_le_rat 0 0)) (by norm_num)).trans_lt pert_zero_cap6

lemma candJet_err_one (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (a : Bool) {s : ℝ} (hs : (1 : ℝ) / 2 ≤ s) : |candJet x1 x2 a 1 s - approxHJet a 1 s| < 22 / 1000 := by
  apply (candJet_error_close x1 x2 h1 h2 a 1 (by norm_num) hs).trans_lt
  exact (mul_le_mul_of_nonneg_left (add_le_add (directEnvelope_le_rat 1) (transformEnvelope_le_half 1)) (by norm_num)).trans_lt pert_one_cap6

lemma candJet_err_two (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (a : Bool) {s : ℝ} (hs : (1 : ℝ) / 2 ≤ s) : |candJet x1 x2 a 2 s - approxHJet a 2 s| / 2 < 22 / 1000 := by
  apply (div_le_div_of_nonneg_right (candJet_error_close x1 x2 h1 h2 a 2 (by norm_num) hs) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (directEnvelope_le_rat 2) (transformEnvelope_le_half 2)) (by norm_num)) (by norm_num)).trans_lt pert_two_cap6

lemma candJet_err_large (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (a : Bool) {s : ℝ} (hs : 2 ≤ s) : |candJet x1 x2 a 2 s - approxHJet a 2 s| / 2 < 4 / 1000 := by
  apply (div_le_div_of_nonneg_right (candJet_error_close x1 x2 h1 h2 a 2 (by norm_num) hs) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (directEnvelope_le_rat 2) (transformEnvelope_le_rat 2 2)) (by norm_num)) (by norm_num)).trans_lt pert_large_cap6

-- General degree-D half-gap nonnegativity theorem!
lemma candHalfGap_nonneg {a : Bool} {m y v Y E R L : ℝ} {nu D : ℕ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hy : |y| ≤ Y) (hpow : (y * v) ^ nu = |y * v| ^ nu)
    (hj : ∀ k < nu, candJet x1 x2 a k m = 0)
    (hE : ∀ s ∈ Set.uIcc m (m + y * v), |candJet x1 x2 a nu s - approxHJet a nu s| ≤ E)
    (hR : ∀ s ∈ Set.uIcc m (m + y * v), |approxHJet a (nu + (D + 1)) s| ≤ R)
    (hB : ∀ k : Fin (D + 1), L ≤ powerToBernstein D (approxSourcePower a m y nu) k.val)
    (hc : E / (nu.factorial : ℝ) + R * Y ^ (D + 1) / (((nu + (D + 1)).factorial : ℕ) : ℝ) ≤ L) :
    0 ≤ (if a then 1 else -1) * candJet x1 x2 a 0 (m + y * v) := by
  have habs : |y * v| ≤ Y := by
    rw [abs_mul, abs_of_nonneg hv.1]
    nlinarith [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hv.2)]
  have herr := deletedPolynomial_error (candJet_deriv x1 x2 a) (approxHJet_deriv a)
    nu D m (y * v) E R hj hE hR
  have hr0 : 0 ≤ R := (abs_nonneg _).trans (hR m Set.left_mem_uIcc)
  have hn0 : 0 ≤ |y * v| ^ nu := pow_nonneg (abs_nonneg _) _
  have huD : |y * v| ^ (D + 1) ≤ Y ^ (D + 1) := pow_le_pow_left₀ (abs_nonneg _) habs _
  have hfac_pos : (0 : ℝ) ≤ (((nu + (D + 1)).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
  have her : E * |y * v| ^ nu / (nu.factorial : ℝ) + R * |y * v| ^ (nu + (D + 1)) / (((nu + (D + 1)).factorial : ℕ) : ℝ) ≤
      |y * v| ^ nu * (E / (nu.factorial : ℝ) + R * Y ^ (D + 1) / (((nu + (D + 1)).factorial : ℕ) : ℝ)) := by
    rw [pow_add]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huD (mul_nonneg hr0 hn0)) hfac_pos
    calc _ = E * |y * v| ^ nu / (nu.factorial : ℝ) + (R * |y * v| ^ nu * |y * v| ^ (D + 1)) / (((nu + (D + 1)).factorial : ℕ) : ℝ) := by ring
      _ ≤ E * |y * v| ^ nu / (nu.factorial : ℝ) + (R * |y * v| ^ nu * Y ^ (D + 1)) / (((nu + (D + 1)).factorial : ℕ) : ℝ) := by linarith
      _ = _ := by ring
  have hh : |candJet x1 x2 a 0 (m + y * v) - |y * v| ^ nu * deletedPolynomial (approxHJet a) nu D m (y * v)| ≤
      |y * v| ^ nu * (E / (nu.factorial : ℝ) + R * Y ^ (D + 1) / (((nu + (D + 1)).factorial : ℕ) : ℝ)) := by
    rw [hpow] at herr; exact herr.trans her
  have hpoly : L ≤ (if a then 1 else -1) * deletedPolynomial (approxHJet a) nu D m (y * v) := by
    have hsum : (∑ r ∈ Finset.range (D + 1), approxSourcePower a m y nu r * v ^ r) =
        (if a then 1 else -1) * deletedPolynomial (approxHJet a) nu D m (y * v) := by
      simp only [approxSourcePower, approxNormalizedH, deletedPolynomial, Finset.mul_sum, mul_pow]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [← hsum]
    exact bernstein_lower hv (fun k hk => hB ⟨k, Finset.mem_range.mp hk⟩)
  have hl := mul_le_mul_of_nonneg_left hpoly hn0
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  have hL : |y * v| ^ nu * (E / (nu.factorial : ℝ) + R * Y ^ (D + 1) / (((nu + (D + 1)).factorial : ℕ) : ℝ)) ≤ |y * v| ^ nu * L :=
    mul_le_mul_of_nonneg_left hc hn0
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl ⊢ <;> nlinarith

lemma halfGap_segment_lo {m y v N : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hm : N ≤ m) (hy : N ≤ m + y)
    {s : ℝ} (hs : s ∈ Set.uIcc m (m + y * v)) : N ≤ s := by
  have he : N ≤ m + y * v := by
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hy), mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hm)]
  exact (le_min hm he).trans hs.1

-- Helper: any s in [m + y, m] (for y < 0) or [m, m + y] (for y > 0) has s = m + y * v for v ∈ [0, 1]
lemma exists_param_right {m y s : ℝ} (hy : 0 < y) (hs1 : m ≤ s) (hs2 : s ≤ m + y) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, s = m + y * v := by
  refine ⟨(s - m) / y, ⟨div_nonneg (by linarith) hy.le, (div_le_one hy).mpr (by linarith)⟩, ?_⟩
  field_simp [hy.ne']; ring

lemma exists_param_left {m y s : ℝ} (hy : y < 0) (hs1 : m + y ≤ s) (hs2 : s ≤ m) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, s = m + y * v := by
  have hny : 0 < -y := by linarith
  refine ⟨(m - s) / (-y), ⟨div_nonneg (by linarith) hny.le, (div_le_one hny).mpr (by linarith)⟩, ?_⟩
  field_simp [hy.ne]; ring

-- Fast RBall enclosure of taylorEnvelope for instant (< 0.05s) decide+kernel verification of all remainder bounds
def rballPowNatAux (a : RBall) : ℕ → RBall → RBall
  | 0, acc => acc
  | n + 1, acc => forceRBall (acc.mul a) fun acc' => rballPowNatAux a n acc'

def rballPowNat (a : RBall) (n : ℕ) : RBall :=
  forceRBall a fun a' => rballPowNatAux a' n RBall.one

lemma rballPowNatAux_contains {a : RBall} {x : ℝ} (hx : a.Contains x) :
    ∀ (n : ℕ) (acc : RBall) (v : ℝ), acc.Contains v → (rballPowNatAux a n acc).Contains (v * x ^ n)
  | 0, acc, v, hv => by simpa [rballPowNatAux] using hv
  | n + 1, acc, v, hv => by
    simp only [rballPowNatAux, forceRBall_eq]
    have ih := rballPowNatAux_contains hx n (acc.mul a) (v * x) (RBall.contains_mul hv hx)
    convert ih using 1; rw [pow_succ']; ring

lemma rballPowNat_contains {a : RBall} {x : ℝ} (hx : a.Contains x) (n : ℕ) :
    (rballPowNat a n).Contains (x ^ n) := by
  unfold rballPowNat; rw [forceRBall_eq]
  simpa using rballPowNatAux_contains hx n RBall.one 1 RBall.contains_one

def densityCapB (j : Fin 6) : RBall :=
  match j.val with
  | 0 => RBall.rat 56 1 | 1 => RBall.rat 48 1 | 2 => RBall.rat 35 1
  | 3 => RBall.rat 25 1 | 4 => RBall.rat 19 1 | _ => RBall.rat 1571 250
def lambdaCapB (j : Fin 7) : RBall :=
  match j.val with
  | 0 => RBall.rat 2887 1000 | 1 => RBall.rat 2665 1000 | 2 => RBall.rat 2218 1000
  | 3 => RBall.rat 1804 1000 | 4 => RBall.rat 1486 1000 | 5 => RBall.rat 1250 1000 | _ => RBall.rat 1073 1000
def zCapB (j : Fin 7) : RBall :=
  match j.val with
  | 0 => RBall.rat 2934 1000 | 1 => RBall.rat 2713 1000 | 2 => RBall.rat 2269 1000
  | 3 => RBall.rat 1859 1000 | 4 => RBall.rat 1548 1000 | 5 => RBall.rat 1320 1000 | _ => RBall.rat 1151 1000
def slopeNumN (j : Fin 6) : ℕ :=
  match j.val with | 0 => 0 | 1 => 48 | 2 => 317 | 3 => 1946 | 4 => 1217 | _ => 792
def slopeDenN (j : Fin 6) : ℕ :=
  match j.val with | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000 | 4 => 1000 | _ => 1000
def pieceBaseB (j : Fin 6) : RBall :=
  match j.val with
  | 0 => RBall.rat 469 1000000 | 1 => RBall.rat 7279 1000000 | 2 => RBall.rat 59165 1000000
  | 3 => RBall.rat 219974 1000000 | 4 => RBall.rat 494744 1000000 | _ => RBall.rat 828986 1000000
def atomBaseB (j : Fin 7) : RBall :=
  match j.val with
  | 0 => RBall.rat 1 10000 | 1 => RBall.rat 469 1000000 | 2 => RBall.rat 7279 1000000
  | 3 => RBall.rat 59165 1000000 | 4 => RBall.rat 219974 1000000 | 5 => RBall.rat 494744 1000000 | _ => RBall.rat 828986 1000000
def atomMassB (j : Fin 7) : RBall :=
  match j.val with | 0 => RBall.rat 5 1 | 1 => RBall.rat 4 1 | 2 => RBall.rat 4 1 | 3 => RBall.rat 4 1 | 4 => RBall.rat 2 1 | 5 => RBall.rat 4 1 | _ => RBall.rat 2 1

def massRatB (j : Fin 6) (n : ℕ) : RBall :=
  let sn := slopeNumN j
  let sd := slopeDenN j
  if 314159 * sn * n ≤ 600000 * sd then RBall.rat 1 6
  else RBall.rat ((100000 * sd : ℕ) : ℤ) (314159 * sn * n)

def taylorEnvelopeB (ell n : ℕ) : RBall :=
  let piU := RBall.rat 31416 10000
  let p1 := (rballPowNat piU ell).scaleRat 80 1
  let tr := ((List.finRange 6).map fun j =>
    let pic := ((lambdaCapB ⟨j.val, by omega⟩).mul (rballPowNat (pieceBaseB j) n)).mul (massRatB j n)
    ((densityCapB j).mul pic).mul (rballPowNat (piU.mul (zCapB ⟨j.val, by omega⟩)) ell)).foldl RBall.add RBall.zero
  let at_ := ((List.finRange 7).map fun j =>
    let aic := ((atomMassB j).mul (lambdaCapB j)).mul (rballPowNat (atomBaseB j) n)
    aic.mul (rballPowNat (piU.mul (zCapB j)) ell)).foldl RBall.add RBall.zero
  (p1.add (tr.scaleRat 23 10)).add (at_.scaleRat 17 1000)

lemma rball_rat_eq {u : ℤ} {v : ℕ} {x : ℝ} (hv : 0 < v) (hx : (u : ℝ) / (v : ℝ) = x) :
    (RBall.rat u v).Contains x := hx ▸ RBall.contains_rat u hv

lemma densityCapB_contains (j : Fin 6) : (densityCapB j).Contains (densityCap j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [densityCap, densityNum, densityDen])

lemma lambdaCapB_contains (j : Fin 7) : (lambdaCapB j).Contains (lambdaCap j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [lambdaCap])

lemma zCapB_contains (j : Fin 7) : (zCapB j).Contains (zCap j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [zCap])

lemma pieceBaseB_contains (j : Fin 6) : (pieceBaseB j).Contains (pieceBase j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [pieceBase])

lemma atomBaseB_contains (j : Fin 7) : (atomBaseB j).Contains (atomBase j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [atomBase])

lemma atomMassB_contains (j : Fin 7) : (atomMassB j).Contains (atomMass j) := by
  fin_cases j <;> exact rball_rat_eq (by norm_num) (by norm_num [atomMass])

lemma slopeCap_eq_frac (j : Fin 6) : slopeCap j = (slopeNumN j : ℝ) / (slopeDenN j : ℝ) := by
  fin_cases j <;> norm_num [slopeCap, slopeNumN, slopeDenN]

lemma slopeDenN_pos (j : Fin 6) : 0 < slopeDenN j := by fin_cases j <;> norm_num [slopeDenN]

lemma massRatB_contains (j : Fin 6) (n : ℕ) : (massRatB j n).Contains (massRational j n) := by
  unfold massRatB massRational
  rw [slopeCap_eq_frac]
  have hsd : (0 : ℝ) < (slopeDenN j : ℝ) := by exact_mod_cast slopeDenN_pos j
  by_cases hle : 314159 * slopeNumN j * n ≤ 600000 * slopeDenN j
  · simp only [hle, ite_true]
    have hval : (if (slopeNumN j : ℝ) / (slopeDenN j : ℝ) * (n : ℝ) = 0 then (1 : ℝ) / 6
        else min (1 / 6) (1 / ((314159 / 100000 : ℝ) * ((slopeNumN j : ℝ) / (slopeDenN j : ℝ)) * (n : ℝ)))) = 1 / 6 := by
      split_ifs with hz
      · rfl
      · apply min_eq_left
        have hpos : 0 < (314159 / 100000 : ℝ) * ((slopeNumN j : ℝ) / (slopeDenN j : ℝ)) * (n : ℝ) := by
          have hne : (slopeNumN j : ℝ) / (slopeDenN j : ℝ) * (n : ℝ) ≠ 0 := hz
          have hnn : 0 ≤ (slopeNumN j : ℝ) / (slopeDenN j : ℝ) * (n : ℝ) := by positivity
          have hp : 0 < (slopeNumN j : ℝ) / (slopeDenN j : ℝ) * (n : ℝ) := lt_of_le_of_ne hnn (Ne.symm hne)
          nlinarith
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) hpos]
        have hleR : ((314159 * slopeNumN j * n : ℕ) : ℝ) ≤ ((600000 * slopeDenN j : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at hleR
        have : (314159 / 100000 : ℝ) * ((slopeNumN j : ℝ) / (slopeDenN j : ℝ)) * (n : ℝ) * (slopeDenN j : ℝ) =
            (314159 / 100000 : ℝ) * (slopeNumN j : ℝ) * (n : ℝ) := by field_simp [hsd.ne']
        nlinarith
    rw [hval]; simpa using RBall.contains_rat 1 (by norm_num : 0 < 6)
  · simp only [hle, ite_false]
    have hgt : 600000 * slopeDenN j < 314159 * slopeNumN j * n := by omega
    have hsn_pos : 0 < slopeNumN j := by
      by_contra h0; have : slopeNumN j = 0 := by omega
      rw [this] at hgt; simp at hgt
    have hn_pos : 0 < n := by
      by_contra h0; have : n = 0 := by omega
      rw [this] at hgt; simp at hgt
    have hden_pos : 0 < 314159 * slopeNumN j * n := Nat.mul_pos (Nat.mul_pos (by norm_num) hsn_pos) hn_pos
    have hnz : (slopeNumN j : ℝ) / (slopeDenN j : ℝ) * (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (slopeNumN j : ℝ) := by exact_mod_cast hsn_pos
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      positivity
    rw [if_neg hnz]
    have hmin : min ((1 : ℝ) / 6) (1 / ((314159 / 100000 : ℝ) * ((slopeNumN j : ℝ) / (slopeDenN j : ℝ)) * (n : ℝ))) =
        ((100000 * slopeDenN j : ℕ) : ℝ) / ((314159 * slopeNumN j * n : ℕ) : ℝ) := by
      have heq : 1 / ((314159 / 100000 : ℝ) * ((slopeNumN j : ℝ) / (slopeDenN j : ℝ)) * (n : ℝ)) =
          ((100000 * slopeDenN j : ℕ) : ℝ) / ((314159 * slopeNumN j * n : ℕ) : ℝ) := by
        have hs1 : (slopeNumN j : ℝ) ≠ 0 := by exact_mod_cast hsn_pos.ne'
        have hn1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        push_cast; field_simp [hsd.ne', hs1, hn1]
      rw [heq]; apply min_eq_right
      have hgtR : ((600000 * slopeDenN j : ℕ) : ℝ) < ((314159 * slopeNumN j * n : ℕ) : ℝ) := by exact_mod_cast hgt
      have hdpR : (0 : ℝ) < ((314159 * slopeNumN j * n : ℕ) : ℝ) := by exact_mod_cast hden_pos
      rw [div_le_div_iff₀ hdpR (by norm_num : (0 : ℝ) < 6)]
      push_cast at hgtR ⊢; linarith
    rw [hmin]
    convert RBall.contains_rat ((100000 * slopeDenN j : ℕ) : ℤ) hden_pos using 1; push_cast; rfl

lemma foldl_rball_add_fin {k : ℕ} {bs : Fin k → RBall} {xs : Fin k → ℝ}
    (hb : ∀ j : Fin k, (bs j).Contains (xs j)) :
    (((List.finRange k).map bs).foldl RBall.add RBall.zero).Contains (∑ j : Fin k, xs j) := by
  have hfl := foldl_add_contains ((List.finRange k).map bs) ((List.finRange k).map xs) RBall.zero 0
    (by simp) RBall.contains_zero (fun i hi => by
      have hik : i < k := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange]
      exact hb ⟨i, hik⟩)
  rw [zero_add, ← Fin.sum_univ_def] at hfl
  exact hfl

lemma taylorEnvelopeB_contains (ell n : ℕ) : (taylorEnvelopeB ell n).Contains (taylorEnvelope ell n) := by
  unfold taylorEnvelopeB taylorEnvelope transformRational atomicRational pieceIntCap atomIntCap
  have hpi : (RBall.rat 31416 10000).Contains piUpper := by
    simpa [piUpper] using RBall.contains_rat 31416 (by norm_num : 0 < 10000)
  have hp1 : ((rballPowNat (RBall.rat 31416 10000) ell).scaleRat 80 1).Contains (80 * piUpper ^ ell) := by
    convert RBall.contains_scaleRat (rballPowNat_contains hpi ell) 80 (by norm_num : 0 < 1) using 1; norm_num
  have htr := foldl_rball_add_fin (k := 6)
    (bs := fun j : Fin 6 =>
      let pic := ((lambdaCapB ⟨j.val, by omega⟩).mul (rballPowNat (pieceBaseB j) n)).mul (massRatB j n)
      ((densityCapB j).mul pic).mul (rballPowNat ((RBall.rat 31416 10000).mul (zCapB ⟨j.val, by omega⟩)) ell))
    (xs := fun j : Fin 6 => densityCap j * (lambdaCap ⟨j.val, by omega⟩ * pieceBase j ^ n * massRational j n) *
      (piUpper * zCap ⟨j.val, by omega⟩) ^ ell)
    (fun j => RBall.contains_mul (RBall.contains_mul (densityCapB_contains j)
      (RBall.contains_mul (RBall.contains_mul (lambdaCapB_contains _) (rballPowNat_contains (pieceBaseB_contains j) n))
        (massRatB_contains j n)))
      (rballPowNat_contains (RBall.contains_mul hpi (zCapB_contains _)) ell))
  have hat := foldl_rball_add_fin (k := 7)
    (bs := fun j : Fin 7 =>
      let aic := ((atomMassB j).mul (lambdaCapB j)).mul (rballPowNat (atomBaseB j) n)
      aic.mul (rballPowNat ((RBall.rat 31416 10000).mul (zCapB j)) ell))
    (xs := fun j : Fin 7 => (atomMass j * lambdaCap j * atomBase j ^ n) * (piUpper * zCap j) ^ ell)
    (fun j => RBall.contains_mul
      (RBall.contains_mul (RBall.contains_mul (atomMassB_contains j) (lambdaCapB_contains j))
        (rballPowNat_contains (atomBaseB_contains j) n))
      (rballPowNat_contains (RBall.contains_mul hpi (zCapB_contains j)) ell))
  have htr' := RBall.contains_scaleRat htr 23 (by norm_num : 0 < 10)
  have hat' := RBall.contains_scaleRat hat 17 (by norm_num : 0 < 1000)
  have htot := RBall.contains_add (RBall.contains_add hp1 htr') hat'
  convert htot using 1; norm_num

def taylorCapCheck (En : ℤ) (Ed : ℕ) (Yn : ℤ) (Yd : ℕ) (nu D n : ℕ) (Ln : ℤ) (Ld : ℕ) : Bool :=
  let eB := RBall.rat En Ed
  let yB := rballPowNat (RBall.rat (Yn.natAbs : ℤ) Yd) (D + 1)
  let rB := ((taylorEnvelopeB (nu + (D + 1)) n).mul yB).scaleRat 1 ((nu + (D + 1)).factorial)
  let tot := eB.add rB
  decide ((tot.mid + (tot.rad : ℤ)) * (Ld : ℤ) < Ln * scaleInt)

lemma taylorCap_of_B {En Yn Ln : ℤ} {Ed Yd Ld nu D n : ℕ}
    (hEd : 0 < Ed) (hYd : 0 < Yd) (hLd : 0 < Ld)
    (hchk : taylorCapCheck En Ed Yn Yd nu D n Ln Ld = true) :
    (En : ℝ) / (Ed : ℝ) + taylorEnvelope (nu + (D + 1)) n * ((Yn.natAbs : ℝ) / (Yd : ℝ)) ^ (D + 1) /
      (((nu + (D + 1)).factorial : ℕ) : ℝ) ≤ (Ln : ℝ) / (Ld : ℝ) := by
  unfold taylorCapCheck at hchk
  have hlt := of_decide_eq_true hchk
  have heB := RBall.contains_rat En hEd
  have hyB := rballPowNat_contains (RBall.contains_rat (Yn.natAbs : ℤ) hYd) (D + 1)
  have hrB := RBall.contains_scaleRat (RBall.contains_mul (taylorEnvelopeB_contains (nu + (D + 1)) n) hyB)
    1 (Nat.factorial_pos (nu + (D + 1)))
  have htot := RBall.contains_add heB hrB
  have hres := RBall.lt_rat htot hLd hlt
  have hcast : ((1 : ℤ) : ℝ) / (((nu + (D + 1)).factorial : ℕ) : ℝ) *
      (taylorEnvelope (nu + (D + 1)) n * (((Yn.natAbs : ℤ) : ℝ) / (Yd : ℝ)) ^ (D + 1)) =
      taylorEnvelope (nu + (D + 1)) n * ((Yn.natAbs : ℝ) / (Yd : ℝ)) ^ (D + 1) /
      (((nu + (D + 1)).factorial : ℕ) : ℝ) := by rw [Int.cast_one, Int.cast_natCast]; ring
  rw [hcast] at hres
  exact hres.le

end CandSign

end OAI.SharpPlanar.HalfGapFast


namespace OAI.SharpPlanar.HalfGapFast

lemma candHalfGap_large {x1 x2 : X}
    (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5)
    (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    {a : Bool} {m : ℕ} {yNum : ℤ} {yDen : ℕ} {D nlo : ℕ} {LNum : ℤ} {LDen : ℕ}
    (hyNum : yNum ≠ 0) (hyDen : 0 < yDen) (hLDen : 0 < LDen)
    (hm : (2 : ℝ) ≤ (m : ℝ)) (hmy : (2 : ℝ) ≤ (m : ℝ) + (yNum : ℝ) / (yDen : ℝ))
    (hlo1 : (nlo : ℝ) ≤ (m : ℝ)) (hlo2 : (nlo : ℝ) ≤ (m : ℝ) + (yNum : ℝ) / (yDen : ℝ))
    (hj0 : candJet x1 x2 a 0 m = 0) (hj1 : candJet x1 x2 a 1 m = 0)
    (hB : ∀ k : Fin (D + 1), (LNum : ℝ) / (LDen : ℝ) ≤
      powerToBernstein D (approxSourcePower a m ((yNum : ℝ) / (yDen : ℝ)) 2) k.val)
    (hrem : taylorCapCheck 1 250 yNum yDen 2 D nlo LNum LDen = true) :
    ∀ s ∈ Set.uIcc (m : ℝ) ((m : ℝ) + (yNum : ℝ) / (yDen : ℝ)),
      0 ≤ (if a then 1 else -1) * candJet x1 x2 a 0 s := by
  set y : ℝ := (yNum : ℝ) / (yDen : ℝ)
  have hyDenR : (0 : ℝ) < (yDen : ℝ) := by exact_mod_cast hyDen
  have hy_abs : |y| = (yNum.natAbs : ℝ) / (yDen : ℝ) := by
    dsimp only [y]
    rw [abs_div, abs_of_pos hyDenR, FastBall.abs_int_cast_natAbs]
  intro s hs
  have hv_ex : ∃ v ∈ Set.Icc (0 : ℝ) 1, s = (m : ℝ) + y * v := by
    by_cases hypos : (0 : ℤ) < yNum
    · have hyR : 0 < y := div_pos (by exact_mod_cast hypos) hyDenR
      have hs' : (m : ℝ) ≤ s ∧ s ≤ (m : ℝ) + y := by
        rwa [Set.uIcc_of_le (by linarith)] at hs
      exact exists_param_right hyR hs'.1 hs'.2
    · have hyneg : yNum < 0 := lt_of_le_of_ne (not_lt.mp hypos) hyNum
      have hyR : y < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hyneg) hyDenR
      have hs' : (m : ℝ) + y ≤ s ∧ s ≤ (m : ℝ) := by
        rwa [Set.uIcc_of_ge (by linarith)] at hs
      exact exists_param_left hyR hs'.1 hs'.2
  obtain ⟨v, hv, rfl⟩ := hv_ex
  apply candHalfGap_nonneg x1 x2 (a := a) (m := (m : ℝ)) (y := y) (v := v)
    (Y := (yNum.natAbs : ℝ) / (yDen : ℝ)) (E := 8 / 1000)
    (R := taylorEnvelope (2 + (D + 1)) nlo) (L := (LNum : ℝ) / (LDen : ℝ))
    (nu := 2) (D := D) hv hy_abs.le (by rw [sq_abs])
  · intro k hk; interval_cases k <;> assumption
  · intro t ht
    have ht2 : (2 : ℝ) ≤ t := halfGap_segment_lo hv hm hmy ht
    have he := candJet_err_large x1 x2 h1 h2 a ht2
    linarith
  · intro t ht
    have htn : (nlo : ℝ) ≤ t := halfGap_segment_lo hv hlo1 hlo2 ht
    exact approx_jet_rat a (2 + (D + 1)) nlo htn
  · exact hB
  · have hq := taylorCap_of_B (by norm_num : 0 < 250) hyDen hLDen hrem
    convert hq using 1 <;> norm_num

lemma memℓp_of_summable_pair (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) :
    Memℓp (fun ni : Node × Bool => if ni.2 then (x ni.1.val).2 else (x ni.1.val).1) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hnode : Summable (fun n : Node => |(x n.val).1| + |(x n.val).2|) :=
    hx.comp_injective Subtype.val_injective
  have h1 : Summable (fun n : Node => |(x n.val).1|) :=
    hnode.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  have h2 : Summable (fun n : Node => |(x n.val).2|) :=
    hnode.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
  refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_bool, Bool.false_eq_true, ite_false, ite_true]
  exact h1.add h2

noncomputable def mkX (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) : X :=
  ⟨fun ni => if ni.2 then (x ni.1.val).2 else (x ni.1.val).1, memℓp_of_summable_pair x hx⟩

lemma mkX_false (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|))
    (n : Node) : (mkX x hx) (n, false) = (x n.1).1 := rfl
lemma mkX_true (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|))
    (n : Node) : (mkX x hx) (n, true) = (x n.1).2 := rfl

lemma Pcoeff_eq_Pc :
    Pcoeff = (fun | 0 => (5 : ℂ) | 1 => -1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 2 => 1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 3 => -2 | 4 => -1 / 2 + Complex.I * ↑(Real.sqrt 3 / 2) | 5 => -1 - 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 6 => 1 | _ => 0) := by
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> (simp [Pcoeff, b]; try ring)

lemma cardinalSeries0_eq_F (C c₀ d₀ : ℝ) (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (s : ℝ) :
    cardinalSeries ⟨C, c₀, d₀, mkX x hx⟩ 0 s =
      ((C : ℂ) * (Pcoeff 0 * Complex.exp (Complex.I * Real.pi * ((0 : ℝ) : ℂ) * s) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * Complex.exp (Complex.I * Real.pi * (((j : ℝ) / 6 : ℝ) : ℂ) * s)) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, mkX x hx⟩ j t * Complex.exp (Complex.I * Real.pi * t * s)).re := by
  have hds := directDensity_series ⟨C, c₀, d₀, mkX x hx⟩ 0 s
  have hcs : cardinalSeries ⟨C, c₀, d₀, mkX x hx⟩ 0 s =
      C * Pmoment 0 s + (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
        density ⟨C, c₀, d₀, mkX x hx⟩ j t * directKernel 0 s t).re := by
    rw [hds]; unfold cardinalSeries; ring
  rw [hcs]
  rw [Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pmoment, pow_zero, mul_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl; intro j _
  apply intervalIntegral.integral_congr; intro t _
  dsimp only [directKernel]; simp only [pow_zero, one_mul]

lemma K_zero_eq_F (C c₀ d₀ : ℝ) (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (s : ℝ) :
    K ⟨C, c₀, d₀, mkX x hx⟩ 0 s =
      ((C : ℂ) * (Pcoeff 0 * (lambda 0 * Complex.exp (Complex.I * Real.pi * z 0 * s)) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * (lambda ((j : ℝ) / 6) * Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * s))) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, mkX x hx⟩ j t * (lambda t * Complex.exp (Complex.I * Real.pi * z t * s))).re := by
  unfold K kernelMoment; simp only [pow_zero, mul_one]

def checkRemList (L : List (ℕ × ℤ × ℕ × Bool × ℕ × ℕ × ℕ × ℤ × ℕ × ℤ × ℕ)) : Bool :=
  L.all fun (_, yn, yd, _, nu, D, nlo, Ln, Ld, En, Ed) =>
    taylorCapCheck En Ed yn yd nu D nlo Ln Ld

end OAI.SharpPlanar.HalfGapFast



namespace OAI.SharpPlanar.HalfGapFast

def segBatches_0 : CenterBatch := ⟨28, 2, 16, true, true, [
    ⟨false, -1, 2, 2, 8, 6, 1000⟩,
    ⟨true, -1, 2, 2, 8, 6, 1000⟩,
    ⟨false, 3, 2, 2, 14, 33, 1000⟩,
    ⟨true, 3, 2, 2, 14, 33, 1000⟩
  ]⟩
def segBatches_1 : CenterBatch := ⟨31, 2, 15, true, true, [
    ⟨false, -3, 2, 2, 13, 106, 1000⟩,
    ⟨true, -3, 2, 2, 13, 106, 1000⟩,
    ⟨false, 1, 1, 2, 10, 42, 1000⟩,
    ⟨true, 1, 1, 2, 10, 42, 1000⟩
  ]⟩
def segBatches_2 : CenterBatch := ⟨33, 2, 15, true, true, [
    ⟨false, -1, 1, 2, 10, 42, 1000⟩,
    ⟨true, -1, 1, 2, 10, 42, 1000⟩,
    ⟨false, 3, 2, 2, 13, 106, 1000⟩,
    ⟨true, 3, 2, 2, 13, 106, 1000⟩
  ]⟩
def segBatches_3 : CenterBatch := ⟨36, 2, 16, true, true, [
    ⟨false, -3, 2, 2, 14, 33, 1000⟩,
    ⟨true, -3, 2, 2, 14, 33, 1000⟩,
    ⟨false, 1, 2, 2, 8, 6, 1000⟩,
    ⟨true, 1, 2, 2, 8, 6, 1000⟩
  ]⟩
def segBatches_4 : CenterBatch := ⟨37, 2, 13, true, true, [
    ⟨false, -1, 2, 2, 8, 6, 1000⟩,
    ⟨true, -1, 2, 2, 8, 6, 1000⟩,
    ⟨false, 1, 1, 2, 11, 13, 1000⟩,
    ⟨true, 1, 1, 2, 11, 13, 1000⟩
  ]⟩
def segBatches_5 : CenterBatch := ⟨39, 2, 13, true, true, [
    ⟨false, -1, 1, 2, 11, 13, 1000⟩,
    ⟨true, -1, 1, 2, 11, 13, 1000⟩,
    ⟨false, 1, 2, 2, 8, 6, 1000⟩,
    ⟨true, 1, 2, 2, 8, 6, 1000⟩
  ]⟩
def segBatches_6 : CenterBatch := ⟨40, 2, 16, true, true, [
    ⟨false, -1, 2, 2, 8, 6, 1000⟩,
    ⟨true, -1, 2, 2, 8, 6, 1000⟩,
    ⟨false, 3, 2, 2, 14, 33, 1000⟩,
    ⟨true, 3, 2, 2, 14, 33, 1000⟩
  ]⟩
def segBatches : List CenterBatch := [segBatches_0, segBatches_1, segBatches_2, segBatches_3, segBatches_4, segBatches_5, segBatches_6]

def segRemJobs : List (ℕ × ℤ × ℕ × Bool × ℕ × ℕ × ℕ × ℤ × ℕ × ℤ × ℕ) := [
  (28, -1, 2, false, 2, 8, 27, 6, 1000, 1, 250),
  (28, -1, 2, true, 2, 8, 27, 6, 1000, 1, 250),
  (28, 3, 2, false, 2, 14, 28, 33, 1000, 1, 250),
  (28, 3, 2, true, 2, 14, 28, 33, 1000, 1, 250),
  (31, -3, 2, false, 2, 13, 29, 106, 1000, 1, 250),
  (31, -3, 2, true, 2, 13, 29, 106, 1000, 1, 250),
  (31, 1, 1, false, 2, 10, 31, 42, 1000, 1, 250),
  (31, 1, 1, true, 2, 10, 31, 42, 1000, 1, 250),
  (33, -1, 1, false, 2, 10, 32, 42, 1000, 1, 250),
  (33, -1, 1, true, 2, 10, 32, 42, 1000, 1, 250),
  (33, 3, 2, false, 2, 13, 33, 106, 1000, 1, 250),
  (33, 3, 2, true, 2, 13, 33, 106, 1000, 1, 250),
  (36, -3, 2, false, 2, 14, 34, 33, 1000, 1, 250),
  (36, -3, 2, true, 2, 14, 34, 33, 1000, 1, 250),
  (36, 1, 2, false, 2, 8, 36, 6, 1000, 1, 250),
  (36, 1, 2, true, 2, 8, 36, 6, 1000, 1, 250),
  (37, -1, 2, false, 2, 8, 36, 6, 1000, 1, 250),
  (37, -1, 2, true, 2, 8, 36, 6, 1000, 1, 250),
  (37, 1, 1, false, 2, 11, 37, 13, 1000, 1, 250),
  (37, 1, 1, true, 2, 11, 37, 13, 1000, 1, 250),
  (39, -1, 1, false, 2, 11, 38, 13, 1000, 1, 250),
  (39, -1, 1, true, 2, 11, 38, 13, 1000, 1, 250),
  (39, 1, 2, false, 2, 8, 39, 6, 1000, 1, 250),
  (39, 1, 2, true, 2, 8, 39, 6, 1000, 1, 250),
  (40, -1, 2, false, 2, 8, 39, 6, 1000, 1, 250),
  (40, -1, 2, true, 2, 8, 39, 6, 1000, 1, 250),
  (40, 3, 2, false, 2, 14, 40, 33, 1000, 1, 250),
  (40, 3, 2, true, 2, 14, 40, 33, 1000, 1, 250)
]

lemma segFast_ok : checkBatchesFast 16 segBatches = true := by decide +kernel
lemma segRem_ok : checkRemList segRemJobs = true := by decide +kernel

lemma seg_sign_false {x1 x2 : X}
    (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5)
    (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (hjet0 : ∀ n : ℕ, 0 < n → n % 12 ∈ residues → ∀ a : Bool, candJet x1 x2 a 0 n = 0)
    (hjet1 : ∀ n : ℕ, 0 < n → n % 12 ∈ residues → n ≠ 1 → ∀ a : Bool, candJet x1 x2 a 1 n = 0)
    {s : ℝ} (hs1 : 55 / 2 ≤ s) (hs2 : s ≤ 83 / 2) : candJet x1 x2 false 0 s ≤ 0 := by
  suffices h : 0 ≤ -candJet x1 x2 false 0 s by linarith
  by_cases h_0 : s ≤ 28
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_0 (by simp [segBatches]) (by decide) (by decide) ⟨false, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (28, -1, 2, false, 2, 8, 27, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 28) (yNum := -1) (yDen := 2) (D := 8) (nlo := 27) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 28 (by decide) (by decide) false) (hjet1 28 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_1 : s ≤ 59/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_0 (by simp [segBatches]) (by decide) (by decide) ⟨false, 3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (28, 3, 2, false, 2, 14, 28, 33, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 28) (yNum := 3) (yDen := 2) (D := 14) (nlo := 28) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 28 (by decide) (by decide) false) (hjet1 28 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_2 : s ≤ 31
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_1 (by simp [segBatches]) (by decide) (by decide) ⟨false, -3, 2, 2, 13, 106, 1000⟩ (by simp [segBatches_1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (31, -3, 2, false, 2, 13, 29, 106, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 31) (yNum := -3) (yDen := 2) (D := 13) (nlo := 29) (LNum := 106) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 31 (by decide) (by decide) false) (hjet1 31 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_3 : s ≤ 32
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_1 (by simp [segBatches]) (by decide) (by decide) ⟨false, 1, 1, 2, 10, 42, 1000⟩ (by simp [segBatches_1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (31, 1, 1, false, 2, 10, 31, 42, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 31) (yNum := 1) (yDen := 1) (D := 10) (nlo := 31) (LNum := 42) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 31 (by decide) (by decide) false) (hjet1 31 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_4 : s ≤ 33
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_2 (by simp [segBatches]) (by decide) (by decide) ⟨false, -1, 1, 2, 10, 42, 1000⟩ (by simp [segBatches_2]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (33, -1, 1, false, 2, 10, 32, 42, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 33) (yNum := -1) (yDen := 1) (D := 10) (nlo := 32) (LNum := 42) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 33 (by decide) (by decide) false) (hjet1 33 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_5 : s ≤ 69/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_2 (by simp [segBatches]) (by decide) (by decide) ⟨false, 3, 2, 2, 13, 106, 1000⟩ (by simp [segBatches_2]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (33, 3, 2, false, 2, 13, 33, 106, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 33) (yNum := 3) (yDen := 2) (D := 13) (nlo := 33) (LNum := 106) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 33 (by decide) (by decide) false) (hjet1 33 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_6 : s ≤ 36
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_3 (by simp [segBatches]) (by decide) (by decide) ⟨false, -3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_3]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (36, -3, 2, false, 2, 14, 34, 33, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 36) (yNum := -3) (yDen := 2) (D := 14) (nlo := 34) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 36 (by decide) (by decide) false) (hjet1 36 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_7 : s ≤ 73/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_3 (by simp [segBatches]) (by decide) (by decide) ⟨false, 1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_3]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (36, 1, 2, false, 2, 8, 36, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 36) (yNum := 1) (yDen := 2) (D := 8) (nlo := 36) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 36 (by decide) (by decide) false) (hjet1 36 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_8 : s ≤ 37
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_4 (by simp [segBatches]) (by decide) (by decide) ⟨false, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (37, -1, 2, false, 2, 8, 36, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 37) (yNum := -1) (yDen := 2) (D := 8) (nlo := 36) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 37 (by decide) (by decide) false) (hjet1 37 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_9 : s ≤ 38
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_4 (by simp [segBatches]) (by decide) (by decide) ⟨false, 1, 1, 2, 11, 13, 1000⟩ (by simp [segBatches_4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (37, 1, 1, false, 2, 11, 37, 13, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 37) (yNum := 1) (yDen := 1) (D := 11) (nlo := 37) (LNum := 13) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 37 (by decide) (by decide) false) (hjet1 37 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_10 : s ≤ 39
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_5 (by simp [segBatches]) (by decide) (by decide) ⟨false, -1, 1, 2, 11, 13, 1000⟩ (by simp [segBatches_5]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (39, -1, 1, false, 2, 11, 38, 13, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 39) (yNum := -1) (yDen := 1) (D := 11) (nlo := 38) (LNum := 13) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 39 (by decide) (by decide) false) (hjet1 39 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_11 : s ≤ 79/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_5 (by simp [segBatches]) (by decide) (by decide) ⟨false, 1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_5]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (39, 1, 2, false, 2, 8, 39, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 39) (yNum := 1) (yDen := 2) (D := 8) (nlo := 39) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 39 (by decide) (by decide) false) (hjet1 39 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_12 : s ≤ 40
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_6 (by simp [segBatches]) (by decide) (by decide) ⟨false, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_6]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (40, -1, 2, false, 2, 8, 39, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := false) (m := 40) (yNum := -1) (yDen := 2) (D := 8) (nlo := 39) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 40 (by decide) (by decide) false) (hjet1 40 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_6 (by simp [segBatches]) (by decide) (by decide) ⟨false, 3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_6]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrem := List.all_eq_true.mp segRem_ok (40, 3, 2, false, 2, 14, 40, 33, 1000, 1, 250) (by simp [segRemJobs])
  have hsign := candHalfGap_large h1 h2 (a := false) (m := 40) (yNum := 3) (yDen := 2) (D := 14) (nlo := 40) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 40 (by decide) (by decide) false) (hjet1 40 (by decide) (by decide) (by decide) false) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
  simpa using hsign

lemma seg_sign_true {x1 x2 : X}
    (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5)
    (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (hjet0 : ∀ n : ℕ, 0 < n → n % 12 ∈ residues → ∀ a : Bool, candJet x1 x2 a 0 n = 0)
    (hjet1 : ∀ n : ℕ, 0 < n → n % 12 ∈ residues → n ≠ 1 → ∀ a : Bool, candJet x1 x2 a 1 n = 0)
    {s : ℝ} (hs1 : 55 / 2 ≤ s) (hs2 : s ≤ 83 / 2) : 0 ≤ candJet x1 x2 true 0 s := by
  by_cases h_0 : s ≤ 28
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_0 (by simp [segBatches]) (by decide) (by decide) ⟨true, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (28, -1, 2, true, 2, 8, 27, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 28) (yNum := -1) (yDen := 2) (D := 8) (nlo := 27) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 28 (by decide) (by decide) true) (hjet1 28 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_1 : s ≤ 59/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_0 (by simp [segBatches]) (by decide) (by decide) ⟨true, 3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (28, 3, 2, true, 2, 14, 28, 33, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 28) (yNum := 3) (yDen := 2) (D := 14) (nlo := 28) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 28 (by decide) (by decide) true) (hjet1 28 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_2 : s ≤ 31
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_1 (by simp [segBatches]) (by decide) (by decide) ⟨true, -3, 2, 2, 13, 106, 1000⟩ (by simp [segBatches_1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (31, -3, 2, true, 2, 13, 29, 106, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 31) (yNum := -3) (yDen := 2) (D := 13) (nlo := 29) (LNum := 106) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 31 (by decide) (by decide) true) (hjet1 31 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_3 : s ≤ 32
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_1 (by simp [segBatches]) (by decide) (by decide) ⟨true, 1, 1, 2, 10, 42, 1000⟩ (by simp [segBatches_1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (31, 1, 1, true, 2, 10, 31, 42, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 31) (yNum := 1) (yDen := 1) (D := 10) (nlo := 31) (LNum := 42) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 31 (by decide) (by decide) true) (hjet1 31 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_4 : s ≤ 33
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_2 (by simp [segBatches]) (by decide) (by decide) ⟨true, -1, 1, 2, 10, 42, 1000⟩ (by simp [segBatches_2]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (33, -1, 1, true, 2, 10, 32, 42, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 33) (yNum := -1) (yDen := 1) (D := 10) (nlo := 32) (LNum := 42) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 33 (by decide) (by decide) true) (hjet1 33 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_5 : s ≤ 69/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_2 (by simp [segBatches]) (by decide) (by decide) ⟨true, 3, 2, 2, 13, 106, 1000⟩ (by simp [segBatches_2]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (33, 3, 2, true, 2, 13, 33, 106, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 33) (yNum := 3) (yDen := 2) (D := 13) (nlo := 33) (LNum := 106) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 33 (by decide) (by decide) true) (hjet1 33 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_6 : s ≤ 36
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_3 (by simp [segBatches]) (by decide) (by decide) ⟨true, -3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_3]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (36, -3, 2, true, 2, 14, 34, 33, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 36) (yNum := -3) (yDen := 2) (D := 14) (nlo := 34) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 36 (by decide) (by decide) true) (hjet1 36 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_7 : s ≤ 73/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_3 (by simp [segBatches]) (by decide) (by decide) ⟨true, 1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_3]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (36, 1, 2, true, 2, 8, 36, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 36) (yNum := 1) (yDen := 2) (D := 8) (nlo := 36) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 36 (by decide) (by decide) true) (hjet1 36 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_8 : s ≤ 37
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_4 (by simp [segBatches]) (by decide) (by decide) ⟨true, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (37, -1, 2, true, 2, 8, 36, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 37) (yNum := -1) (yDen := 2) (D := 8) (nlo := 36) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 37 (by decide) (by decide) true) (hjet1 37 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_9 : s ≤ 38
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_4 (by simp [segBatches]) (by decide) (by decide) ⟨true, 1, 1, 2, 11, 13, 1000⟩ (by simp [segBatches_4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (37, 1, 1, true, 2, 11, 37, 13, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 37) (yNum := 1) (yDen := 1) (D := 11) (nlo := 37) (LNum := 13) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 37 (by decide) (by decide) true) (hjet1 37 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_10 : s ≤ 39
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_5 (by simp [segBatches]) (by decide) (by decide) ⟨true, -1, 1, 2, 11, 13, 1000⟩ (by simp [segBatches_5]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (39, -1, 1, true, 2, 11, 38, 13, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 39) (yNum := -1) (yDen := 1) (D := 11) (nlo := 38) (LNum := 13) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 39 (by decide) (by decide) true) (hjet1 39 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_11 : s ≤ 79/2
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_5 (by simp [segBatches]) (by decide) (by decide) ⟨true, 1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_5]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (39, 1, 2, true, 2, 8, 39, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 39) (yNum := 1) (yDen := 2) (D := 8) (nlo := 39) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 39 (by decide) (by decide) true) (hjet1 39 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  by_cases h_12 : s ≤ 40
  · have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_6 (by simp [segBatches]) (by decide) (by decide) ⟨true, -1, 2, 2, 8, 6, 1000⟩ (by simp [segBatches_6]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hrem := List.all_eq_true.mp segRem_ok (40, -1, 2, true, 2, 8, 39, 6, 1000, 1, 250) (by simp [segRemJobs])
    have hsign := candHalfGap_large h1 h2 (a := true) (m := 40) (yNum := -1) (yDen := 2) (D := 8) (nlo := 39) (LNum := 6) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 40 (by decide) (by decide) true) (hjet1 40 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_ge (by norm_num)]; norm_num; constructor <;> linarith)
    simpa using hsign
  have hB := checkBatchesFast_sound 16 segBatches segFast_ok segBatches_6 (by simp [segBatches]) (by decide) (by decide) ⟨true, 3, 2, 2, 14, 33, 1000⟩ (by simp [segBatches_6]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrem := List.all_eq_true.mp segRem_ok (40, 3, 2, true, 2, 14, 40, 33, 1000, 1, 250) (by simp [segRemJobs])
  have hsign := candHalfGap_large h1 h2 (a := true) (m := 40) (yNum := 3) (yDen := 2) (D := 14) (nlo := 40) (LNum := 33) (LDen := 1000) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hjet0 40 (by decide) (by decide) true) (hjet1 40 (by decide) (by decide) (by decide) true) hB hrem s (by rw [Set.uIcc_of_le (by norm_num)]; norm_num; constructor <;> linarith)
  simpa using hsign

end OAI.SharpPlanar.HalfGapFast

theorem OMA.solution : OMA.R_mo_454107_R2_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_mo_454107_R2_H2_R1_H3_R1.H2]
  intro x y hx hy hax hay hjets
  let x1 : OAI.SharpPlanar.X := OAI.SharpPlanar.HalfGapFast.mkX x hx
  let x2 : OAI.SharpPlanar.X := OAI.SharpPlanar.HalfGapFast.mkX y hy
  have h1 : ‖x1 - OAI.SharpPlanar.HalfGapFast.approxList false‖ < 6 / 10 ^ 5 := by
    rw [OAI.SharpPlanar.X_norm]
    convert hax using 1
    apply tsum_congr; intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, x1, OAI.SharpPlanar.HalfGapFast.mkX_false,
      OAI.SharpPlanar.HalfGapFast.mkX_true, OAI.SharpPlanar.HalfGapFast.approxList_false,
      OAI.SharpPlanar.HalfGapFast.approxList_true, OAI.SharpPlanar.HalfGapFast.approxCInt,
      OAI.SharpPlanar.HalfGapFast.approxDInt, Bool.false_eq_true, ite_false]
    rfl
  have h2 : ‖x2 - OAI.SharpPlanar.HalfGapFast.approxList true‖ < 6 / 10 ^ 5 := by
    rw [OAI.SharpPlanar.X_norm]
    convert hay using 1
    apply tsum_congr; intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, x2, OAI.SharpPlanar.HalfGapFast.mkX_false,
      OAI.SharpPlanar.HalfGapFast.mkX_true, OAI.SharpPlanar.HalfGapFast.approxList_false,
      OAI.SharpPlanar.HalfGapFast.approxList_true, OAI.SharpPlanar.HalfGapFast.approxCInt,
      OAI.SharpPlanar.HalfGapFast.approxDInt, ite_true]
    rfl
  have hkm : ∀ s t : ℝ,
      (Complex.I / ((↑(Real.sqrt 3 / 2) : ℂ) * ((t : ℂ) + Complex.I * (2 / 5 : ℂ)))) *
        Complex.exp (Complex.I * ↑Real.pi * (-(4 / 3 : ℂ) / ((t : ℂ) + Complex.I * (2 / 5 : ℂ)) - Complex.I * (2 / 5 : ℂ)) * ↑s) =
      OAI.SharpPlanar.lambda t * Complex.exp (Complex.I * ↑Real.pi * OAI.SharpPlanar.z t * ↑s) := by
    intro s t
    simp only [OAI.SharpPlanar.lambda, OAI.SharpPlanar.z, OAI.SharpPlanar.b, OAI.SharpPlanar.h, OAI.SharpPlanar.B]
    push_cast; rfl
  have hG1 : ∀ s : ℝ, OAI.SharpPlanar.HalfGapFast.candJet x1 x2 false 0 s =
      (let b:ℝ:=√3/2
       let R:Finset ℕ:={0,1,3,4,7,9}
       let N:={n:ℕ//0<n∧n%12∈R}
       let E:=Complex.exp
       let P:ℕ→ℂ:=fun | 0=>5 | 1=>-1+2*Complex.I*b | 2=>1+2*Complex.I*b | 3=>-2 | 4=>-1/2+Complex.I*b | 5=>-1-2*Complex.I*b | 6=>1 | _=>0
       let u (n j:ℕ) (t:ℝ):ℂ:=-2*(Real.pi:ℂ)^2*E (-Complex.I*Real.pi*t*n)*∑ l∈Finset.Icc (j+1) 6,((l:ℂ)/6-t)*P l*E (Complex.I*Real.pi*(l:ℂ)/6*n)
       let v (n j:ℕ) (t:ℝ):ℂ:=2*Complex.I*Real.pi*E (-Complex.I*Real.pi*t*n)*∑ l∈Finset.Icc (j+1) 6,P l*E (Complex.I*Real.pi*(l:ℂ)/6*n)
       let D (c d:ℝ) (x:ℕ→ℝ×ℝ) j t:ℂ:=(c:ℂ)*u 0 j t+(d:ℂ)*v 0 j t+∑' n:N,(((x n.1).1:ℂ)*u n.1 j t+((x n.1).2:ℂ)*v n.1 j t)
       let F (C c d:ℝ) (g:ℝ→ℂ) (x:ℕ→ℝ×ℝ):ℝ:=((C:ℂ)*(P 0*g 0+∑ j∈Finset.Icc 1 6,2*P j*g ((j:ℝ)/6))+∑ j∈Finset.range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,D c d x j t*g t).re
       let km (s t:ℝ):ℂ:=(Complex.I/((b:ℂ)*((t:ℂ)+Complex.I*(2/5:ℂ))))*E (Complex.I*Real.pi*(-(4/3:ℂ)/((t:ℂ)+Complex.I*(2/5:ℂ))-Complex.I*(2/5:ℂ))*s)
       F (-13/1000) 1 (11/25) (fun t=>E (Complex.I*Real.pi*t*s)) x+F (17/1000) 0 (-46/125) (km s) y) := by
    intro s
    unfold OAI.SharpPlanar.HalfGapFast.candJet OAI.SharpPlanar.HalfGapFast.candData
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, OAI.SharpPlanar.fixed₁, OAI.SharpPlanar.fixed₂, x1, x2]
    rw [OAI.SharpPlanar.HalfGapFast.cardinalSeries0_eq_F, OAI.SharpPlanar.HalfGapFast.K_zero_eq_F]
    dsimp only [OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.HalfGapFast.mkX_false, OAI.SharpPlanar.HalfGapFast.mkX_true,
      OAI.SharpPlanar.HalfGapFast.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  have hG2 : ∀ s : ℝ, OAI.SharpPlanar.HalfGapFast.candJet x1 x2 true 0 s =
      (let b:ℝ:=√3/2
       let R:Finset ℕ:={0,1,3,4,7,9}
       let N:={n:ℕ//0<n∧n%12∈R}
       let E:=Complex.exp
       let P:ℕ→ℂ:=fun | 0=>5 | 1=>-1+2*Complex.I*b | 2=>1+2*Complex.I*b | 3=>-2 | 4=>-1/2+Complex.I*b | 5=>-1-2*Complex.I*b | 6=>1 | _=>0
       let u (n j:ℕ) (t:ℝ):ℂ:=-2*(Real.pi:ℂ)^2*E (-Complex.I*Real.pi*t*n)*∑ l∈Finset.Icc (j+1) 6,((l:ℂ)/6-t)*P l*E (Complex.I*Real.pi*(l:ℂ)/6*n)
       let v (n j:ℕ) (t:ℝ):ℂ:=2*Complex.I*Real.pi*E (-Complex.I*Real.pi*t*n)*∑ l∈Finset.Icc (j+1) 6,P l*E (Complex.I*Real.pi*(l:ℂ)/6*n)
       let D (c d:ℝ) (x:ℕ→ℝ×ℝ) j t:ℂ:=(c:ℂ)*u 0 j t+(d:ℂ)*v 0 j t+∑' n:N,(((x n.1).1:ℂ)*u n.1 j t+((x n.1).2:ℂ)*v n.1 j t)
       let F (C c d:ℝ) (g:ℝ→ℂ) (x:ℕ→ℝ×ℝ):ℝ:=((C:ℂ)*(P 0*g 0+∑ j∈Finset.Icc 1 6,2*P j*g ((j:ℝ)/6))+∑ j∈Finset.range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,D c d x j t*g t).re
       let km (s t:ℝ):ℂ:=(Complex.I/((b:ℂ)*((t:ℂ)+Complex.I*(2/5:ℂ))))*E (Complex.I*Real.pi*(-(4/3:ℂ)/((t:ℂ)+Complex.I*(2/5:ℂ))-Complex.I*(2/5:ℂ))*s)
       F (17/1000) 0 (-46/125) (fun t=>E (Complex.I*Real.pi*t*s)) y+F (-13/1000) 1 (11/25) (km s) x) := by
    intro s
    unfold OAI.SharpPlanar.HalfGapFast.candJet OAI.SharpPlanar.HalfGapFast.candData
    simp only [Bool.false_eq_true, ite_false, Bool.not_true, ite_true, OAI.SharpPlanar.fixed₁, OAI.SharpPlanar.fixed₂, x1, x2]
    rw [OAI.SharpPlanar.HalfGapFast.cardinalSeries0_eq_F, OAI.SharpPlanar.HalfGapFast.K_zero_eq_F]
    dsimp only [OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.HalfGapFast.mkX_false, OAI.SharpPlanar.HalfGapFast.mkX_true,
      OAI.SharpPlanar.HalfGapFast.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  dsimp only at hG1 hG2
  have hjet0 : ∀ n : ℕ, 0 < n → n % 12 ∈ OAI.SharpPlanar.residues → ∀ a : Bool, OAI.SharpPlanar.HalfGapFast.candJet x1 x2 a 0 n = 0 := by
    intro n hn hR a; cases a
    · rw [hG1]; exact (hjets n hn hR).1
    · rw [hG2]; exact (hjets n hn hR).2.2.1
  have hjet1 : ∀ n : ℕ, 0 < n → n % 12 ∈ OAI.SharpPlanar.residues → n ≠ 1 → ∀ a : Bool, OAI.SharpPlanar.HalfGapFast.candJet x1 x2 a 1 n = 0 := by
    intro n hn hR hne a; cases a
    · rw [← (OAI.SharpPlanar.HalfGapFast.candJet_deriv x1 x2 false 0 n).deriv, funext hG1]
      exact (hjets n hn hR).2.1 hne
    · rw [← (OAI.SharpPlanar.HalfGapFast.candJet_deriv x1 x2 true 0 n).deriv, funext hG2]
      exact (hjets n hn hR).2.2.2
  intro s hs1 hs2
  refine ⟨?_, ?_⟩
  · have hle := OAI.SharpPlanar.HalfGapFast.seg_sign_false h1 h2 hjet0 hjet1 hs1 hs2
    rw [hG1] at hle; exact hle
  · have hge := OAI.SharpPlanar.HalfGapFast.seg_sign_true h1 h2 hjet0 hjet1 hs1 hs2
    rw [hG2] at hge; exact hge

