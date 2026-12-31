import OMAReductions.R_mo_454107_R2_H2_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc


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

namespace OAI.SharpPlanar.FastGrid
open scoped BigOperators
open Complex OAI.SharpPlanar OAI.SharpPlanar.FastBall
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
def residueList : List ℕ := [0, 1, 3, 4, 7, 9]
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


namespace OAI

namespace SharpPlanar
open scoped BigOperators
lemma min_div_lower {u D D₀ : ℝ} (hD₀ : 0 < D₀) (hD : D₀ ≤ D) :
    min u 0/D₀  ≤  u/D := by
  by_cases hu : 0 ≤ u
  · rw [min_eq_right hu,zero_div]
    exact div_nonneg hu (hD₀.le.trans hD)
  · rw [min_eq_left (le_of_not_ge hu)]
    apply (div_le_div_iff₀ hD₀ (hD₀.trans_le hD)).mpr
    exact mul_le_mul_of_nonpos_left hD (le_of_not_ge hu)
lemma rational_pair_lower {u v s s₀ n : ℝ}
    (hn : 0 ≤ n) (hn₀ : n < s₀) (hs : s₀ ≤ s) :
    min u 0/(s₀-n)^2+min v 0*n/(s₀*(s₀-n))  ≤ 
      u/(s-n)^2+v*n/(s*(s-n)) := by
  have hn₁ : 0 < s₀-n := sub_pos.mpr hn₀
  have hs₀ : 0 < s₀ := hn.trans_lt hn₀
  have hc' : min u 0/(s₀-n)^2  ≤  u/(s-n)^2 := by
    apply min_div_lower (sq_pos_of_pos hn₁)
    nlinarith
  have hd' : min v 0/(s₀*(s₀-n))  ≤  v/(s*(s-n)) := by
    apply min_div_lower (mul_pos hs₀ hn₁)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ s-n)]
  have hd:=mul_le_mul_of_nonneg_right hd' hn
  convert add_le_add hc' hd using 1 <;> first | rfl | ring
lemma rational_finite_lower {ι : Type*} [Fintype ι]
    (c d n : ι → ℝ) (C s₀ s : ℝ)
    (hn : ∀ i,0 ≤ n i) (hn₀ : ∀ i,n i < s₀) (hs₀ : 0 < s₀) (hs : s₀ ≤ s) :
    C+min (∑ i,d i) 0/s₀+
      ∑ i,(min (c i) 0/(s₀-n i)^2+min (d i) 0*n i/(s₀*(s₀-n i)))  ≤ 
    C+∑ i,(c i/(s-n i)^2+d i/(s-n i)) := by
  have hd:=min_div_lower (u:=∑ i,d i) hs₀ hs
  have hp:=Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    rational_pair_lower (u:=c i) (v:=d i) (hn i) (hn₀ i) hs)
  have hsne : s≠0 := (hs₀.trans_le hs).ne'
  have he (i : ι) : d i/(s-n i)=d i/s+d i*n i/(s*(s-n i)) := by
    have hne : s-n i≠0 := (sub_pos.mpr ((hn₀ i).trans_le hs)).ne'
    field_simp; ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib,← Finset.sum_div] at hp ⊢
  linarith
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open Set Filter
open scoped Topology
open scoped BigOperators
lemma logSin_hasDeriv (a r x : ℝ) (hx : Real.sin (a*(x-r)) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log (Real.sin (a*(u-r))))
      (a*Real.cos (a*(x-r))/Real.sin (a*(x-r))) x := by
  have hd := (((hasDerivAt_id x).sub_const r).const_mul a).sin.log hx
  simpa only [id_eq, mul_one, mul_comm] using hd

lemma cot_scaled_hasDeriv (a r x : ℝ) (hx : Real.sin (a*(x-r)) ≠ 0) :
    HasDerivAt (fun u : ℝ => a*Real.cos (a*(u-r))/Real.sin (a*(u-r)))
      (-a^2/(Real.sin (a*(x-r)))^2) x := by
  have hp := ((hasDerivAt_id x).sub_const r).const_mul a
  have hd := (hp.cos.const_mul a).div hp.sin hx
  simp only [id_eq, mul_one] at hd
  apply hd.congr_deriv
  congr 1
  nlinarith [sq_nonneg a, Real.sin_sq_add_cos_sq (a*(x-r)),
    congrArg (fun t : ℝ => a^2*t) (Real.sin_sq_add_cos_sq (a*(x-r)))]

lemma logSin_concaveOn {D : Set ℝ} (hD : Convex ℝ D) (a r : ℝ)
    (hs : ∀ x ∈ D, Real.sin (a*(x-r)) ≠ 0) :
    ConcaveOn ℝ D (fun x : ℝ => Real.log (Real.sin (a*(x-r)))) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos hD
    (f' := fun x => a*Real.cos (a*(x-r))/Real.sin (a*(x-r)))
    (f'' := fun x => -a^2/Real.sin (a*(x-r))^2)
  · exact (by fun_prop : Continuous fun x : ℝ => Real.sin (a*(x-r))).continuousOn.log hs
  · intro x hx
    exact (logSin_hasDeriv a r x (hs _ (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    exact (cot_scaled_hasDeriv a r x (hs _ (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

lemma sinc_ne_zero {a x : ℝ} (ha : a ≠ 0)
    (hs : x ≠ 0 → Real.sin (a*x) ≠ 0) : Real.sinc (a*x) ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ha hx)]
    exact div_ne_zero (hs hx) (mul_ne_zero ha hx)

lemma logSinc_hasDeriv (a x : ℝ) (ha : a ≠ 0) (hx : x ≠ 0)
    (hs : Real.sin (a*x) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log (Real.sinc (a*u)))
      (a*Real.cos (a*x)/Real.sin (a*x) - 1/x) x := by
  have hp := (hasDerivAt_id x).const_mul a
  have hd := (hp.sin.div hp (mul_ne_zero ha hx)).log (div_ne_zero hs (mul_ne_zero ha hx))
  have he : (fun u : ℝ => Real.log (Real.sinc (a*u))) =ᶠ[𝓝 x]
      (fun u : ℝ => Real.log (Real.sin (a*u)/(a*u))) := by
    filter_upwards [eventually_ne_nhds hx] with u hu
    rw [Real.sinc_of_ne_zero (mul_ne_zero ha hu)]
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u : ℝ => Real.log (Real.sin (a*u)/(a*u))) _ he
  simp only [Pi.div_apply, id_eq, mul_one] at hd
  apply hd.congr_deriv
  field_simp

lemma logSinc_deriv_hasDeriv (a x : ℝ) (hx : x ≠ 0)
    (hs : Real.sin (a*x) ≠ 0) :
    HasDerivAt (fun u : ℝ => a*Real.cos (a*u)/Real.sin (a*u) - 1/u)
      (1/x^2 - a^2/Real.sin (a*x)^2) x := by
  have hd := (cot_scaled_hasDeriv a 0 x (by simpa using hs)).sub
    ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx)
  simp only [id_eq, sub_zero, zero_mul, one_mul, zero_sub] at hd
  apply hd.congr_deriv
  ring


lemma logSinc_concaveOn {D : Set ℝ} (hD : Convex ℝ D) (a : ℝ) (ha : a ≠ 0)
    (h0 : (0 : ℝ) ∉ interior D)
    (hs : ∀ x ∈ D, x ≠ 0 → Real.sin (a*x) ≠ 0) :
    ConcaveOn ℝ D (fun x : ℝ => Real.log (Real.sinc (a*x))) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos hD
    (f' := fun x => a*Real.cos (a*x)/Real.sin (a*x) - 1/x)
    (f'' := fun x => 1/x^2 - a^2/Real.sin (a*x)^2)
  · apply (Real.continuous_sinc.comp (by fun_prop)).continuousOn.log
    exact fun x hx => sinc_ne_zero ha (hs x hx)
  · intro x hx
    have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    exact (logSinc_hasDeriv a x ha hx0 (hs x (interior_subset hx) hx0)).hasDerivWithinAt
  · intro x hx
    have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    exact (logSinc_deriv_hasDeriv a x hx0 (hs x (interior_subset hx) hx0)).hasDerivWithinAt
  · intro x hx
    have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    have hsin : Real.sin (a*x) ≠ 0 := hs x (interior_subset hx) hx0
    apply sub_nonpos.mpr
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hx0) (sq_pos_of_ne_zero hsin)).mpr
    have hh : Real.sin (a*x)^2 ≤ (a*x)^2 := by
      exact sq_le_sq.mpr Real.abs_sin_le_abs
    nlinarith

end SharpPlanar


namespace SharpPlanar
open Set Filter
open scoped Topology

noncomputable def dividedP (a : ℕ) (u : ℝ) : ℝ :=
  (Real.pi/6)^2 * (Real.sinc (Real.pi*u/12))^2 *
    ∏ r ∈ residues.erase a, (2*Real.sin (Real.pi*(a+u-r)/12))^2

lemma dividedP_zero (a : ℕ) (ha : a < 12) : dividedP a 0 = Q a := by
  simp [dividedP,Q,Nat.mod_eq_of_lt ha]

lemma dividedP_factor (a : ℕ) (ha : a ∈ residues) (u : ℝ) :
    u^2 * dividedP a u = P (a+u) := by
  rw [P,← Finset.mul_prod_erase residues (fun r : ℕ => (2*Real.sin (Real.pi*(a+u-r)/12))^2) ha]
  unfold dividedP
  rw [show ((a:ℝ)+u-a)=u by ring]
  have hs : (Real.pi*u/12)*Real.sinc (Real.pi*u/12) = Real.sin (Real.pi*u/12) := by
    by_cases hz : Real.pi*u/12 = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz,mul_div_cancel₀ _ hz]
  rw [← hs]
  ring

lemma sine_twelfth_ne {v : ℝ} (hl : -12 < v) (hr : v < 12) (hv : v ≠ 0) :
    Real.sin (Real.pi*v/12) ≠ 0 := by
  rw [ne_eq,Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0 < v+12 by linarith)])
    (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0 < 12-v by linarith)])]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hv) (by norm_num)

noncomputable def leftHalf : ℕ → ℝ
  | 0 => 3/2 | 1 => 1/2 | 3 => 1 | 4 => 1/2 | 7 => 3/2 | 9 => 1 | _ => 0
noncomputable def rightHalf : ℕ → ℝ
  | 0 => 1/2 | 1 => 1 | 3 => 1/2 | 4 => 3/2 | 7 => 1 | 9 => 3/2 | _ => 0

lemma half_pos (a : ℕ) (ha : a ∈ residues) : 0 < leftHalf a ∧ 0 < rightHalf a := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [leftHalf,rightHalf]
lemma half_bounds (a : ℕ) (ha : a ∈ residues) {u : ℝ}
    (hu : u ∈ Icc (-leftHalf a) (rightHalf a)) : -12 < u ∧ u < 12 := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [leftHalf,rightHalf,mem_Icc] at hu <;>
    constructor <;> linarith
lemma other_sine_ne (a : ℕ) (ha : a ∈ residues) {u : ℝ}
    (hu : u ∈ Icc (-leftHalf a) (rightHalf a)) (r : ℕ) (hr : r ∈ residues.erase a) :
    Real.sin (Real.pi*(a+u-r)/12) ≠ 0 := by
  apply sine_twelfth_ne
  all_goals
    have hra := (Finset.mem_erase.mp hr).1
    have hrr := (Finset.mem_erase.mp hr).2
    simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha hrr
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hrr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | (norm_num [leftHalf,rightHalf,mem_Icc] at hu ⊢; grind)

lemma dividedP_pos (a : ℕ) (ha : a ∈ residues) {u : ℝ}
    (hu : u ∈ Icc (-leftHalf a) (rightHalf a)) : 0 < dividedP a u := by
  apply mul_pos
  · apply mul_pos (sq_pos_of_pos (by positivity))
    apply sq_pos_of_ne_zero
    rw [show Real.pi*u/12=(Real.pi/12)*u by ring]
    apply sinc_ne_zero (a := Real.pi/12) (by positivity)
    intro hu0
    have hb := half_bounds a ha hu
    convert sine_twelfth_ne hb.1 hb.2 hu0 using 1; congr 1; ring
  · exact Finset.prod_pos (fun r hr => sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (other_sine_ne a ha hu r hr)))

lemma dividedP_log (a : ℕ) (ha : a ∈ residues) {u : ℝ}
    (hu : u ∈ Icc (-leftHalf a) (rightHalf a)) :
    Real.log (dividedP a u) = 2*Real.log (Real.pi/6) +
      2*Real.log (Real.sinc (Real.pi*u/12)) +
      ∑ r ∈ residues.erase a, (2*Real.log 2 + 2*Real.log (Real.sin (Real.pi*(a+u-r)/12))) := by
  have hn (r : ℕ) (hr : r ∈ residues.erase a) : 2*Real.sin (Real.pi*(a+u-r)/12) ≠ 0 :=
    mul_ne_zero (by norm_num) (other_sine_ne a ha hu r hr)
  have hb := half_bounds a ha hu
  have hsi : Real.sinc (Real.pi*u/12) ≠ 0 := by
    convert sinc_ne_zero (a := Real.pi/12) (by positivity)
      (fun hu0 => by convert sine_twelfth_ne hb.1 hb.2 hu0 using 1; congr 1; ring) using 1; congr 1; ring
  unfold dividedP
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hsi)) (Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero 2 (hn r hr))),
    Real.log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hsi),Real.log_pow,Real.log_pow,Real.log_prod (fun r hr => pow_ne_zero 2 (hn r hr))]
  simp only [Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Real.log_pow,Real.log_mul (by norm_num) (other_sine_ne a ha hu r hr)]
  push_cast
  ring

end SharpPlanar


namespace SharpPlanar
open Set Filter
open scoped Topology

lemma concaveOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ}
    (hD : Convex ℝ D) (g : ι → ℝ → ℝ) (hg : ∀ r ∈ s, ConcaveOn ℝ D (g r)) :
    ConcaveOn ℝ D (fun u => ∑ r ∈ s, g r u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0:ℝ) hD
  | @insert r s hrs ih =>
    have hh : ConcaveOn ℝ D (fun u => g r u + ∑ r ∈ s, g r u) := (hg r (Finset.mem_insert_self ..)).add (ih (fun v hv => hg v (Finset.mem_insert_of_mem hv)))
    simpa only [Finset.sum_insert hrs, Pi.add_apply] using hh

lemma dividedP_log_concave (a : ℕ) (ha : a ∈ residues) {D : Set ℝ}
    (hD : Convex ℝ D) (hsub : D ⊆ Icc (-leftHalf a) (rightHalf a))
    (h0 : (0:ℝ) ∉ interior D) : ConcaveOn ℝ D (fun u => Real.log (dividedP a u)) := by
  have hsinc0 := logSinc_concaveOn hD (Real.pi/12) (by positivity) h0 (fun u hu hu0 => by
    have hb := half_bounds a ha (hsub hu)
    rw [show (Real.pi/12)*u = Real.pi*u/12 by ring]
    exact sine_twelfth_ne hb.1 hb.2 hu0)
  have hsinc : ConcaveOn ℝ D (fun u => Real.log (Real.sinc (Real.pi*u/12))) := by
    apply hsinc0.congr
    intro u hu
    dsimp only
    rw [show (Real.pi/12)*u = Real.pi*u/12 by ring]
  have hother (r : ℕ) (hr : r ∈ residues.erase a) :
      ConcaveOn ℝ D (fun u => 2*Real.log 2 + 2*Real.log (Real.sin (Real.pi*(a+u-r)/12))) := by
    have hh0 := logSin_concaveOn hD (Real.pi/12) ((r:ℝ)-a) (fun u hu => by
      rw [show (Real.pi/12)*(u-((r:ℝ)-a)) = Real.pi*(a+u-r)/12 by ring]
      exact other_sine_ne a ha (hsub hu) r hr)
    have hh : ConcaveOn ℝ D (fun u => Real.log (Real.sin (Real.pi*(a+u-r)/12))) := by
      apply hh0.congr
      intro u hu
      dsimp only
      rw [show (Real.pi/12)*(u-((r:ℝ)-a)) = Real.pi*(a+u-r)/12 by ring]
    exact (concaveOn_const (2*Real.log 2) hD).add (ConcaveOn.smul (by norm_num : 0 ≤ (2:ℝ)) hh)
  have hh : ConcaveOn ℝ D (fun u => 2*Real.log (Real.pi/6) + 2*Real.log (Real.sinc (Real.pi*u/12)) + ∑ r ∈ residues.erase a, (2*Real.log 2 + 2*Real.log (Real.sin (Real.pi*(a+u-r)/12)))) := ((concaveOn_const (2*Real.log (Real.pi/6)) hD).add
    (ConcaveOn.smul (by norm_num : 0 ≤ (2:ℝ)) hsinc)).add
      (concaveOn_finset_sum (residues.erase a) hD _ hother)
  apply hh.congr
  intro u hu
  exact (dividedP_log a ha (hsub hu)).symm

lemma lower_of_log_concave {f : ℝ → ℝ} {v w l : ℝ} (hl : 0 < l)
    (hp : ∀ u ∈ uIcc v w, 0 < f u)
    (hc : ConcaveOn ℝ (uIcc v w) (fun u => Real.log (f u)))
    (hv : l ≤ f v) (hw : l ≤ f w) {u : ℝ} (hu : u ∈ uIcc v w) : l ≤ f u := by
  have hs := hc.ge_on_segment (left_mem_uIcc) (right_mem_uIcc)
    (show u ∈ segment ℝ v w by simpa only [segment_eq_uIcc] using hu)
  have hj : Real.log l ≤ Real.log (f u) := le_trans (le_min
    (Real.log_le_log hl hv) (Real.log_le_log hl hw)) hs
  exact (Real.log_le_log_iff hl (hp u hu)).mp hj

end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open Set
lemma P_period (s : ℝ) : P (s+12) = P s := by
  simp only [P_cos_factor, show Real.pi*(s+12-2)/6 = Real.pi*(s-2)/6 + 2*Real.pi by ring,
    Real.cos_add_two_pi]
lemma P_reflect (s : ℝ) : P (4-s) = P s := by
  simp only [P_cos_factor, show Real.pi*(4-s-2)/6 = -(Real.pi*(s-2)/6) by ring,
    Real.cos_neg]
lemma P_half : P (1/2) = 3-2*Real.sqrt 2 := by
  rw [P_cos_factor,show Real.pi*((1/2:ℝ)-2)/6 = -(Real.pi/4) by ring,
    Real.cos_neg,Real.cos_pi_div_four]
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : 4*(Real.sqrt 2/2)^2-3 = (-1:ℝ) := by nlinarith
  rw [he]
  nlinarith
lemma P_two : P 2 = 1 := by norm_num [P_cos_factor]
lemma P_eight : P 8 = 9 := by
  rw [P_cos_factor,show Real.pi*((8:ℝ)-2)/6 = Real.pi by ring,Real.cos_pi]
  norm_num
lemma P_short_lower : (17/100:ℝ) < P (1/2) := by
  rw [P_half]
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2:ℝ)
  have hb : Real.sqrt 2 < 283/200 := by nlinarith
  linarith
lemma P_long_lower : (4:ℝ) ≤ P (11/2) := by
  rw [P_cos_factor]
  have ha : Real.pi*((11/2:ℝ)-2)/6 = 7*Real.pi/12 := by ring
  rw [ha]
  have hc1 : Real.cos (7*Real.pi/12) ≤ 0 := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/2)
      (by linarith [Real.pi_pos] : 7*Real.pi/12 ≤ Real.pi)
      (by linarith [Real.pi_pos] : Real.pi/2 ≤ 7*Real.pi/12)
    simpa using hh
  have hc2 : -(1/2:ℝ) ≤ Real.cos (7*Real.pi/12) := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 7*Real.pi/12)
      (by linarith [Real.pi_pos] : 2*Real.pi/3 ≤ Real.pi)
      (by linarith [Real.pi_pos] : 7*Real.pi/12 ≤ 2*Real.pi/3)
    have he : Real.cos (2*Real.pi/3) = -(1/2:ℝ) := by
      rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    rwa [he] at hh
  have hsq : Real.cos (7*Real.pi/12)^2 ≤ 1/4 := by nlinarith
  have h1 : (4*Real.cos (7*Real.pi/12)^2-3)^2 ≥ 4 := by nlinarith [sq_nonneg (Real.cos (7*Real.pi/12))]
  have h2 : (1-2*Real.cos (7*Real.pi/12))^2 ≥ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
lemma P_other_midpoints : P (7/2) = P (1/2) ∧ P (21/2) = P (11/2) ∧ P (-3/2) = P (11/2) := by
  constructor
  · convert P_reflect (1/2) using 1; congr 1; norm_num
  constructor
  · have hp := P_period (-(3/2))
    have hr := P_reflect (11/2)
    norm_num at hp hr
    exact hp.trans hr
  · convert P_reflect (11/2) using 1; congr 1; norm_num

lemma barrier_endpoints (a : ℕ) (ha : a ∈ residues) :
    (17/25:ℝ) ≤ dividedP a (-leftHalf a) ∧ (17/25:ℝ) ≤ dividedP a (rightHalf a) := by
  have hl := dividedP_factor a ha (-leftHalf a)
  have hr := dividedP_factor a ha (rightHalf a)
  have hs := P_short_lower
  have ht := P_two
  have he := P_eight
  have hg := P_long_lower
  have hm := P_other_midpoints
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [leftHalf,rightHalf] at hl hr ⊢ <;>
    norm_num at hm <;> constructor <;> nlinarith [hm.1,hm.2.1,hm.2.2]
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
open Set
lemma dividedP_lower (a : ℕ) (ha : a ∈ residues) {u : ℝ}
    (hu : u ∈ Icc (-leftHalf a) (rightHalf a)) : (17/25:ℝ) ≤ dividedP a u := by
  have hpos := half_pos a ha
  have hend := barrier_endpoints a ha
  have hcenter : (17/25:ℝ) ≤ dividedP a 0 := by
    rw [dividedP_zero a (residue_lt ha)]
    have hh := Q_lower a (by simpa only [Nat.mod_eq_of_lt (residue_lt ha)] using ha)
    linarith
  by_cases hu0 : u ≤ 0
  · have hab : -leftHalf a ≤ (0:ℝ) := by linarith
    have hsub : Icc (-leftHalf a) 0 ⊆ Icc (-leftHalf a) (rightHalf a) := by
      intro v hv
      exact ⟨hv.1, le_trans hv.2 hpos.2.le⟩
    have hc := dividedP_log_concave a ha (convex_Icc _ _) hsub (by simp [interior_Icc])
    apply lower_of_log_concave (v := -leftHalf a) (w := 0) (by norm_num)
    · simpa only [uIcc_of_le hab] using fun v hv => dividedP_pos a ha (hsub hv)
    · simpa only [uIcc_of_le hab] using hc
    · exact hend.1
    · exact hcenter
    · simpa only [uIcc_of_le hab] using show u ∈ Icc (-leftHalf a) 0 from ⟨hu.1,hu0⟩
  · have hab : (0:ℝ) ≤ rightHalf a := hpos.2.le
    have hsub : Icc 0 (rightHalf a) ⊆ Icc (-leftHalf a) (rightHalf a) := by
      intro v hv
      exact ⟨le_trans (by linarith) hv.1,hv.2⟩
    have hc := dividedP_log_concave a ha (convex_Icc _ _) hsub (by simp [interior_Icc])
    apply lower_of_log_concave (v := 0) (w := rightHalf a) (by norm_num)
    · simpa only [uIcc_of_le hab] using fun v hv => dividedP_pos a ha (hsub hv)
    · simpa only [uIcc_of_le hab] using hc
    · exact hcenter
    · exact hend.2
    · simpa only [uIcc_of_le hab] using show u ∈ Icc 0 (rightHalf a) from ⟨by linarith,hu.2⟩


def zeroGrid (m : ℝ) : Prop := ∃ k : ℤ, ∃ a ∈ residues, m=12*(k:ℝ)+(a:ℝ)
lemma zeroGrid_shift {m : ℝ} (hm : zeroGrid m) (j : ℤ) : zeroGrid (12*(j:ℝ)+m) := by
  rcases hm with ⟨k,a,ha,rfl⟩
  refine ⟨j+k,a,ha,?_⟩
  push_cast
  ring
lemma neighboring_zeros (a : ℕ) (ha : a ∈ residues) :
    zeroGrid ((a:ℝ)-2*leftHalf a) ∧ zeroGrid ((a:ℝ)+2*rightHalf a) := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · exact ⟨-1,9,by decide,by norm_num [leftHalf]⟩
    · exact ⟨0,1,by decide,by norm_num [rightHalf]⟩
  · constructor
    · exact ⟨0,0,by decide,by norm_num [leftHalf]⟩
    · exact ⟨0,3,by decide,by norm_num [rightHalf]⟩
  · constructor
    · exact ⟨0,1,by decide,by norm_num [leftHalf]⟩
    · exact ⟨0,4,by decide,by norm_num [rightHalf]⟩
  · constructor
    · exact ⟨0,3,by decide,by norm_num [leftHalf]⟩
    · exact ⟨0,7,by decide,by norm_num [rightHalf]⟩
  · constructor
    · exact ⟨0,4,by decide,by norm_num [leftHalf]⟩
    · exact ⟨0,9,by decide,by norm_num [rightHalf]⟩
  · constructor
    · exact ⟨0,7,by decide,by norm_num [leftHalf]⟩
    · exact ⟨1,0,by decide,by norm_num [rightHalf]⟩


theorem P_nearest_lower (s m : ℝ) (hm : zeroGrid m)
    (hnear : ∀ n : ℝ, zeroGrid n → |s-m| ≤ |s-n|) : (17/25:ℝ)*(s-m)^2 ≤ P s := by
  rcases hm with ⟨k,a,ha,rfl⟩
  have hl := hnear _ (zeroGrid_shift (neighboring_zeros a ha).1 k)
  have hr := hnear _ (zeroGrid_shift (neighboring_zeros a ha).2 k)
  have hls := sq_le_sq.mpr hl
  have hrs := sq_le_sq.mpr hr
  have hp := half_pos a ha
  have hu : s-(12*(k:ℝ)+a) ∈ Icc (-leftHalf a) (rightHalf a) := by
    constructor <;> nlinarith
  have hv := dividedP_lower a ha hu
  have hf := dividedP_factor a ha (s-(12*(k:ℝ)+a))
  have hperiod : P (a+(s-(12*(k:ℝ)+a)))=P s := by
    convert (show Function.Periodic P (12:ℝ) from P_period).sub_int_mul_eq k (x := s) using 1
    congr 1
    ring
  rw [hperiod] at hf
  nlinarith [mul_nonneg (sq_nonneg (s-(12*(k:ℝ)+a))) (sub_nonneg.mpr hv)]
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
lemma P_local_lower (k a : ℕ) (ha : a∈residues) {s : ℝ}
    (hu : s-(12*(k:ℝ)+a) ∈ Set.Icc (-leftHalf a) (rightHalf a)) :
    (17/25:ℝ)*(s-(12*(k:ℝ)+a))^2 ≤ P s := by
  have hv:=dividedP_lower a ha hu
  have hf:=dividedP_factor a ha (s-(12*(k:ℝ)+a))
  have he : P ((a:ℝ)+(s-(12*(k:ℝ)+a)))=P s := by
    convert (show Function.Periodic P (12:ℝ) from P_period).sub_int_mul_eq (k:ℤ) (x:=s) using 1
    push_cast
    congr 1
    ring
  rw [he] at hf
  nlinarith [mul_nonneg (sq_nonneg (s-(12*(k:ℝ)+a))) (sub_nonneg.mpr hv)]
lemma tail_node_of_half (s : ℝ) (hs : (83:ℝ)/2 ≤ s) (k a : ℕ) (ha : a∈residues)
    (hu : s-(12*(k:ℝ)+a) ∈ Set.Icc (-leftHalf a) (rightHalf a))
    (hm : s-(12*(k:ℝ)+a) < (3:ℝ)/2) :
    ∃ n : Node,40 < n.val ∧ (83:ℝ)/2 ≤ n.val ∧ (17/25:ℝ)*(s-n.val)^2 ≤ P s := by
  have hv : (40:ℝ) < 12*(k:ℝ)+a := by linarith
  have hn : 40 < 12*k+a := by exact_mod_cast hv
  have hr : (12*k+a)%12∈residues := by
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,zero_mul,Nat.zero_mod,zero_add,
      Nat.mod_eq_of_lt (residue_lt ha)] using ha
  let n : Node:=⟨12*k+a,by omega,hr⟩
  have he : (n.val:ℝ)=12*(k:ℝ)+a := by simp [n]
  have hn43 : 43 ≤ n.val := by
    have hh : 40 < n.val := hn
    have hg:=n.prop.2
    by_contra hh'
    have hc : n.val=41 ∨ n.val=42 := by omega
    rcases hc with hc|hc <;> norm_num [hc,residues] at hg
  have hn43' : (43:ℝ) ≤ n.val := by exact_mod_cast hn43
  exact ⟨n,hn,by linarith,by rw [he]; exact P_local_lower k a ha hu⟩
lemma tail_barrier_node {s : ℝ} (hs : (83:ℝ)/2 ≤ s) :
    ∃ n : Node,40 < n.val ∧ (83:ℝ)/2 ≤ n.val ∧ (17/25:ℝ)*(s-n.val)^2 ≤ P s := by
  let k : ℕ:=⌊s/12⌋₊
  have hk : (k:ℝ) ≤ s/12 := Nat.floor_le (by linarith : (0:ℝ) ≤ s/12)
  have hk' : s/12 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  let r : ℝ:=s-12*(k:ℝ)
  have hr : 0 ≤ r ∧ r < 12 := by dsimp [r]; constructor <;> linarith
  by_cases h0 : r < (1:ℝ)/2
  · apply tail_node_of_half s hs k 0 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  by_cases h1 : r < 2
  · apply tail_node_of_half s hs k 1 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  by_cases h3 : r < (7:ℝ)/2
  · apply tail_node_of_half s hs k 3 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  by_cases h4 : r < (11:ℝ)/2
  · apply tail_node_of_half s hs k 4 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  by_cases h7 : r < 8
  · apply tail_node_of_half s hs k 7 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  by_cases h9 : r < (21:ℝ)/2
  · apply tail_node_of_half s hs k 9 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf]; dsimp [r] at *; constructor <;> linarith
    · dsimp [r] at *; norm_num; linarith
  · apply tail_node_of_half s hs (k+1) 0 (by norm_num [residues])
    · norm_num [leftHalf,rightHalf,Nat.cast_add]; dsimp [r] at *; constructor <;> linarith
    · norm_num [Nat.cast_add]; dsimp [r] at *; linarith
end SharpPlanar

end OAI


namespace OAI.SharpPlanar.TailFast

open scoped BigOperators
open OAI.SharpPlanar OAI.SharpPlanar.IntegerBasis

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

def approxCInt (a : Bool) (n : ℕ) : ℤ := if a then (approxRaw n).2.2.1 else (approxRaw n).1
def approxDInt (a : Bool) (n : ℕ) : ℤ := if a then (approxRaw n).2.2.2 else (approxRaw n).2.1

def approxCQ (a : Bool) (n : ℕ) : ℚ :=
  if n = 0 then (if a then 0 else 1) else (approxCInt a n : ℚ) / 10 ^ 7
def approxDQ (a : Bool) (n : ℕ) : ℚ :=
  if n = 0 then (if a then -46 / 125 else 11 / 25) else (approxDInt a n : ℚ) / 10 ^ 7
def approxConstQ (a : Bool) : ℚ := if a then 17 / 1000 else -13 / 1000

def shortNode : Fin 21 → Node := ![⟨1,by norm_num [residues]⟩,⟨3,by norm_num [residues]⟩,⟨4,by norm_num [residues]⟩,⟨7,by norm_num [residues]⟩,⟨9,by norm_num [residues]⟩,⟨12,by norm_num [residues]⟩,⟨13,by norm_num [residues]⟩,⟨15,by norm_num [residues]⟩,⟨16,by norm_num [residues]⟩,⟨19,by norm_num [residues]⟩,⟨21,by norm_num [residues]⟩,⟨24,by norm_num [residues]⟩,⟨25,by norm_num [residues]⟩,⟨27,by norm_num [residues]⟩,⟨28,by norm_num [residues]⟩,⟨31,by norm_num [residues]⟩,⟨33,by norm_num [residues]⟩,⟨36,by norm_num [residues]⟩,⟨37,by norm_num [residues]⟩,⟨39,by norm_num [residues]⟩,⟨40,by norm_num [residues]⟩]
lemma shortNode_inj : Function.Injective shortNode := by decide +kernel
lemma shortNode_le (i : Fin 21) : (shortNode i).val ≤ 40 := by revert i; decide +kernel
lemma shortNode_cover_check : ∀ n : Fin 41, 0 < n.val ∧ n.val % 12 ∈ residues →
    ∃ i : Fin 21, (shortNode i).val = n.val := by decide +kernel
lemma shortNode_range (n : Node) : (∃ i, shortNode i = n) ↔ n.val ≤ 40 := by
  constructor
  · rintro ⟨i, rfl⟩; exact shortNode_le i
  · intro hn
    obtain ⟨i, hi⟩ := shortNode_cover_check ⟨n.val, Nat.lt_succ_of_le hn⟩ n.prop
    exact ⟨i, Subtype.ext hi⟩

abbrev HeadNodeIndex := Option (Fin 21)
def headNodeNat : HeadNodeIndex → ℕ
  | none => 0
  | some i => (shortNode i).val
lemma headNodeNat_le (i : HeadNodeIndex) : headNodeNat i ≤ 40 := by
  cases i with | none => norm_num [headNodeNat] | some i => exact shortNode_le i

noncomputable def headC (p : CardinalData) : HeadNodeIndex → ℝ
  | none => p.c₀
  | some i => p.x (shortNode i, false)
noncomputable def headD (p : CardinalData) : HeadNodeIndex → ℝ
  | none => p.d₀
  | some i => p.x (shortNode i, true)
noncomputable def headRational (p : CardinalData) (s : ℝ) : ℝ :=
  p.C + ∑ i, (headC p i / (s - headNodeNat i) ^ 2 + headD p i / (s - headNodeNat i))

lemma approxRaw_large {n : ℕ} (hn : 40 < n) : approxRaw n = (0, 0, 0, 0) := by
  unfold approxRaw
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    first | omega | rfl

lemma approxList_mem (a : Bool) :
    Memℓp (fun ni : Node × Bool => if ni.2 then (approxDInt a ni.1.val : ℝ) / 10 ^ 7 else (approxCInt a ni.1.val : ℝ) / 10 ^ 7) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  let S : Finset (Node × Bool) := (Finset.univ.image fun i : Fin 21 => (shortNode i, false)) ∪ (Finset.univ.image fun i : Fin 21 => (shortNode i, true))
  apply summable_of_ne_finset_zero (s := S)
  intro ni hni
  have hgt : 40 < ni.1.val := by
    by_contra hle
    obtain ⟨i, hi⟩ := (shortNode_range ni.1).mpr (by omega)
    apply hni; simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases hb : ni.2
    · left; exact ⟨i, Prod.ext hi hb.symm⟩
    · right; exact ⟨i, Prod.ext hi hb.symm⟩
  have h0 := approxRaw_large hgt
  cases ni.2 <;> simp [approxCInt, approxDInt, h0]

noncomputable def approxList (a : Bool) : X :=
  ⟨fun ni => if ni.2 then (approxDInt a ni.1.val : ℝ) / 10 ^ 7 else (approxCInt a ni.1.val : ℝ) / 10 ^ 7, approxList_mem a⟩

noncomputable def approxData (a : Bool) : CardinalData :=
  if a then fixed₂ (approxList true) else fixed₁ (approxList false)

lemma approxList_zero_of_gt (a : Bool) {n : Node} (hn : 40 < n.val) (d : Bool) :
    approxList a (n, d) = 0 := by
  have h0 := approxRaw_large hn
  cases d <;> simp [approxList, approxCInt, approxDInt, h0]

lemma approx_headC (a : Bool) (i : HeadNodeIndex) :
    headC (approxData a) i = (approxCQ a (headNodeNat i) : ℝ) := by
  cases i with
  | none => cases a <;> norm_num [headC, approxData, fixed₁, fixed₂, approxCQ, headNodeNat]
  | some i =>
    have hne : (shortNode i).val ≠ 0 := (shortNode i).prop.1.ne'
    cases a <;> simp [headC, approxData, fixed₁, fixed₂, approxList, approxCQ, headNodeNat, hne]

lemma approx_headD (a : Bool) (i : HeadNodeIndex) :
    headD (approxData a) i = (approxDQ a (headNodeNat i) : ℝ) := by
  cases i with
  | none => cases a <;> norm_num [headD, approxData, fixed₁, fixed₂, approxDQ, headNodeNat]
  | some i =>
    have hne : (shortNode i).val ≠ 0 := (shortNode i).prop.1.ne'
    cases a <;> simp [headD, approxData, fixed₁, fixed₂, approxList, approxDQ, headNodeNat, hne]

def headLowerRatApprox (a : Bool) : ℚ :=
  let σ : ℚ := if a then 1 else -1
  σ * approxConstQ a +
    min (∑ i : HeadNodeIndex, σ * approxDQ a (headNodeNat i)) 0 / (83 / 2) +
    ∑ i : HeadNodeIndex, (min (σ * approxCQ a (headNodeNat i)) 0 / (83 / 2 - headNodeNat i) ^ 2 +
      min (σ * approxDQ a (headNodeNat i)) 0 * headNodeNat i / ((83 / 2) * (83 / 2 - headNodeNat i)))

lemma headLowerRatApprox_check (a : Bool) : (12 : ℚ) / 1000 < headLowerRatApprox a := by
  cases a <;> decide +kernel

lemma approx_head_lower (a : Bool) {s : ℝ} (hs : (83 : ℝ) / 2 ≤ s) :
    (12 : ℝ) / 1000 < (if a then 1 else -1) * headRational (approxData a) s := by
  let sC (i : HeadNodeIndex) : ℝ := (if a then 1 else -1) * headC (approxData a) i
  let sD (i : HeadNodeIndex) : ℝ := (if a then 1 else -1) * headD (approxData a) i
  have hh := rational_finite_lower sC sD (fun i => (headNodeNat i : ℝ))
    ((if a then 1 else -1) * (approxData a).C) ((83 : ℝ) / 2) s
    (fun i => Nat.cast_nonneg _) (fun i => by have hl : (headNodeNat i : ℝ) ≤ 40 := (by exact_mod_cast headNodeNat_le i); linarith)
    (by norm_num) hs
  have hCeq : (approxData a).C = (approxConstQ a : ℝ) := by
    cases a <;> norm_num [approxData, fixed₁, fixed₂, approxConstQ]
  have he : (headLowerRatApprox a : ℝ) =
      (if a then 1 else -1) * (approxData a).C + min (∑ i, sD i) 0 / (83 / 2) +
        ∑ i, (min (sC i) 0 / (83 / 2 - headNodeNat i) ^ 2 +
        min (sD i) 0 * headNodeNat i / ((83 / 2) * (83 / 2 - headNodeNat i))) := by
    simp only [headLowerRatApprox, sC, sD, approx_headC, approx_headD, hCeq,
      Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sum, Rat.cast_min, Rat.cast_zero,
      Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub, apply_ite,
      Rat.cast_one, Rat.cast_neg]
  rw [← he] at hh
  have hl : ((12 / 1000 : ℚ) : ℝ) < (headLowerRatApprox a : ℝ) := Rat.cast_lt.mpr (headLowerRatApprox_check a)
  norm_num at hl
  have ht := hl.trans_le hh
  have heq : (if a then 1 else -1) * headRational (approxData a) s =
      (if a then 1 else -1) * (approxData a).C +
        ∑ i, (sC i / (s - headNodeNat i) ^ 2 + sD i / (s - headNodeNat i)) := by
    rw [headRational, mul_add, Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro i _; dsimp only [sC, sD]; ring
  rw [heq]; linarith

lemma approx_mass_Q (a : Bool) :
    |approxCQ a 0| + |approxDQ a 0| +
      ∑ i : Fin 21, (|approxCQ a (shortNode i).val| + |approxDQ a (shortNode i).val|) < (226 : ℚ) / 100 := by
  cases a <;> decide +kernel

lemma approxList_norm_lt (a : Bool) :
    |(approxData a).c₀| + |(approxData a).d₀| + ‖approxList a‖ < (226 : ℝ) / 100 := by
  have hnorm : ‖approxList a‖ = ∑ i : Fin 21, (|(approxCQ a (shortNode i).val : ℝ)| + |(approxDQ a (shortNode i).val : ℝ)|) := by
    rw [X_norm]
    have ht := shortNode_inj.tsum_eq (f := fun n : Node => |approxList a (n, false)| + |approxList a (n, true)|) (by
      intro n hn
      apply (shortNode_range n).mpr
      by_contra hh
      have hgt : 40 < n.val := by omega
      exact hn (by simp [approxList_zero_of_gt a hgt]))
    rw [← ht, tsum_fintype]
    apply Finset.sum_congr rfl; intro i _
    have hne : (shortNode i).val ≠ 0 := (shortNode i).prop.1.ne'
    simp [approxList, approxCQ, approxDQ, hne]
  have hc0 : |(approxData a).c₀| = |(approxCQ a 0 : ℝ)| := by cases a <;> norm_num [approxData, fixed₁, fixed₂, approxCQ]
  have hd0 : |(approxData a).d₀| = |(approxDQ a 0 : ℝ)| := by cases a <;> norm_num [approxData, fixed₁, fixed₂, approxDQ]
  rw [hnorm, hc0, hd0]
  have hq := (Rat.cast_lt (K := ℝ)).mpr (approx_mass_Q a)
  simpa only [Rat.cast_add, Rat.cast_abs, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using hq

-- Candidate tail splitting and sign proof for arbitrary x1, x2 within 6/10^5 of approxList!
noncomputable def tailList (x : X) (N : ℕ) : X :=
  ⟨fun ni => if N < ni.1.val then x ni else 0,
    Memℓp.mono' x.prop (fun ni => by dsimp only; split_ifs <;> simp)⟩

lemma tailList_apply (x : X) (N : ℕ) (n : Node) (d : Bool) :
    tailList x N (n, d) = if N < n.val then x (n, d) else 0 := rfl

lemma tailList_norm_le_sub (x : X) (a : Bool) : ‖tailList x 40‖ ≤ ‖x - approxList a‖ := by
  rw [X_norm, X_norm]
  apply (X_summable_pairs (tailList x 40)).tsum_le_tsum _ (X_summable_pairs (x - approxList a))
  intro n
  by_cases hgt : 40 < n.val
  · simp [tailList_apply, hgt, approxList_zero_of_gt a hgt]
  · simp [tailList_apply, hgt]; positivity

noncomputable def candData (x1 x2 : X) (a : Bool) : CardinalData :=
  if a then fixed₂ x2 else fixed₁ x1
noncomputable def candJet (x1 x2 : X) (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (candData x1 x2 a) ell s + K (candData x1 x2 (!a)) ell s
noncomputable def headData (x1 x2 : X) (a : Bool) : CardinalData :=
  let p := candData x1 x2 a
  ⟨p.C, p.c₀, p.d₀, p.x - tailList p.x 40⟩
noncomputable def tailData (x1 x2 : X) (a : Bool) : CardinalData :=
  positiveData (tailList (candData x1 x2 a).x 40)
noncomputable def tailErrorJet (x1 x2 : X) (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (tailData x1 x2 a) ell s + K (candData x1 x2 (!a)) ell s

lemma tailErrorJet_deriv (x1 x2 : X) (a : Bool) (ell : ℕ) (s : ℝ) :
    HasDerivAt (tailErrorJet x1 x2 a ell) (tailErrorJet x1 x2 a (ell + 1) s) s :=
  (cardinalSeries_hasDerivAt _ _ _).add (K_hasDerivAt _ _ _)

lemma candJet_deriv (x1 x2 : X) (a : Bool) (ell : ℕ) (s : ℝ) :
    HasDerivAt (candJet x1 x2 a ell) (candJet x1 x2 a (ell + 1) s) s :=
  (cardinalSeries_hasDerivAt _ _ _).add (K_hasDerivAt _ _ _)

lemma headData_zero (x1 x2 : X) (a : Bool) (n : Node) (hn : 40 < n.val) (d : Bool) :
    (headData x1 x2 a).x (n, d) = 0 := by
  simp only [headData, lp.coeFn_sub, Pi.sub_apply, tailList_apply, hn, ite_true, sub_self]

lemma headData_low (x1 x2 : X) (a : Bool) (n : Node) (hn : n.val ≤ 40) (d : Bool) :
    (headData x1 x2 a).x (n, d) = (candData x1 x2 a).x (n, d) := by
  simp only [headData, lp.coeFn_sub, Pi.sub_apply, tailList_apply, not_lt.mpr hn, ite_false, sub_zero]

lemma cardinalSeries_sub {p q : CardinalData}
    (hC : p.C = q.C) (hc : p.c₀ = q.c₀) (hd : p.d₀ = q.d₀) (ell : ℕ) (s : ℝ) :
    cardinalSeries p ell s - cardinalSeries q ell s = cardinalSeries (positiveData (p.x - q.x)) ell s := by
  have he := (cardinalSeries_summable p ell s).tsum_sub (cardinalSeries_summable q ell s)
  simp only [cardinalSeries, positiveData, hC, hc, hd, zero_mul, zero_add]
  rw [add_sub_add_left_eq_sub, ← he]
  apply tsum_congr; intro n; simp only [lp.coeFn_sub, Pi.sub_apply]; ring

lemma candJet_split (x1 x2 : X) (a : Bool) (ell : ℕ) (s : ℝ) :
    candJet x1 x2 a ell s = cardinalSeries (headData x1 x2 a) ell s + tailErrorJet x1 x2 a ell s := by
  have hh := cardinalSeries_sub (p := candData x1 x2 a) (q := headData x1 x2 a) rfl rfl rfl ell s
  have he : (candData x1 x2 a).x - (headData x1 x2 a).x = tailList (candData x1 x2 a).x 40 := by
    simp only [headData]; abel
  rw [he] at hh
  unfold candJet tailErrorJet tailData
  linarith

lemma head_rational_factor (x1 x2 : X) (a : Bool) {s : ℝ} (hs : (83 : ℝ) / 2 ≤ s) :
    cardinalSeries (headData x1 x2 a) 0 s = P s * headRational (candData x1 x2 a) s := by
  have hfin : cardinalSeries (headData x1 x2 a) 0 s =
      (candData x1 x2 a).C * P s + (candData x1 x2 a).c₀ * basisMoment false 0 0 s +
        (candData x1 x2 a).d₀ * basisMoment true 0 0 s +
        ∑ i : Fin 21, ((candData x1 x2 a).x (shortNode i, false) * basisMoment false (shortNode i).val 0 s +
          (candData x1 x2 a).x (shortNode i, true) * basisMoment true (shortNode i).val 0 s) := by
    have ht := shortNode_inj.tsum_eq (f := fun n => (headData x1 x2 a).x (n, false) * basisMoment false n.val 0 s +
        (headData x1 x2 a).x (n, true) * basisMoment true n.val 0 s) (by
      intro n hn; apply (shortNode_range n).mpr; by_contra hh
      have hgt : 40 < n.val := by omega
      exact hn (by simp only [headData_zero x1 x2 a n hgt false, headData_zero x1 x2 a n hgt true, zero_mul, add_zero]))
    simp only [tsum_fintype, headData_low x1 x2 a _ (shortNode_le _)] at ht
    simp only [cardinalSeries, Pmoment_zero]; rw [← ht]; rfl
  have he (n : ℕ) (hn : n ≤ 40) (hr : n % 12 ∈ residues) (d : Bool) :
      basisMoment d n 0 s = P s / (s - n) ^ (if d then 1 else 2) := by
    have hns : (n : ℝ) ≤ 40 := by exact_mod_cast hn
    have hne : s - (n : ℝ) ≠ 0 := by linarith
    cases d
    · simp only [Bool.false_eq_true, ite_false]
      exact (eq_div_iff (pow_ne_zero 2 hne)).mpr (by nlinarith [basisU_factor n hr s])
    · simp only [ite_true, pow_one]
      exact (eq_div_iff hne).mpr (by nlinarith [basisV_factor n hr s])
  rw [hfin]
  simp only [he 0 (by omega) (by norm_num [residues]), Nat.cast_zero, sub_zero,
    Bool.false_eq_true, ite_false, ite_true, pow_one,
    headRational, Fintype.sum_option, headC, headD, headNodeNat]
  simp_rw [he _ (shortNode_le _) (shortNode _).prop.2 false,
    he _ (shortNode_le _) (shortNode _).prop.2 true]
  simp only [ite_true, Bool.false_eq_true, ite_false, pow_one,
    Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  ring_nf

lemma direct_two_rat_cap : directRational 2 < 77 := by
  norm_num [directRational, piUpper, densityCap, densityNum, densityDen, Fin.sum_univ_succ]

lemma tail_second_rat_cap6 : (6 : ℝ) / 10 ^ 5 * 77 + (23 : ℝ) / 10 * transformRational 2 41 +
    (17 : ℝ) / 1000 * atomicRational 2 41 < 7 / 1000 := by
  norm_num [transformRational, atomicRational, pieceIntCap, atomIntCap, massRational,
    piUpper, densityCap, densityNum, densityDen, lambdaCap, pieceBase, atomMass, atomBase,
    slopeCap, zCap, Fin.sum_univ_succ]

lemma cand_head_lower {x1 x2 : X}
    (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (a : Bool) {s : ℝ} (hs : (83 : ℝ) / 2 ≤ s) :
    (11 : ℝ) / 1000 < (if a then 1 else -1) * headRational (candData x1 x2 a) s := by
  have hdiff : |headRational (approxData a) s - headRational (candData x1 x2 a) s| ≤
      ‖(approxData a).x - (candData x1 x2 a).x‖ * (2 / 3) := by
    have hsub : headRational (approxData a) s - headRational (candData x1 x2 a) s =
        ∑ i : Fin 21, (((approxData a).x - (candData x1 x2 a).x) (shortNode i, false) / (s - (shortNode i).val) ^ 2 +
          ((approxData a).x - (candData x1 x2 a).x) (shortNode i, true) / (s - (shortNode i).val)) := by
      have hfix : (approxData a).C = (candData x1 x2 a).C ∧ (approxData a).c₀ = (candData x1 x2 a).c₀ ∧
          (approxData a).d₀ = (candData x1 x2 a).d₀ := by cases a <;> simp [approxData, candData, fixed₁, fixed₂]
      simp only [headRational, Fintype.sum_option, headC, headD, headNodeNat, Nat.cast_zero, sub_zero,
        hfix.1, hfix.2.1, hfix.2.2, lp.coeFn_sub, Pi.sub_apply, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsub]
    calc _ ≤ ∑ i : Fin 21, |((approxData a).x - (candData x1 x2 a).x) (shortNode i, false) / (s - (shortNode i).val) ^ 2 +
              ((approxData a).x - (candData x1 x2 a).x) (shortNode i, true) / (s - (shortNode i).val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 21, (|((approxData a).x - (candData x1 x2 a).x) (shortNode i, false)| +
              |((approxData a).x - (candData x1 x2 a).x) (shortNode i, true)|) * (2 / 3) := by
        apply Finset.sum_le_sum; intro i _
        have hn : ((shortNode i).val : ℝ) ≤ 40 := by exact_mod_cast shortNode_le i
        have ht : (3 : ℝ) / 2 ≤ s - (shortNode i).val := by linarith
        have hp : 0 < s - (shortNode i).val := by linarith
        have ht2 : (3 : ℝ) / 2 ≤ (s - (shortNode i).val) ^ 2 := by nlinarith
        have hu := div_le_div_of_nonneg_left (abs_nonneg (((approxData a).x - (candData x1 x2 a).x) (shortNode i, false))) (by norm_num : (0 : ℝ) < 3 / 2) ht2
        have hv := div_le_div_of_nonneg_left (abs_nonneg (((approxData a).x - (candData x1 x2 a).x) (shortNode i, true))) (by norm_num : (0 : ℝ) < 3 / 2) ht
        have habs := abs_add_le (((approxData a).x - (candData x1 x2 a).x) (shortNode i, false) / (s - (shortNode i).val) ^ 2)
          (((approxData a).x - (candData x1 x2 a).x) (shortNode i, true) / (s - (shortNode i).val))
        rw [abs_div, abs_div, abs_pow, abs_of_pos hp] at habs; nlinarith
      _ = (∑ i : Fin 21, (|((approxData a).x - (candData x1 x2 a).x) (shortNode i, false)| +
              |((approxData a).x - (candData x1 x2 a).x) (shortNode i, true)|)) * (2 / 3) := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖(approxData a).x - (candData x1 x2 a).x‖ * (2 / 3) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        rw [X_norm]
        simpa only [tsum_fintype, Function.comp_apply] using
          tsum_comp_le_tsum_of_inj (X_summable_pairs _) (fun n => add_nonneg (abs_nonneg _) (abs_nonneg _)) shortNode_inj
  have hnorm_lt : ‖(approxData a).x - (candData x1 x2 a).x‖ < 6 / 10 ^ 5 := by
    rw [norm_sub_rev]
    cases a <;> simpa [approxData, candData, fixed₁, fixed₂]
  have hh := approx_head_lower a hs
  have he := abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_right hnorm_lt.le (by norm_num)))
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢ <;> linarith

lemma cand_sign_tail {x1 x2 : X}
    (h1 : ‖x1 - approxList false‖ < 6 / 10 ^ 5) (h2 : ‖x2 - approxList true‖ < 6 / 10 ^ 5)
    (hjet0 : ∀ n : Node, ∀ a : Bool, candJet x1 x2 a 0 n.val = 0)
    (hjet1 : ∀ n : Node, 40 < n.val → ∀ a : Bool, candJet x1 x2 a 1 n.val = 0)
    (a : Bool) {s : ℝ} (hs : (83 : ℝ) / 2 ≤ s) :
    0 ≤ (if a then 1 else -1) * candJet x1 x2 a 0 s := by
  obtain ⟨n, hn, hm, hP⟩ := tail_barrier_node hs
  have hR := cand_head_lower h1 h2 a hs
  have hsecond : ∀ {t : ℝ}, (83 : ℝ) / 2 ≤ t → |tailErrorJet x1 x2 a 2 t| < 7 / 1000 := by
    intro t ht
    have ht41 : (41 : ℝ) ≤ t := by linarith
    have h0 : 0 ≤ t := by linarith
    have hD := direct_positive_bound (tailList (candData x1 x2 a).x 40) 2 t
    change |cardinalSeries (tailData x1 x2 a) 2 t| ≤ ‖tailList (candData x1 x2 a).x 40‖ * directEnvelope 2 at hD
    have htn : ‖tailList (candData x1 x2 a).x 40‖ < 6 / 10 ^ 5 := by
      have hle := tailList_norm_le_sub (candData x1 x2 a).x a
      cases a <;> simp only [candData, fixed₁, fixed₂, Bool.false_eq_true, ite_false, ite_true] at hle ⊢ <;> linarith
    have hdr : directEnvelope 2 < 77 := (directEnvelope_le_rat 2).trans_lt direct_two_rat_cap
    have hDn := mul_le_mul htn.le hdr.le (directEnvelope_nonneg 2) (by norm_num : (0 : ℝ) ≤ 6 / 10 ^ 5)
    have hK := sharp_moment_bound (candData x1 x2 (!a)) 2 h0
    change |K (candData x1 x2 (!a)) 2 t| ≤
      (|(candData x1 x2 (!a)).c₀| + |(candData x1 x2 (!a)).d₀| + ‖(candData x1 x2 (!a)).x‖) * transformEnvelope 2 t +
      |(candData x1 x2 (!a)).C| * atomicEnvelope 2 t at hK
    have hmass : |(candData x1 x2 (!a)).c₀| + |(candData x1 x2 (!a)).d₀| + ‖(candData x1 x2 (!a)).x‖ < 23 / 10 := by
      have ha := approxList_norm_lt (!a)
      have htri : ‖(candData x1 x2 (!a)).x‖ ≤ ‖(candData x1 x2 (!a)).x - approxList (!a)‖ + ‖approxList (!a)‖ := by
        simpa using norm_add_le ((candData x1 x2 (!a)).x - approxList (!a)) (approxList (!a))
      have hcl : ‖(candData x1 x2 (!a)).x - approxList (!a)‖ < 6 / 10 ^ 5 := by
        cases a <;> simpa [candData, fixed₁, fixed₂]
      have hfix : (candData x1 x2 (!a)).c₀ = (approxData (!a)).c₀ ∧ (candData x1 x2 (!a)).d₀ = (approxData (!a)).d₀ := by
        cases a <;> simp [candData, approxData, fixed₁, fixed₂]
      rw [hfix.1, hfix.2]; linarith
    have hCbd : |(candData x1 x2 (!a)).C| ≤ 17 / 1000 := by
      cases a <;> norm_num [candData, fixed₁, fixed₂]
    have htr := (transformEnvelope_antitone 2 (by norm_num : (0 : ℝ) ≤ 41) ht41).trans (transformEnvelope_le_rat 2 41)
    have hAt := (atomicEnvelope_antitone 2 ht41).trans (atomicEnvelope_le_rat 2 41)
    have htr' := mul_le_mul hmass.le htr (transformEnvelope_nonneg 2 h0) (by norm_num : (0 : ℝ) ≤ 23 / 10)
    have hAt' := mul_le_mul hCbd hAt (atomicEnvelope_nonneg 2 t) (by norm_num : (0 : ℝ) ≤ 17 / 1000)
    have habs := abs_add_le (cardinalSeries (tailData x1 x2 a) 2 t) (K (candData x1 x2 (!a)) 2 t)
    change |tailErrorJet x1 x2 a 2 t| ≤ _ at habs
    linarith [tail_second_rat_cap6]
  have hhd_jets : cardinalSeries (headData x1 x2 a) 0 n.val = 0 ∧ cardinalSeries (headData x1 x2 a) 1 n.val = 0 := by
    have hh := cardinal_jets (headData x1 x2 a) n
    rw [headData_zero x1 x2 a n hn false, headData_zero x1 x2 a n hn true] at hh
    simp only [mul_zero, add_zero] at hh
    rw [cardinal_eq_cardinalSeries] at hh
    rw [(cardinal_hasDerivAt (headData x1 x2 a) n.val).deriv] at hh
    exact hh
  have hte_jets : tailErrorJet x1 x2 a 0 n.val = 0 ∧ tailErrorJet x1 x2 a 1 n.val = 0 := by
    have hv := hjet0 n a; have hd := hjet1 n hn a
    rw [candJet_split, hhd_jets.1, zero_add] at hv
    rw [candJet_split, hhd_jets.2, zero_add] at hd
    exact ⟨hv, hd⟩
  have he_abs : |tailErrorJet x1 x2 a 0 s| ≤ (7 : ℝ) / 2000 * (s - n.val) ^ 2 := by
    have hh := jetTaylor_error (tailErrorJet_deriv x1 x2 a) 1 (n.val : ℝ) (s - n.val) ((7 : ℝ) / 1000)
      (fun t ht => (hsecond (by
        have hlow : (83 : ℝ) / 2 ≤ min (n.val : ℝ) (n.val + (s - n.val)) := by apply le_min hm; simpa using hs
        exact hlow.trans ht.1)).le)
    simp only [jetTaylor, Finset.sum_range_succ, Finset.sum_range_zero, hte_jets.1, hte_jets.2,
      zero_div, zero_mul, zero_add, sub_zero, Nat.reduceAdd, Nat.factorial, Nat.cast_one, sq_abs] at hh
    have heq : (n.val : ℝ) + (s - n.val) = s := by ring
    rw [heq] at hh; convert hh using 1; ring
  have he := abs_le.mp he_abs
  have hp : 0 ≤ P s := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 25) (sq_nonneg _)).trans hP
  have hh := mul_le_mul_of_nonneg_left hR.le hp
  rw [candJet_split, head_rational_factor x1 x2 a hs]
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢ <;>
    nlinarith [sq_nonneg (s - (n.val : ℝ))]

-- Bridge helpers to OMA.R_mo_454107_R2_H2_R1_H1_R1.H2
lemma memℓp_of_summable_pair (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) :
    Memℓp (fun ni : Node × Bool => if ni.2 then (x ni.1.val).2 else (x ni.1.val).1) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hnode : Summable (fun n : Node => |(x n.val).1| + |(x n.val).2|) := hx.comp_injective Subtype.val_injective
  have h1 : Summable (fun n : Node => |(x n.val).1|) :=
    hnode.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  have h2 : Summable (fun n : Node => |(x n.val).2|) :=
    hnode.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_bool, Bool.false_eq_true, ite_false, ite_true]; exact h1.add h2

noncomputable def mkX (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) : X :=
  ⟨fun ni => if ni.2 then (x ni.1.val).2 else (x ni.1.val).1, memℓp_of_summable_pair x hx⟩

lemma mkX_false (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (n : Node) : (mkX x hx) (n, false) = (x n.1).1 := rfl
lemma mkX_true (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (n : Node) : (mkX x hx) (n, true) = (x n.1).2 := rfl

lemma Pcoeff_eq_Pc :
    Pcoeff = (fun | 0 => (5 : ℂ) | 1 => -1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 2 => 1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 3 => -2 | 4 => -1 / 2 + Complex.I * ↑(Real.sqrt 3 / 2) | 5 => -1 - 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 6 => 1 | _ => 0) := by
  funext k; rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> (simp [Pcoeff, b]; try ring)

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
  rw [hcs, Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pmoment, pow_zero, mul_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 1; congr 1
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

end OAI.SharpPlanar.TailFast

theorem OMA.solution : OMA.R_mo_454107_R2_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_mo_454107_R2_H2_R1_H1_R1.H2]
  intro x y hx hy hax hay hjets
  let x1 : OAI.SharpPlanar.X := OAI.SharpPlanar.TailFast.mkX x hx
  let x2 : OAI.SharpPlanar.X := OAI.SharpPlanar.TailFast.mkX y hy
  have h1 : ‖x1 - OAI.SharpPlanar.TailFast.approxList false‖ < 6 / 10 ^ 5 := by
    rw [OAI.SharpPlanar.X_norm]
    convert hax using 1
    apply tsum_congr; intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, x1, OAI.SharpPlanar.TailFast.mkX_false,
      OAI.SharpPlanar.TailFast.mkX_true, OAI.SharpPlanar.TailFast.approxList,
      OAI.SharpPlanar.TailFast.approxCInt, OAI.SharpPlanar.TailFast.approxDInt,
      Bool.false_eq_true, ite_false]
    rfl
  have h2 : ‖x2 - OAI.SharpPlanar.TailFast.approxList true‖ < 6 / 10 ^ 5 := by
    rw [OAI.SharpPlanar.X_norm]
    convert hay using 1
    apply tsum_congr; intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, x2, OAI.SharpPlanar.TailFast.mkX_false,
      OAI.SharpPlanar.TailFast.mkX_true, OAI.SharpPlanar.TailFast.approxList,
      OAI.SharpPlanar.TailFast.approxCInt, OAI.SharpPlanar.TailFast.approxDInt, ite_true]
    rfl
  have hkm : ∀ s t : ℝ,
      (Complex.I / ((↑(Real.sqrt 3 / 2) : ℂ) * ((t : ℂ) + Complex.I * (2 / 5 : ℂ)))) *
        Complex.exp (Complex.I * ↑Real.pi * (-(4 / 3 : ℂ) / ((t : ℂ) + Complex.I * (2 / 5 : ℂ)) - Complex.I * (2 / 5 : ℂ)) * ↑s) =
      OAI.SharpPlanar.lambda t * Complex.exp (Complex.I * ↑Real.pi * OAI.SharpPlanar.z t * ↑s) := by
    intro s t; simp only [OAI.SharpPlanar.lambda, OAI.SharpPlanar.z, OAI.SharpPlanar.b, OAI.SharpPlanar.h, OAI.SharpPlanar.B]; push_cast; rfl
  have hG1 : ∀ s : ℝ, OAI.SharpPlanar.TailFast.candJet x1 x2 false 0 s =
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
    unfold OAI.SharpPlanar.TailFast.candJet OAI.SharpPlanar.TailFast.candData
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, OAI.SharpPlanar.fixed₁, OAI.SharpPlanar.fixed₂, x1, x2]
    rw [OAI.SharpPlanar.TailFast.cardinalSeries0_eq_F, OAI.SharpPlanar.TailFast.K_zero_eq_F]
    dsimp only [OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.TailFast.mkX_false, OAI.SharpPlanar.TailFast.mkX_true,
      OAI.SharpPlanar.TailFast.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  have hG2 : ∀ s : ℝ, OAI.SharpPlanar.TailFast.candJet x1 x2 true 0 s =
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
    unfold OAI.SharpPlanar.TailFast.candJet OAI.SharpPlanar.TailFast.candData
    simp only [Bool.false_eq_true, ite_false, Bool.not_true, ite_true, OAI.SharpPlanar.fixed₁, OAI.SharpPlanar.fixed₂, x1, x2]
    rw [OAI.SharpPlanar.TailFast.cardinalSeries0_eq_F, OAI.SharpPlanar.TailFast.K_zero_eq_F]
    dsimp only [OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.TailFast.mkX_false, OAI.SharpPlanar.TailFast.mkX_true,
      OAI.SharpPlanar.TailFast.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  dsimp only at hG1 hG2
  have hjet0 : ∀ n : OAI.SharpPlanar.Node, ∀ a : Bool, OAI.SharpPlanar.TailFast.candJet x1 x2 a 0 n.val = 0 := by
    intro n a; cases a
    · rw [hG1]; exact (hjets n.val n.prop.1 n.prop.2).1
    · rw [hG2]; exact (hjets n.val n.prop.1 n.prop.2).2.2.1
  have hjet1 : ∀ n : OAI.SharpPlanar.Node, 40 < n.val → ∀ a : Bool, OAI.SharpPlanar.TailFast.candJet x1 x2 a 1 n.val = 0 := by
    intro n hn a; cases a
    · rw [← (OAI.SharpPlanar.TailFast.candJet_deriv x1 x2 false 0 n.val).deriv, funext hG1]
      exact (hjets n.val n.prop.1 n.prop.2).2.1 (by omega)
    · rw [← (OAI.SharpPlanar.TailFast.candJet_deriv x1 x2 true 0 n.val).deriv, funext hG2]
      exact (hjets n.val n.prop.1 n.prop.2).2.2.2
  intro s hs
  refine ⟨?_, ?_⟩
  · have hh := OAI.SharpPlanar.TailFast.cand_sign_tail h1 h2 hjet0 hjet1 false hs
    have hle : OAI.SharpPlanar.TailFast.candJet x1 x2 false 0 s ≤ 0 := by simp at hh; linarith
    rw [hG1] at hle; exact hle
  · have hh := OAI.SharpPlanar.TailFast.cand_sign_tail h1 h2 hjet0 hjet1 true hs
    have hge : 0 ≤ OAI.SharpPlanar.TailFast.candJet x1 x2 true 0 s := by simpa using hh
    rw [hG2] at hge; exact hge

