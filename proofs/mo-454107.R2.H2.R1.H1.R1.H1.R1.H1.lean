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


lemma periodic_geometric_sum {f : ℕ → ℝ} {q : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ (a : Fin 12) (k : ℕ), f (k*12+a.val) ≤ q^k*f a.val) :
    Summable f ∧ (∑' n, f n) ≤ (∑ a : Fin 12, f a.val)/(1-q) := by
  let g : ℕ × Fin 12 → ℝ := fun p => q^p.1*f p.2.val
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).summable
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (pow_nonneg hq0 _) (hf _))).mpr
    constructor
    · intro k; exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simpa only [g,← Finset.mul_sum,tsum_fintype] using hgeom.mul_right (∑ a : Fin 12, f a.val)
  have hh : Summable (fun p : ℕ × Fin 12 => f (p.1*12+p.2.val)) :=
    Summable.of_nonneg_of_le (fun _ => hf _) (fun p => hb p.2 p.1) hg
  have heq : (fun p : ℕ × Fin 12 => f (p.1*12+p.2.val)) = f ∘ (Nat.divModEquiv 12).symm := rfl
  have hs : Summable f := ((Nat.divModEquiv 12).symm.summable_iff).mp (heq ▸ hh)
  refine ⟨hs,?_⟩
  calc
    (∑' n, f n) = ∑' p : ℕ × Fin 12, f (p.1*12+p.2.val) := by
      exact ((Nat.divModEquiv 12).symm.tsum_eq f).symm
    _ ≤ ∑' p : ℕ × Fin 12, g p := hh.tsum_le_tsum (fun p => hb p.2 p.1) hg
    _ = (∑ a : Fin 12, f a.val)/(1-q) := by
      rw [hg.tsum_prod]
      simp only [g,tsum_fintype,← Finset.mul_sum,tsum_mul_right]
      rw [tsum_geometric_of_lt_one hq0 hq1]
      rw [div_eq_mul_inv]
      ring

noncomputable def rowFactor (j : Fin 6) (n : ℕ) : ℝ :=
  (1+|D n|+Real.pi*zCap ⟨j.val,by omega⟩)/Q n*densityCap j
noncomputable def rowPiece (j : Fin 6) (n : ℕ) : ℝ :=
  if n%12 ∈ residues then rowFactor j n * pieceL j n else 0
noncomputable def rowTable (N : ℕ) : ℝ :=
  ∑ j : Fin 6, (∑ a : Fin 12, rowPiece j (N+1+a.val)) /
    (1-Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩))

lemma rowFactor_nonneg (j : Fin 6) (n : ℕ) : 0 ≤ rowFactor j n := by
  unfold rowFactor
  exact mul_nonneg (div_nonneg (by have hz := zCap_nonneg (⟨j.val,by omega⟩ : Fin 7); positivity) (Q_pos _).le) (densityCap_nonneg _)
lemma rowFactor_periodic (j : Fin 6) (n k : ℕ) : rowFactor j (n+12*k) = rowFactor j n := by
  have hmod : (n+12*k)%12 = n%12 := by omega
  unfold rowFactor Q D
  rw [hmod]
lemma rowPiece_nonneg (j : Fin 6) (n : ℕ) : 0 ≤ rowPiece j n := by
  unfold rowPiece
  split_ifs
  · exact mul_nonneg (rowFactor_nonneg _ _) (pieceL_nonneg _ (Nat.cast_nonneg _))
  · rfl
lemma rowPiece_period_bound (j : Fin 6) (n k : ℕ) :
    rowPiece j (n+12*k) ≤ (Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩))^k*rowPiece j n := by
  have hmod : (n+12*k)%12 = n%12 := by omega
  unfold rowPiece
  rw [hmod]
  split_ifs with hn
  · rw [rowFactor_periodic]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ rowFactor j n*((Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩))^k*pieceL j n) :=
        mul_le_mul_of_nonneg_left (pieceL_period_bound j (Nat.cast_nonneg _) k) (rowFactor_nonneg _ _)
      _ = _ := by ring
  · simp

lemma rowPiece_tail_sum (j : Fin 6) (N : ℕ) :
    Summable (fun n : ℕ => rowPiece j (N+1+n)) ∧
    (∑' n : ℕ, rowPiece j (N+1+n)) ≤
      (∑ a : Fin 12, rowPiece j (N+1+a.val)) /
        (1-Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩)) := by
  apply periodic_geometric_sum (fun _ => rowPiece_nonneg j _) (Real.exp_pos _).le
  · apply Real.exp_lt_one_iff.mpr
    have hg := dampingCap_pos (⟨j.val+1,by omega⟩ : Fin 7)
    nlinarith [Real.pi_pos,mul_pos Real.pi_pos hg]
  · intro a k
    convert rowPiece_period_bound j (N+1+a.val) k using 1
    congr 1
    omega

end SharpPlanar

namespace SharpPlanar
open IntegerBasis

lemma paired_jet_bound {q : ℝ} (hq : 0 < q) (d a b : ℝ) :
    |-a/q|+|(d*a-b)/q| ≤ ((1+|d|)*|a|+|b|)/q := by
  rw [abs_div,abs_div,abs_neg,abs_of_pos hq,← add_div]
  apply div_le_div_of_nonneg_right _ hq.le
  have hh := abs_sub (d*a) b
  rw [abs_mul] at hh
  nlinarith

lemma sharp_S_row (x : X) (n : Node) :
    |S x (n,false)|+|S x (n,true)| ≤ ‖x‖*(∑ j : Fin 6, rowPiece j n.val) := by
  have hs : (0:ℝ) ≤ n.val := Nat.cast_nonneg _
  have h0 := sharp_moment_bound (positiveData x) 0 hs
  have h1 := sharp_moment_bound (positiveData x) 1 hs
  simp only [positiveData,abs_zero,zero_add,zero_mul,add_zero,pow_zero,mul_one] at h0
  simp only [positiveData,abs_zero,zero_add,zero_mul,add_zero,pow_one] at h1
  have hq := Q_pos n.val
  rw [S_apply,S_apply]
  simp only [Scoords,Bool.false_eq_true,ite_false,ite_true]
  calc
    _ ≤ ((1+|D n.val|)*|K (positiveData x) 0 n.val|+|K (positiveData x) 1 n.val|)/Q n.val :=
      paired_jet_bound hq _ _ _
    _ ≤ ((1+|D n.val|)*(‖x‖*(∑ j : Fin 6, densityCap j*pieceL j n.val))+
      ‖x‖*(∑ j : Fin 6, densityCap j*pieceL j n.val*(Real.pi*zCap ⟨j.val,by omega⟩)))/Q n.val := by
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) h1) hq.le
    _ = _ := by
      simp only [rowPiece,n.prop.2,ite_true,rowFactor,div_eq_mul_inv]
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

noncomputable def rowTailNorm (x : X) (N : ℕ) : ℝ :=
  ∑' n : {n : Node // N<n.val}, (|x (n.val,false)|+|x (n.val,true)|)

lemma rowTailNorm_summable (x : X) (N : ℕ) :
    Summable (fun n : {n : Node // N<n.val} => |x (n.val,false)|+|x (n.val,true)|) := by
  exact (X_summable_pairs x).subtype _

lemma natural_row_tail_summable (N : ℕ) :
    Summable (fun k : ℕ => ∑ j : Fin 6, rowPiece j (N+1+k)) := by
  exact (hasSum_sum (fun j _ => (rowPiece_tail_sum j N).1.hasSum)).summable

lemma natural_row_tail_bound (N : ℕ) :
    (∑' k : ℕ, ∑ j : Fin 6, rowPiece j (N+1+k)) ≤ rowTable N := by
  rw [Summable.tsum_finsetSum (fun j _ => (rowPiece_tail_sum j N).1)]
  exact Finset.sum_le_sum (fun j _ => (rowPiece_tail_sum j N).2)


theorem sharp_S_tail (x : X) (N : ℕ) : rowTailNorm (S x) N ≤ rowTable N*‖x‖ := by
  let f : ℕ → ℝ := fun k => ∑ j : Fin 6, rowPiece j (N+1+k)
  let index : {n : Node // N<n.val} → ℕ := fun n => n.val.val-(N+1)
  have hi : Function.Injective index := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have ha := a.prop; have hb := b.prop
    dsimp only [index] at hab
    omega
  have he (n : {n : Node // N<n.val}) : N+1+index n=n.val.val := by
    have hn := n.prop
    dsimp only [index]
    omega
  have hf : Summable f := natural_row_tail_summable N
  have hfn : ∀ n, 0 ≤ f n := fun n => Finset.sum_nonneg (fun _ _ => rowPiece_nonneg _ _)
  have hfi : Summable (f ∘ index) := hf.comp_injective hi
  have hsum : (∑' n, f (index n)) ≤ rowTable N :=
    (tsum_comp_le_tsum_of_inj hf hfn hi).trans (natural_row_tail_bound N)
  calc
    rowTailNorm (S x) N ≤ ∑' n : {n : Node // N<n.val}, ‖x‖*f (index n) := by
      apply (rowTailNorm_summable (S x) N).tsum_le_tsum _ (hfi.mul_left ‖x‖)
      intro n
      simpa only [Function.comp_apply, f, he] using sharp_S_row x n.val
    _ = ‖x‖*(∑' n, f (index n)) := tsum_mul_left
    _ ≤ ‖x‖*rowTable N := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = rowTable N*‖x‖ := mul_comm _ _

end SharpPlanar

namespace SharpPlanar
open IntegerBasis

noncomputable def rowQLower (n : ℕ) : ℝ :=
  if n%12=0 ∨ n%12=4 then 32898/10000 else
  if n%12=1 ∨ n%12=3 then 17629/10000 else 24555/1000
noncomputable def rowDUpper (n : ℕ) : ℝ :=
  if n%12=0 ∨ n%12=4 then 21162/10000 else
  if n%12=1 ∨ n%12=3 then 8260/10000 else 2214/10000

lemma pi_fine : (314159/100000:ℝ) < Real.pi ∧ Real.pi < 31416/10000 := by
  constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
lemma b_fine : (86602/100000:ℝ) < b ∧ b < 86603/100000 := by
  constructor <;> nlinarith [b_pos,b_sq]

lemma rowQLower_bound (n : ℕ) (hn : n%12 ∈ residues) : 0 < rowQLower n ∧ rowQLower n < Q n := by
  have hp := pi_fine
  have hb := b_fine
  have hp2 : (314159/100000:ℝ)^2 < Real.pi^2 := by nlinarith [Real.pi_pos]
  have hsmall : (2*(314159/100000:ℝ)^2/3)*(2-2*(86603/100000)) < (2*Real.pi^2/3)*(2-2*b) := by
    gcongr; linarith
  have hlarge : (2*(314159/100000:ℝ)^2/3)*(2+2*(86602/100000)) < (2*Real.pi^2/3)*(2+2*b) := by
    gcongr; linarith
  rw [← Q_mod]
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with hn | hn | hn | hn | hn | hn <;>
    simp [rowQLower,hn,Q_0,Q_1,Q_3,Q_4,Q_7,Q_9] <;> nlinarith

lemma rowDUpper_bound (n : ℕ) (hn : n%12 ∈ residues) : |D n| < rowDUpper n := by
  have hp := pi_fine
  have hb := b_fine
  have hpb : Real.pi*b < (31416/10000:ℝ)*(86603/100000) := by gcongr <;> linarith
  have hpb0 : (314159/100000:ℝ)*(86602/100000) < Real.pi*b := by gcongr <;> linarith
  have hpbpos : 0 < Real.pi*b := mul_pos Real.pi_pos b_pos
  rw [← D_mod]
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with hn | hn | hn | hn | hn | hn <;>
    norm_num [rowDUpper,hn]
  all_goals first | rw [D_0] | rw [D_1] | rw [D_3] | rw [D_4] | rw [D_7] | rw [D_9]
  all_goals apply abs_lt.mpr; constructor <;> nlinarith

end SharpPlanar

namespace SharpPlanar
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

noncomputable def factorRational (j : Fin 6) (n : ℕ) : ℝ :=
  (1+rowDUpper n+(31416/10000:ℝ)*zCap ⟨j.val,by omega⟩)/rowQLower n*densityCap j
noncomputable def pieceRational (j : Fin 6) (n : ℕ) : ℝ :=
  if n%12 ∈ residues then factorRational j n *
    (lambdaCap ⟨j.val,by omega⟩*pieceBase j^n*massRational j n) else 0
noncomputable def tableRational (N : ℕ) : ℝ :=
  ∑ j : Fin 6, (∑ a : Fin 12, pieceRational j (N+1+a.val))/(1-pieceBase j^12)
lemma factorRational_nonneg (j : Fin 6) (n : ℕ) : 0 ≤ factorRational j n := by
  have hq : 0 ≤ rowQLower n := by unfold rowQLower; split_ifs <;> norm_num
  have hd : 0 ≤ rowDUpper n := by unfold rowDUpper; split_ifs <;> norm_num
  have hz := zCap_nonneg ⟨j.val,by omega⟩
  unfold factorRational
  exact mul_nonneg (div_nonneg (by positivity) hq) (densityCap_nonneg j)
lemma rowFactor_le (j : Fin 6) (n : ℕ) (hn : n%12 ∈ residues) :
    rowFactor j n ≤ factorRational j n := by
  unfold rowFactor factorRational
  have hq := rowQLower_bound n hn
  have hd := rowDUpper_bound n hn
  have hz := zCap_nonneg ⟨j.val,by omega⟩
  apply mul_le_mul_of_nonneg_right _ (densityCap_nonneg j)
  have hd0 : 0 ≤ rowDUpper n := (abs_nonneg (D n)).trans hd.le
  apply div_le_div₀ (by positivity)
  · exact add_le_add (add_le_add le_rfl hd.le) (mul_le_mul_of_nonneg_right pi_fine.2.le hz)
  · exact hq.1
  · exact hq.2.le
lemma rowPiece_le (j : Fin 6) (n : ℕ) : rowPiece j n ≤ pieceRational j n := by
  unfold rowPiece pieceRational
  split_ifs with hn
  · unfold pieceL
    apply mul_le_mul (rowFactor_le j n hn)
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (decay_pieceBase j n) (lambdaCap_nonneg _)
      · exact pieceMass_le j n
      · exact pieceMass_nonneg j (Nat.cast_nonneg n)
      · exact mul_nonneg (lambdaCap_nonneg _) (pow_nonneg (pieceBase_pos j).le _)
    · exact pieceL_nonneg j (Nat.cast_nonneg n)
    · exact factorRational_nonneg j n
  · rfl
lemma rowTable_le (N : ℕ) : rowTable N ≤ tableRational N := by
  unfold rowTable tableRational
  apply Finset.sum_le_sum
  intro j _
  have hd : 0 < 1-pieceBase j^12 := sub_pos.mpr (pow_lt_one₀ (pieceBase_pos j).le (pieceBase_lt_one j) (by norm_num))
  apply div_le_div₀
  · exact Finset.sum_nonneg (fun a _ => (rowPiece_nonneg j _).trans (rowPiece_le j _))
  · exact Finset.sum_le_sum (fun a _ => rowPiece_le j _)
  · exact hd
  · have he := decay_pieceBase j 12
    have heq : Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*(12:ℕ)) = Real.exp (-12*Real.pi*dampingCap ⟨j.val+1,by omega⟩) := by congr 1; push_cast; ring
    rw [heq] at he
    exact sub_le_sub_left he 1


private def pBaseNum : Fin 6 → ℕ := ![469, 7279, 59165, 219974, 494744, 828986]
private def powUp14 (num : ℕ) : ℕ → ℕ
  | 0 => 10 ^ 14
  | n + 1 => (powUp14 num n * num + 999999) / 1000000
private lemma pieceBase_pow_le_up14 (j : Fin 6) (n : ℕ) :
    pieceBase j ^ n ≤ (powUp14 (pBaseNum j) n : ℝ) / (10 : ℝ) ^ 14 := by
  have hpb : pieceBase j = (pBaseNum j : ℝ) / 1000000 := by
    fin_cases j <;> norm_num [pieceBase, pBaseNum]
  induction n with
  | zero => norm_num [powUp14]
  | succ n ih =>
    have hstep : pieceBase j ^ (n + 1) = pieceBase j ^ n * ((pBaseNum j : ℝ) / 1000000) := by
      rw [pow_succ]; exact congrArg (pieceBase j ^ n * ·) hpb
    rw [hstep]
    have hmul : pieceBase j ^ n * ((pBaseNum j : ℝ) / 1000000) ≤
        ((powUp14 (pBaseNum j) n : ℝ) / (10 : ℝ) ^ 14) * ((pBaseNum j : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have hceil : powUp14 (pBaseNum j) n * pBaseNum j ≤
        ((powUp14 (pBaseNum j) n * pBaseNum j + 999999) / 1000000) * 1000000 := by omega
    have hceilR : ((powUp14 (pBaseNum j) n * pBaseNum j : ℕ) : ℝ) ≤
        (((powUp14 (pBaseNum j) n * pBaseNum j + 999999) / 1000000 * 1000000 : ℕ) : ℝ) := by
      exact_mod_cast hceil
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hceilR
    change (powUp14 (pBaseNum j) n : ℝ) * (pBaseNum j : ℝ) ≤ (powUp14 (pBaseNum j) (n + 1) : ℝ) * 1000000 at hceilR
    linarith
private def pb12Up : Fin 6 → ℕ := ![1, 1, 1, 1283679, 21506336273, 10533346103854]
private lemma pb12Up_eq (j : Fin 6) : powUp14 (pBaseNum j) 12 = pb12Up j := by
  revert j; decide +kernel
private def coeffUpNat (j : Fin 6) (b : Fin 3) : ℕ :=
  match j.val, b.val with
  | 0, 0 => 6061179 | 0, 1 => 10127730 | 0, _ => 687303
  | 1, 0 => 4525829 | 1, 1 => 7509585  | 1, _ => 507646
  | 2, 0 => 2417411 | 2, 1 => 3943058  | 2, _ => 263974
  | 3, 0 => 1227842 | 3, 1 => 1961241  | 3, _ => 129701
  | 4, 0 => 684962  | 4, 1 => 1071550  | 4, _ => 69978
  | _, 0 => 193838  | _, 1 => 297471   | _, _ => 19195
private def resBucket (n : ℕ) : Fin 3 :=
  if n % 12 = 0 ∨ n % 12 = 4 then 0 else if n % 12 = 1 ∨ n % 12 = 3 then 1 else 2
private def slopeNumNat : Fin 6 → ℕ := ![0, 4800, 3170, 1946, 1217, 792]
private def massUp6 (j : Fin 6) (n : ℕ) : ℕ :=
  let d := 314159 * slopeNumNat j * n
  if d = 0 then 166667 else min 166667 ((10 ^ 14 + d - 1) / d)
private lemma massRational_le_up6 (j : Fin 6) (n : ℕ) :
    massRational j n ≤ (massUp6 j n : ℝ) / 10 ^ 6 := by
  have hs : slopeCap j = (slopeNumNat j : ℝ) / 1000 := by
    fin_cases j <;> norm_num [slopeCap, slopeNumNat]
  unfold massRational massUp6
  dsimp only
  by_cases hd : 314159 * slopeNumNat j * n = 0
  · have h0 : slopeNumNat j * n = 0 := by
      rw [mul_assoc] at hd; exact (Nat.mul_eq_zero.mp hd).resolve_left (by norm_num)
    have hsn : slopeCap j * (n : ℝ) = 0 := by
      rw [hs]
      have hR : ((slopeNumNat j * n : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at hR; linarith
    simp only [hd, ite_true, hsn]; norm_num
  · have hsn : slopeCap j * (n : ℝ) ≠ 0 := by
      rw [hs]; intro h0
      have h1 : (slopeNumNat j : ℝ) * (n : ℝ) = 0 := by linarith
      have h2 : slopeNumNat j * n = 0 := by exact_mod_cast h1
      exact hd (by rw [mul_assoc, h2, mul_zero])
    rw [if_neg hsn, if_neg hd, hs, Nat.cast_min]
    have hd0 : 0 < 314159 * slopeNumNat j * n := Nat.pos_of_ne_zero hd
    have hdpos : (0 : ℝ) < (314159 * slopeNumNat j * n : ℕ) := by exact_mod_cast hd0
    have hceil : 10 ^ 14 ≤ ((10 ^ 14 + 314159 * slopeNumNat j * n - 1) / (314159 * slopeNumNat j * n)) * (314159 * slopeNumNat j * n) := by
      have hdm := Nat.div_add_mod (10 ^ 14 + 314159 * slopeNumNat j * n - 1) (314159 * slopeNumNat j * n)
      have hml := Nat.mod_lt (10 ^ 14 + 314159 * slopeNumNat j * n - 1) hd0
      rw [mul_comm] at hdm; omega
    have hceilR : ((10 ^ 14 : ℕ) : ℝ) ≤ (((10 ^ 14 + 314159 * slopeNumNat j * n - 1) / (314159 * slopeNumNat j * n) * (314159 * slopeNumNat j * n) : ℕ) : ℝ) := by
      exact_mod_cast hceil
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 6)]
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left ((1 : ℝ) / 6) _) (by positivity)).trans (by norm_num)
    · refine (mul_le_mul_of_nonneg_right (min_le_right ((1 : ℝ) / 6) _) (by positivity)).trans ?_
      rw [one_div_mul_eq_div, div_le_iff₀ (by push_cast at hdpos ⊢; linarith)]
      push_cast at hceilR ⊢; linarith
private lemma facLam_div_le (j : Fin 6) (n : ℕ) :
    factorRational j n * lambdaCap ⟨j.val, by omega⟩ / (1 - pieceBase j ^ 12) ≤
      (coeffUpNat j (resBucket n) : ℝ) / 10 ^ 4 := by
  have hd_pos : 0 < 1 - (pb12Up j : ℝ) / (10 : ℝ) ^ 14 := by fin_cases j <;> norm_num [pb12Up]
  have hd_le : 1 - (pb12Up j : ℝ) / (10 : ℝ) ^ 14 ≤ 1 - pieceBase j ^ 12 := by
    rw [← pb12Up_eq j]; exact sub_le_sub_left (pieceBase_pow_le_up14 j 12) 1
  have hnum0 : 0 ≤ factorRational j n * lambdaCap ⟨j.val, by omega⟩ :=
    mul_nonneg (factorRational_nonneg j n) (lambdaCap_nonneg _)
  calc _ ≤ factorRational j n * lambdaCap ⟨j.val, by omega⟩ / (1 - (pb12Up j : ℝ) / (10 : ℝ) ^ 14) :=
        div_le_div_of_nonneg_left hnum0 hd_pos hd_le
    _ ≤ (coeffUpNat j (resBucket n) : ℝ) / 10 ^ 4 := by
        unfold factorRational rowDUpper rowQLower resBucket
        by_cases h04 : n % 12 = 0 ∨ n % 12 = 4
        · simp only [h04, ite_true]
          fin_cases j <;> norm_num [zCap, densityCap, densityNum, densityDen, lambdaCap, pb12Up, coeffUpNat]
        · by_cases h13 : n % 12 = 1 ∨ n % 12 = 3
          · simp only [h04, h13, ite_false, ite_true]
            fin_cases j <;> norm_num [zCap, densityCap, densityNum, densityDen, lambdaCap, pb12Up, coeffUpNat]
          · simp only [h04, h13, ite_false]
            fin_cases j <;> norm_num [zCap, densityCap, densityNum, densityDen, lambdaCap, pb12Up, coeffUpNat]
private def tableRatUpNat (N : ℕ) : ℕ :=
  ∑ j : Fin 6, ∑ a : Fin 12,
    let n := N + 1 + a.val
    if n % 12 ∈ residues then coeffUpNat j (resBucket n) * powUp14 (pBaseNum j) n * massUp6 j n else 0
private lemma tableRational_le_upNat (N : ℕ) :
    tableRational N ≤ (tableRatUpNat N : ℝ) / (10 : ℝ) ^ 24 := by
  unfold tableRational tableRatUpNat
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro a _
  unfold pieceRational
  split_ifs
  · have h1 := facLam_div_le j (N + 1 + a.val)
    have h2 := pieceBase_pow_le_up14 j (N + 1 + a.val)
    have h3 := massRational_le_up6 j (N + 1 + a.val)
    have hd : 0 < 1 - pieceBase j ^ 12 := sub_pos.mpr (pow_lt_one₀ (pieceBase_pos j).le (pieceBase_lt_one j) (by norm_num))
    have hrew : factorRational j (N + 1 + a.val) * (lambdaCap ⟨j.val, by omega⟩ * pieceBase j ^ (N + 1 + a.val) * massRational j (N + 1 + a.val)) / (1 - pieceBase j ^ 12) =
        (factorRational j (N + 1 + a.val) * lambdaCap ⟨j.val, by omega⟩ / (1 - pieceBase j ^ 12)) *
          (pieceBase j ^ (N + 1 + a.val) * massRational j (N + 1 + a.val)) := by ring
    rw [hrew]
    have hp0 : 0 ≤ pieceBase j ^ (N + 1 + a.val) := pow_nonneg (pieceBase_pos j).le _
    have hm0 : 0 ≤ massRational j (N + 1 + a.val) := massRational_nonneg j _
    have hf0 : 0 ≤ factorRational j (N + 1 + a.val) * lambdaCap ⟨j.val, by omega⟩ / (1 - pieceBase j ^ 12) :=
      div_nonneg (mul_nonneg (factorRational_nonneg j _) (lambdaCap_nonneg _)) hd.le
    calc _ ≤ ((coeffUpNat j (resBucket (N + 1 + a.val)) : ℝ) / 10 ^ 4) *
            (((powUp14 (pBaseNum j) (N + 1 + a.val) : ℝ) / (10 : ℝ) ^ 14) * ((massUp6 j (N + 1 + a.val) : ℝ) / 10 ^ 6)) :=
          mul_le_mul h1 (mul_le_mul h2 h3 hm0 (by positivity)) (mul_nonneg hp0 hm0) (by positivity)
      _ = _ := by push_cast; ring
  · simp
lemma tableRational_zero : tableRational 0 < 28 := by
  have h : tableRatUpNat 0 < 28 * 10 ^ 24 := by decide +kernel
  have hR : (tableRatUpNat 0 : ℝ) < 28 * (10 : ℝ) ^ 24 := by exact_mod_cast h
  have hle := tableRational_le_upNat 0
  linarith
lemma tableRational_four : tableRational 4 < 28 / 100 := by
  have h : tableRatUpNat 4 * 100 < 28 * 10 ^ 24 := by decide +kernel
  have hR : (tableRatUpNat 4 : ℝ) * 100 < 28 * (10 : ℝ) ^ 24 := by exact_mod_cast h
  have hle := tableRational_le_upNat 4
  linarith
lemma tableRational_sixteen : tableRational 16 < 15 / 1000 := by
  have h : tableRatUpNat 16 * 1000 < 15 * 10 ^ 24 := by decide +kernel
  have hR : (tableRatUpNat 16 : ℝ) * 1000 < 15 * (10 : ℝ) ^ 24 := by exact_mod_cast h
  have hle := tableRational_le_upNat 16
  linarith
lemma tableRational_hundred : tableRational 100 < 5 / 10 ^ 10 := by
  have h : tableRatUpNat 100 * 10 ^ 10 < 5 * 10 ^ 24 := by decide +kernel
  have hR : (tableRatUpNat 100 : ℝ) * (10 : ℝ) ^ 10 < 5 * (10 : ℝ) ^ 24 := by exact_mod_cast h
  have hle := tableRational_le_upNat 100
  linarith
theorem rowTable_bounds : rowTable 0 < 28 ∧ rowTable 4 < 28 / 100 ∧
    rowTable 16 < 15 / 1000 ∧ rowTable 100 < 5 / 10 ^ 10 :=
  ⟨(rowTable_le 0).trans_lt tableRational_zero, (rowTable_le 4).trans_lt tableRational_four,
    (rowTable_le 16).trans_lt tableRational_sixteen, (rowTable_le 100).trans_lt tableRational_hundred⟩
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
    have hEq : atomBase ⟨k + 1, hk⟩ = pieceBase ⟨k, hk6⟩ := by
      interval_cases k <;> rfl
    rw [hEq]
    exact pieceBase_contains ⟨k, hk6⟩
lemma decay_atomBase (j : Fin 7) (n : ℕ) :
    Real.exp (-Real.pi*dampingCap j*n) ≤ atomBase j^n := by
  have he : Real.exp (-Real.pi*dampingCap j)≤atomBase j :=
    (Real.exp_le_exp.mpr (by nlinarith [pi_fine,dampingCap_pos j])).trans (atomBase_contains j)
  rw [mul_comm _ (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he n
noncomputable def atomRowFactor (j : Fin 7) (n : ℕ) : ℝ := (1+|D n|+Real.pi*zCap j)/Q n
noncomputable def atomRow (j : Fin 7) (n : ℕ) : ℝ :=
  if n%12∈residues then atomRowFactor j n*atomL j n else 0
noncomputable def atomRowTable (N : ℕ) : ℝ :=
  ∑ j : Fin 7, (∑ a : Fin 12, atomRow j (N+1+a.val))/(1-Real.exp (-12*Real.pi*dampingCap j))
lemma atomRowFactor_nonneg (j : Fin 7) (n : ℕ) : 0≤atomRowFactor j n := by
  unfold atomRowFactor
  have hz := zCap_nonneg j
  exact div_nonneg (by positivity) (Q_pos n).le
lemma atomRow_nonneg (j : Fin 7) (n : ℕ) : 0≤atomRow j n := by
  unfold atomRow; split_ifs
  · exact mul_nonneg (atomRowFactor_nonneg _ _) (atomL_nonneg _ _)
  · rfl
lemma atomRow_period (j : Fin 7) (n k : ℕ) :
    atomRow j (n+12*k)=(Real.exp (-12*Real.pi*dampingCap j))^k*atomRow j n := by
  have hmod : (n+12*k)%12=n%12 := by omega
  have hfac : atomRowFactor j (n+12*k)=atomRowFactor j n := by simp [atomRowFactor,Q,D,hmod]
  unfold atomRow
  rw [hmod]
  split_ifs
  · rw [hfac]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [atomL_shift]
    have he : Real.exp (-Real.pi*dampingCap j*(12*(k:ℝ)))=(Real.exp (-12*Real.pi*dampingCap j))^k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [he]; ring
  · simp
lemma atomRow_tail_sum (j : Fin 7) (N : ℕ) :
    Summable (fun n : ℕ => atomRow j (N+1+n)) ∧
    (∑' n : ℕ, atomRow j (N+1+n)) ≤
      (∑ a : Fin 12,atomRow j (N+1+a.val))/(1-Real.exp (-12*Real.pi*dampingCap j)) := by
  apply periodic_geometric_sum (fun _ => atomRow_nonneg j _) (Real.exp_pos _).le
  · apply Real.exp_lt_one_iff.mpr
    nlinarith [Real.pi_pos,dampingCap_pos j,mul_pos Real.pi_pos (dampingCap_pos j)]
  · intro a k
    convert (atomRow_period j (N+1+a.val) k).le using 1 <;> (first | rfl | (congr 1; omega))
noncomputable def atomFactorRat (j : Fin 7) (n : ℕ) : ℝ := (1+rowDUpper n+(31416/10000:ℝ)*zCap j)/rowQLower n
noncomputable def atomRowRat (j : Fin 7) (n : ℕ) : ℝ :=
  if n%12∈residues then atomFactorRat j n*(atomMass j*lambdaCap j*atomBase j^n) else 0
noncomputable def atomTableRat (N : ℕ) : ℝ := ∑ j : Fin 7,(∑ a : Fin 12,atomRowRat j (N+1+a.val))/(1-atomBase j^12)
lemma atomFactorRat_nonneg (j : Fin 7) (n : ℕ) : 0≤atomFactorRat j n := by
  have hq : 0≤rowQLower n := by unfold rowQLower; split_ifs <;> norm_num
  have hd : 0≤rowDUpper n := by unfold rowDUpper; split_ifs <;> norm_num
  have hz := zCap_nonneg j
  unfold atomFactorRat
  positivity
lemma atomRowFactor_le (j : Fin 7) (n : ℕ) (hn : n%12∈residues) : atomRowFactor j n≤atomFactorRat j n := by
  unfold atomRowFactor atomFactorRat
  have hq := rowQLower_bound n hn
  have hd := rowDUpper_bound n hn
  have hz := zCap_nonneg j
  have hd0 := (abs_nonneg (D n)).trans hd.le
  apply div_le_div₀ (by positivity)
  · exact add_le_add (add_le_add le_rfl hd.le) (mul_le_mul_of_nonneg_right pi_fine.2.le hz)
  · exact hq.1
  · exact hq.2.le
lemma atomRow_le (j : Fin 7) (n : ℕ) : atomRow j n≤atomRowRat j n := by
  unfold atomRow atomRowRat
  split_ifs with hn
  · apply mul_le_mul (atomRowFactor_le j n hn)
    · exact mul_le_mul_of_nonneg_left (decay_atomBase j n) (by fin_cases j <;> norm_num [atomMass,lambdaCap])
    · exact atomL_nonneg j n
    · exact atomFactorRat_nonneg j n
  · rfl
lemma atomRowTable_le (N : ℕ) : atomRowTable N≤atomTableRat N := by
  unfold atomRowTable atomTableRat
  apply Finset.sum_le_sum
  intro j _
  have hd : 0<1-atomBase j^12 := sub_pos.mpr (pow_lt_one₀ (atomBase_pos j).le (atomBase_lt_one j) (by norm_num))
  apply div_le_div₀
  · exact Finset.sum_nonneg (fun a _ => (atomRow_nonneg j _).trans (atomRow_le j _))
  · exact Finset.sum_le_sum (fun a _ => atomRow_le j _)
  · exact hd
  · have he := decay_atomBase j 12
    have heq : Real.exp (-Real.pi*dampingCap j*(12:ℕ))=Real.exp (-12*Real.pi*dampingCap j) := by congr 1; push_cast; ring
    rw [heq] at he
    exact sub_le_sub_left he 1
lemma atomTableRat_hundred : atomTableRat 100<(32:ℝ)/10^9 := by
  norm_num [atomTableRat,atomRowRat,atomFactorRat,atomBase,atomMass,rowDUpper,rowQLower,lambdaCap,zCap,residues,Fin.sum_univ_succ]
lemma atomRowTable_hundred : atomRowTable 100<(32:ℝ)/10^9 :=
  (atomRowTable_le 100).trans_lt atomTableRat_hundred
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

/-!
# Tails of transformed contact data

Gaussian row estimates control the tails of the summable contact sequences.
-/

namespace SharpPlanar
open IntegerBasis
lemma sharp_data_row (p : CardinalData) (n : Node) :
    |transformedJets p (n,false)|+|transformedJets p (n,true)| ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6,rowPiece j n.val)+
      |p.C| *(∑ j : Fin 7,atomRow j n.val) := by
  have h0 := sharp_moment_bound p 0 (Nat.cast_nonneg n.val)
  have h1 := sharp_moment_bound p 1 (Nat.cast_nonneg n.val)
  simp only [pow_zero,mul_one] at h0
  simp only [pow_one] at h1
  have hq := Q_pos n.val
  unfold transformedJets
  simp only [Bool.false_eq_true,ite_false,ite_true]
  calc
    _ ≤ ((1+|D n.val|)*|K p 0 n.val|+|K p 1 n.val|)/Q n.val := paired_jet_bound hq _ _ _
    _ ≤ ((1+|D n.val|)*((|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6,densityCap j*pieceL j n.val)+
        |p.C| *(∑ j : Fin 7,atomL j n.val))+
      ((|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6,densityCap j*pieceL j n.val*(Real.pi*zCap ⟨j.val,by omega⟩))+
        |p.C| *(∑ j : Fin 7,atomL j n.val*(Real.pi*zCap j))))/Q n.val := by
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) h1) hq.le
    _ = _ := by
      have hr : (∑ j : Fin 6,rowPiece j n.val)=
          ((1+|D n.val|)*(∑ j : Fin 6,densityCap j*pieceL j n.val)+
            ∑ j : Fin 6,densityCap j*pieceL j n.val*(Real.pi*zCap ⟨j.val,by omega⟩))/Q n.val := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        simp only [rowPiece,n.prop.2,ite_true,rowFactor,div_eq_mul_inv]
        ring
      have ha : (∑ j : Fin 7,atomRow j n.val)=
          ((1+|D n.val|)*(∑ j : Fin 7,atomL j n.val)+
            ∑ j : Fin 7,atomL j n.val*(Real.pi*zCap j))/Q n.val := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        simp only [atomRow,n.prop.2,ite_true,atomRowFactor,div_eq_mul_inv]
        ring
      rw [hr,ha]
      ring
lemma atom_natural_tail_summable (N : ℕ) :
    Summable (fun k : ℕ => ∑ j : Fin 7,atomRow j (N+1+k)) :=
  (hasSum_sum (fun j _ => (atomRow_tail_sum j N).1.hasSum)).summable
lemma atom_natural_tail_bound (N : ℕ) :
    (∑' k : ℕ,∑ j : Fin 7,atomRow j (N+1+k))≤atomRowTable N := by
  rw [Summable.tsum_finsetSum (fun j _ => (atomRow_tail_sum j N).1)]
  exact Finset.sum_le_sum (fun j _ => (atomRow_tail_sum j N).2)
lemma sharp_data_tail (p : CardinalData) (N : ℕ) :
    rowTailNorm (transformedJetList p) N ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*rowTable N+|p.C| *atomRowTable N := by
  let f : ℕ → ℝ := fun k => (|p.c₀|+|p.d₀|+‖p.x‖)*(∑ j : Fin 6,rowPiece j (N+1+k))+
    |p.C| *(∑ j : Fin 7,atomRow j (N+1+k))
  let index : {n : Node // N<n.val} → ℕ := fun n => n.val.val-(N+1)
  have hi : Function.Injective index := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    have ha := a.prop; have hb := b.prop
    dsimp only [index] at hab
    omega
  have he (n : {n : Node // N<n.val}) : N+1+index n=n.val.val := by
    have hn := n.prop
    dsimp only [index]
    omega
  have hf : Summable f := ((natural_row_tail_summable N).mul_left _).add ((atom_natural_tail_summable N).mul_left _)
  have hfn : ∀ n,0≤f n := by
    intro n
    dsimp only [f]
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => rowPiece_nonneg _ _))
      (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => atomRow_nonneg _ _))
  have hfi : Summable (f ∘ index) := hf.comp_injective hi
  calc
    rowTailNorm (transformedJetList p) N ≤ ∑' n : {n : Node // N<n.val}, f (index n) := by
      apply (rowTailNorm_summable _ N).tsum_le_tsum _ hfi
      intro n
      change |transformedJets p (n.val,false)|+|transformedJets p (n.val,true)| ≤ f (index n)
      simpa only [f,he] using sharp_data_row p n.val
    _≤∑' k,f k := tsum_comp_le_tsum_of_inj hf hfn hi
    _=(|p.c₀|+|p.d₀|+‖p.x‖)*(∑' k,∑ j : Fin 6,rowPiece j (N+1+k))+
        |p.C| *(∑' k,∑ j : Fin 7,atomRow j (N+1+k)) := by
      rw [Summable.tsum_add ((natural_row_tail_summable N).mul_left _) ((atom_natural_tail_summable N).mul_left _)]
      simp only [tsum_mul_left]
    _≤_ := add_le_add (mul_le_mul_of_nonneg_left (natural_row_tail_bound N) (by positivity))
      (mul_le_mul_of_nonneg_left (atom_natural_tail_bound N) (abs_nonneg _))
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

namespace SharpPlanar
section Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def certifiedEquiv (A W : E →L[ℝ] E) (h : ‖1-W*A‖ < 1) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective A.toLinearMap (approximate_inverse_bijective A W h)).toContinuousLinearEquiv
lemma certifiedEquiv_apply (A W : E →L[ℝ] E) (h : ‖1-W*A‖ < 1) (x : E) :
    certifiedEquiv A W h x = A x := rfl

lemma certified_inverse_norm_le (A W : E →L[ℝ] E) {δ : ℝ}
    (hd : δ < 1) (h : ‖1-W*A‖ ≤ δ) :
    ‖(certifiedEquiv A W (h.trans_lt hd)).symm.toContinuousLinearMap‖ ≤ ‖W‖/(1-δ) := by
  have hd0 : 0 < 1-δ := sub_pos.mpr hd
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hd0.le)
  intro x
  have he : A ((certifiedEquiv A W (h.trans_lt hd)).symm x) = x :=
    (certifiedEquiv A W (h.trans_lt hd)).apply_symm_apply x
  calc
    ‖(certifiedEquiv A W (h.trans_lt hd)).symm x‖ ≤
        ‖W (A ((certifiedEquiv A W (h.trans_lt hd)).symm x))‖/(1-δ) :=
      approximate_inverse_estimate A W hd h _
    _ = ‖W x‖/(1-δ) := by rw [he]
    _ ≤ (‖W‖*‖x‖)/(1-δ) := div_le_div_of_nonneg_right (W.le_opNorm x) hd0.le
    _ = (‖W‖/(1-δ))*‖x‖ := by ring

lemma certified_inverse_comp_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A W : E →L[ℝ] E) (U : F →L[ℝ] E) {δ : ℝ}
    (hd : δ < 1) (h : ‖1-W*A‖ ≤ δ) :
    ‖((certifiedEquiv A W (h.trans_lt hd)).symm.toContinuousLinearMap).comp U‖ ≤
      ‖W.comp U‖/(1-δ) := by
  have hd0 : 0 < 1-δ := sub_pos.mpr hd
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hd0.le)
  intro x
  have he : A ((certifiedEquiv A W (h.trans_lt hd)).symm (U x)) = U x :=
    (certifiedEquiv A W (h.trans_lt hd)).apply_symm_apply _
  calc
    ‖(certifiedEquiv A W (h.trans_lt hd)).symm (U x)‖ ≤
        ‖W (A ((certifiedEquiv A W (h.trans_lt hd)).symm (U x)))‖/(1-δ) :=
      approximate_inverse_estimate A W hd h _
    _ = ‖W (U x)‖/(1-δ) := by rw [he]
    _ ≤ (‖W.comp U‖*‖x‖)/(1-δ) := div_le_div_of_nonneg_right ((W.comp U).le_opNorm x) hd0.le
    _ = (‖W.comp U‖/(1-δ))*‖x‖ := by ring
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

namespace SharpPlanar

section Neumann
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


theorem neumann_exists_unique (T : E →L[ℝ] E) (hT : ‖T‖ < 1) (r : E) :
    ∃! x : E, x - T x = r := by
  have hb : Function.Bijective (1 - T : E →L[ℝ] E) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one hT)
  obtain ⟨x, hx⟩ := hb.surjective r
  refine ⟨x, hx, ?_⟩
  intro y hy
  apply hb.injective
  exact hy.trans hx.symm


omit [CompleteSpace E] in
theorem neumann_norm_bound (T : E →L[ℝ] E) {a : ℝ}
    (ha : a < 1) (hT : ‖T‖ ≤ a) {x r : E} (hx : x - T x = r) :
    ‖x‖ ≤ ‖r‖ / (1 - a) := by
  have heq : x = r + T x := by rw [← hx]; abel
  have hi : ‖x‖ ≤ ‖r‖ + a * ‖x‖ := calc
    ‖x‖ = ‖r + T x‖ := congrArg norm heq
    _ ≤ ‖r‖ + ‖T x‖ := norm_add_le _ _
    _ ≤ ‖r‖ + ‖T‖ * ‖x‖ := add_le_add le_rfl (T.le_opNorm x)
    _ ≤ ‖r‖ + a * ‖x‖ := by gcongr
  apply (le_div_iff₀ (by linarith : 0 < 1-a)).mpr
  nlinarith
end Neumann

section Schur
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]


theorem schur_exists_unique
    (A V : E →L[ℝ] E) (U : F →L[ℝ] E) (L : E →L[ℝ] F) (D : F →L[ℝ] F)
    (hAV : A * V = 1) (hVA : V * A = 1)
    (hsmall : ‖D + L.comp (V.comp U)‖ < 1) (rE : E) (rF : F) :
    ∃! xy : E × F, A xy.1 - U xy.2 = rE ∧ xy.2 - L xy.1 - D xy.2 = rF := by
  let T : F →L[ℝ] F := D + L.comp (V.comp U)
  obtain ⟨y, hy, huy⟩ := neumann_exists_unique T hsmall (rF + L (V rE))
  have hAV' (x : E) : A (V x) = x := by
    simpa using congrArg (fun f : E →L[ℝ] E => f x) hAV
  have hVA' (x : E) : V (A x) = x := by
    simpa using congrArg (fun f : E →L[ℝ] E => f x) hVA
  refine ⟨(V (rE + U y), y), ⟨?_, ?_⟩, ?_⟩
  · simp [hAV']
  · dsimp [T] at hy
    simp only [add_apply, ContinuousLinearMap.comp_apply] at hy
    simp only [map_add]
    calc
      _ = (y - (D y + L (V (U y)))) - L (V rE) := by abel
      _ = rF := by rw [hy]; abel
  · rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    have hxv : x' = V (rE + U y') := by
      rw [← hx', sub_add_cancel, hVA']
    have hyv : y' = y := by
      apply huy
      dsimp [T]
      simp only [add_apply, ContinuousLinearMap.comp_apply]
      rw [hxv, map_add, map_add] at hy'
      calc
        _ = (y' - (L (V rE) + L (V (U y'))) - D y') + L (V rE) := by abel
        _ = rF + L (V rE) := by rw [hy']
    exact Prod.ext (by simpa [hyv] using hxv) hyv


omit [CompleteSpace F] in
theorem finite_schur_small
    (V : E →L[ℝ] E) (U : F →L[ℝ] E) (L : E →L[ℝ] F) (D : F →L[ℝ] F)
    (hD : ‖D‖ ≤ 28/100) (hL : ‖L‖ ≤ 11/100) (hVU : ‖V.comp U‖ ≤ 37/10) :
    ‖D + L.comp (V.comp U)‖ < 1 := by
  calc
    ‖D + L.comp (V.comp U)‖ ≤ ‖D‖ + ‖L.comp (V.comp U)‖ := norm_add_le _ _
    _ ≤ ‖D‖ + ‖L‖ * ‖V.comp U‖ := add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le L (V.comp U))
    _ ≤ 28/100 + (11/100) * (37/10) := by gcongr
    _ < 1 := by norm_num


omit [CompleteSpace F] in
theorem finite_schur_bound
    (V : E →L[ℝ] E) (U : F →L[ℝ] E) (L : E →L[ℝ] F) (D : F →L[ℝ] F)
    (hV : ‖V‖ ≤ 32) (hD : ‖D‖ ≤ 28/100) (hL : ‖L‖ ≤ 11/100)
    (hVU : ‖V.comp U‖ ≤ 37/10)
    {x rE : E} {y rF : F} (hx : x = V (rE + U y))
    (hy : y - L x - D y = rF) :
    ‖x‖ + ‖y‖ ≤ 90 * (‖rE‖ + ‖rF‖) := by
  have hxnorm : ‖x‖ ≤ 32 * ‖rE‖ + (37/10) * ‖y‖ := calc
    ‖x‖ = ‖V rE + (V.comp U) y‖ := by rw [hx]; simp
    _ ≤ ‖V rE‖ + ‖(V.comp U) y‖ := norm_add_le _ _
    _ ≤ ‖V‖ * ‖rE‖ + ‖V.comp U‖ * ‖y‖ := add_le_add (V.le_opNorm _) ((V.comp U).le_opNorm _)
    _ ≤ 32 * ‖rE‖ + (37/10) * ‖y‖ := by gcongr
  have hyrepr : y = rF + L x + D y := by rw [← hy]; abel
  have hynorm : ‖y‖ ≤ ‖rF‖ + (11/100) * ‖x‖ + (28/100) * ‖y‖ := calc
    ‖y‖ = ‖rF + L x + D y‖ := congrArg norm hyrepr
    _ ≤ ‖rF‖ + ‖L x‖ + ‖D y‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖rF‖ + ‖L‖ * ‖x‖ + ‖D‖ * ‖y‖ := by
      gcongr
      exacts [L.le_opNorm _, D.le_opNorm _]
    _ ≤ ‖rF‖ + (11/100) * ‖x‖ + (28/100) * ‖y‖ := by gcongr
  nlinarith [norm_nonneg rE, norm_nonneg rF]


omit [CompleteSpace F] in
theorem tail_schur_small
    (V : E →L[ℝ] E) (U : F →L[ℝ] E) (L : E →L[ℝ] F) (D : F →L[ℝ] F)
    (hV : ‖V‖ ≤ 90) (hU : ‖U‖ ≤ 28)
    (hL : ‖L‖ ≤ 1/2000000000) (hD : ‖D‖ ≤ 1/2000000000) :
    ‖D + L.comp (V.comp U)‖ < 1 := by
  calc
    ‖D + L.comp (V.comp U)‖ ≤ ‖D‖ + ‖L.comp (V.comp U)‖ := norm_add_le _ _
    _ ≤ ‖D‖ + ‖L‖ * ‖V.comp U‖ := add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le L (V.comp U))
    _ ≤ ‖D‖ + ‖L‖ * (‖V‖ * ‖U‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le V U
    _ ≤ 1/2000000000 + (1/2000000000) * (90 * 28) := by gcongr
    _ < 1 := by norm_num


omit [CompleteSpace F] in
theorem tail_schur_bound
    (V : E →L[ℝ] E) (U : F →L[ℝ] E) (L : E →L[ℝ] F) (D : F →L[ℝ] F)
    (hV : ‖V‖ ≤ 90) (hU : ‖U‖ ≤ 28)
    (hL : ‖L‖ ≤ 1/2000000000) (hD : ‖D‖ ≤ 1/2000000000)
    {x rE : E} {y rF : F} (hx : x = V (rE + U y))
    (hy : y - L x - D y = rF) :
    ‖x‖ + ‖y‖ ≤ 91 * ‖rE‖ + 2540 * ‖rF‖ := by
  have hxnorm : ‖x‖ ≤ 90 * ‖rE‖ + 2520 * ‖y‖ := calc
    ‖x‖ = ‖V rE + V (U y)‖ := by rw [hx]; simp
    _ ≤ ‖V rE‖ + ‖V (U y)‖ := norm_add_le _ _
    _ ≤ ‖V‖ * ‖rE‖ + ‖V‖ * (‖U‖ * ‖y‖) := by
      gcongr
      · exact V.le_opNorm _
      · exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _))
    _ ≤ 90 * ‖rE‖ + 2520 * ‖y‖ := by
      calc
        _ ≤ 90 * ‖rE‖ + 90 * (28 * ‖y‖) := by gcongr
        _ = _ := by ring
  have hyrepr : y = rF + L x + D y := by rw [← hy]; abel
  have hynorm : ‖y‖ ≤ ‖rF‖ + (1/2000000000) * ‖x‖ + (1/2000000000) * ‖y‖ := calc
    ‖y‖ = ‖rF + L x + D y‖ := congrArg norm hyrepr
    _ ≤ ‖rF‖ + ‖L x‖ + ‖D y‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖rF‖ + ‖L‖ * ‖x‖ + ‖D‖ * ‖y‖ := by
      gcongr
      exacts [L.le_opNorm _, D.le_opNorm _]
    _ ≤ ‖rF‖ + (1/2000000000) * ‖x‖ + (1/2000000000) * ‖y‖ := by gcongr
  nlinarith [norm_nonneg rE, norm_nonneg rF]
end Schur
end SharpPlanar

end OAI


namespace OAI

namespace SharpPlanar
section Lift
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


noncomputable def liftedInverse (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F) : E →L[ℝ] E :=
  1 + I.comp (V.comp (R.comp S))

lemma liftedInverse_apply (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F) (x : E) :
    liftedInverse I R S V x = x + I (V (R (S x))) := rfl

lemma liftedInverse_left (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hVA : ∀ y, V (y - R (S (I y))) = y) (x : E) :
    liftedInverse I R S V (x-I (R (S x))) = x := by
  rw [liftedInverse_apply,map_sub,map_sub,hVA]
  abel

lemma liftedInverse_right (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hAV : ∀ y, V y - R (S (I (V y))) = y) (x : E) :
    liftedInverse I R S V x - I (R (S (liftedInverse I R S V x))) = x := by
  rw [liftedInverse_apply,map_add,map_add,map_add]
  have h := congrArg I (hAV (R (S x)))
  rw [map_sub] at h
  calc
    _ = x + (I (V (R (S x))) - I (R (S (I (V (R (S x)))))) - I (R (S x))) := by abel
    _ = x := by rw [h]; simp

lemma liftedInverse_finite (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hVA : ∀ y, V (y - R (S (I y))) = y) (y : F) :
    liftedInverse I R S V (I y) = I (V y) := by
  rw [liftedInverse_apply]
  have h := congrArg I (hVA y)
  simp only [map_sub] at h
  calc
    _ = (I (V y) - I (V (R (S (I y))))) + I (V (R (S (I y)))) := by rw [h]
    _ = _ := by abel

lemma liftedInverse_norm (I : F →L[ℝ] E) (R : E →L[ℝ] F)
    (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hI : ‖I‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ 28) (hV : ‖V‖ ≤ 90) :
    ‖liftedInverse I R S V‖ ≤ 2521 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [liftedInverse_apply]
  calc
    ‖x + I (V (R (S x)))‖ ≤ ‖x‖ + ‖I (V (R (S x)))‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖I‖*(‖V‖*(‖R‖*(‖S‖*‖x‖))) := by
      gcongr
      exact (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)))
          (norm_nonneg _))) (norm_nonneg _))
    _ ≤ ‖x‖ + 1*(90*(1*(28*‖x‖))) := by gcongr
    _ = 2521*‖x‖ := by ring


theorem finiteLift_exists_unique [CompleteSpace E]
    (I : F →L[ℝ] E) (R : E →L[ℝ] F) (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hVA : ∀ y, V (y - R (S (I y))) = y)
    (hAV : ∀ y, V y - R (S (I (V y))) = y)
    (hI : ‖I‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ 28) (hV : ‖V‖ ≤ 90)
    (htail : ‖S-I.comp (R.comp S)‖ ≤ 1/2000000000) (r : E) :
    ∃! x : E, x-S x = r := by
  let B := liftedInverse I R S V
  let T := B.comp (S-I.comp (R.comp S))
  have hB : ‖B‖ ≤ 2521 := liftedInverse_norm I R S V hI hR hS hV
  have hT : ‖T‖ ≤ 2521/2000000000 := calc
    ‖T‖ ≤ ‖B‖*‖S-I.comp (R.comp S)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2521*(1/2000000000) := by gcongr
    _ = _ := by ring
  have hBinj : Function.Injective B := by
    intro x y he
    have hx := liftedInverse_right I R S V hAV x
    have hy := liftedInverse_right I R S V hAV y
    rw [show liftedInverse I R S V x = liftedInverse I R S V y from he] at hx
    exact hx.symm.trans hy
  have heq (x : E) : B (x-S x) = x-T x := by
    have hx := liftedInverse_left I R S V hVA x
    change B (x-I (R (S x))) = x at hx
    simp only [map_sub] at hx
    change B (x - S x) = x - B (S x - I (R (S x)))
    simp only [map_sub]
    calc
      _ = (B x - B (I (R (S x)))) - (B (S x) - B (I (R (S x)))) := by abel
      _ = _ := by rw [hx]
  obtain ⟨x,hx,hu⟩ := neumann_exists_unique T (hT.trans_lt (by norm_num)) (B r)
  refine ⟨x, hBinj (by rw [heq]; exact hx), ?_⟩
  intro y hy
  apply hu
  rw [← heq,hy]


theorem finiteLift_estimate
    (I : F →L[ℝ] E) (R : E →L[ℝ] F) (S : E →L[ℝ] E) (V : F →L[ℝ] F)
    (hVA : ∀ y, V (y - R (S (I y))) = y)
    (hI : ‖I‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ 28) (hV : ‖V‖ ≤ 90)
    (htail : ‖S-I.comp (R.comp S)‖ ≤ 1/2000000000)
    {x rt : E} {rf : F} (hx : x-S x = I rf+rt) :
    ‖x‖ ≤ 91*‖rf‖+2540*‖rt‖ := by
  let B := liftedInverse I R S V
  let T := B.comp (S-I.comp (R.comp S))
  have hB : ‖B‖ ≤ 2521 := liftedInverse_norm I R S V hI hR hS hV
  have hT : ‖T‖ ≤ 2521/2000000000 := calc
    ‖T‖ ≤ ‖B‖*‖S-I.comp (R.comp S)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2521*(1/2000000000) := by gcongr
    _ = _ := by ring
  have heq : x-T x = B (I rf+rt) := by
    rw [← hx]
    have hh := liftedInverse_left I R S V hVA x
    change B (x-I (R (S x))) = x at hh
    simp only [map_sub] at hh
    change x - B (S x-I (R (S x))) = B (x-S x)
    simp only [map_sub]
    calc
      _ = (B x-B (I (R (S x))))-(B (S x)-B (I (R (S x)))) := by rw [hh]
      _ = _ := by abel
  have hn : ‖B (I rf+rt)‖ ≤ 90*‖rf‖+2521*‖rt‖ := by
    rw [map_add]
    change ‖liftedInverse I R S V (I rf)+B rt‖ ≤ _
    rw [liftedInverse_finite I R S V hVA]
    calc
      _ ≤ ‖I (V rf)‖+‖B rt‖ := norm_add_le _ _
      _ ≤ ‖I‖*(‖V‖*‖rf‖)+‖B‖*‖rt‖ := by
        gcongr
        exacts [(I.le_opNorm _).trans (mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _)), B.le_opNorm _]
      _ ≤ 1*(90*‖rf‖)+2521*‖rt‖ := by gcongr
      _ = _ := by ring
  have hb := neumann_norm_bound T (by norm_num : (2521:ℝ)/2000000000 < 1) hT heq
  apply hb.trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-2521/2000000000)).mpr
  nlinarith [norm_nonneg rf,norm_nonneg rt]
end Lift
end SharpPlanar

end OAI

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

-- Disk bound for single basis column (n <= 100, m <= 16, ell <= 1)
lemma singleBasis_integrand_disk_bound (d : Bool) {j n m ell : ℕ} (hj : j < 6)
    (hn : n ≤ 100) (hm : m ≤ 16) (hell : ell ≤ 1) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexBasis d n j t * complexKernelMom ell m t‖ ≤ (10 : ℝ) ^ 30 := by
  rw [norm_mul]
  have h1 := (complexBasis_disk_bound_gen d hj ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 169 / 100) hn) (by norm_num))
  have h2 := (complexKernelMom_disk_bound hj hell ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 129 / 100) hm) (by norm_num))
  have h169 : ((169 : ℝ) / 100) ^ 100 ≤ (14 : ℝ) ^ 20 := by
    rw [show (100 : ℕ) = 5 * 20 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 20
  have h129 : ((129 : ℝ) / 100) ^ 16 ≤ (3 : ℝ) ^ 4 := by
    rw [show (16 : ℕ) = 4 * 4 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 4
  calc _ ≤ (250 * ((169 : ℝ) / 100) ^ 100) * (100 * ((129 : ℝ) / 100) ^ 16) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (250 * (14 : ℝ) ^ 20) * (100 * (3 : ℝ) ^ 4) := by gcongr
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

-- Helper: dot product of integer vector and RBall list (for Wplus * col / Wminus * col)
def intDotRBall (coeffs : List ℤ) (vals : List RBall) : RBall :=
  (List.zipWith (fun c v => v.scaleRat c 10000) coeffs vals).foldl RBall.add RBall.zero

lemma foldl_rball_add_contains : ∀ (bs : List RBall) (xs : List ℝ) (accB : RBall) (accX : ℝ),
    (hlen : bs.length = xs.length) → accB.Contains accX →
    (∀ i (hi : i < bs.length), (bs[i]).Contains (xs[i]'(by omega))) →
    (bs.foldl RBall.add accB).Contains (accX + xs.sum)
  | [], [], accB, accX, _, hacc, _ => by simpa using hacc
  | b :: bs, x :: xs, accB, accX, hlen, hacc, hall => by
    simp only [List.foldl_cons, List.sum_cons]
    have h0 := hall 0 (by simp)
    have htail : ∀ i (hi : i < bs.length), (bs[i]).Contains (xs[i]'(by simp at hlen; omega)) :=
      fun i hi => hall (i + 1) (by simp; omega)
    have ih := foldl_rball_add_contains bs xs (accB.add b) (accX + x) (by simpa using hlen)
      (RBall.contains_add hacc h0) htail
    convert ih using 1; ring
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

lemma intDotRBall_contains {cs : Fin 6 → ℤ} {vs : List RBall} {xs : Fin 6 → ℝ}
    (hlen : vs.length = 6) (hvs : ∀ i : Fin 6, (vs.getD i.val RBall.zero).Contains (xs i)) :
    (intDotRBall ((List.finRange 6).map cs) vs).Contains (∑ i : Fin 6, ((cs i : ℝ) / 10000) * xs i) := by
  unfold intDotRBall
  have hfl := foldl_rball_add_contains
    (List.zipWith (fun c v => v.scaleRat c 10000) ((List.finRange 6).map cs) vs)
    ((List.finRange 6).map fun i => ((cs i : ℝ) / 10000) * xs i)
    RBall.zero 0 (by simp [hlen]) RBall.contains_zero (fun k hk => by
      have hk6 : k < 6 := by simp [hlen] at hk; exact hk
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange]
      have hvk := hvs ⟨k, hk6⟩
      rw [List.getD_eq_getElem _ _ (by omega)] at hvk
      exact RBall.contains_scaleRat hvk (cs ⟨k, hk6⟩) (by norm_num : 0 < 10000))
  rw [zero_add] at hfl
  convert hfl using 1
  rw [← Fin.sum_univ_def]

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

-- Check exterior Umat columns incrementally (walking eNodeList from cur = expNegs^4)
def checkUColList (WplusRows WminusRows : List (List ℤ)) (uCol : List RBall) : Bool :=
  let sumP := (WplusRows.map fun wrow =>
    forceRBall (intDotRBall wrow uCol) fun b => b.mid.natAbs + b.rad).sum
  let sumM := (WminusRows.map fun wrow =>
    forceRBall (intDotRBall wrow uCol) fun b => b.mid.natAbs + b.rad).sum
  decide (sumP * 100 < 354 * scale) && decide (sumM * 100 < 73 * scale)


-- Helper lists for central & low-exterior nodes
def cNodes : List ℕ := [1, 3, 4]
def lNodes : List ℕ := [7, 9, 12, 13, 15, 16]

def WplusRowsList : List (List ℤ) := (List.finRange 6).map fun i => (List.finRange 6).map fun j => WplusInt i j
def WminusRowsList : List (List ℤ) := (List.finRange 6).map fun i => (List.finRange 6).map fun j => WminusInt i j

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


-- Soundness proofs for checkH1Fast
-- =========================================================================

lemma K_column_dotRe_contains {n : Node} {d : Bool} {m ell : ℕ}
    (hn : n.val ≤ 100) (hm : m ≤ 16) (hell : ell ≤ 1)
    {as bs : List CBall} {f1 f2 : ℕ → ℕ → ℂ}
    (ha : as.length = 480) (hb : bs.length = 480)
    (h1 : ∀ i (hi : i < 480), (as[i]'(by omega)).Contains (f1 (i / 80) (i % 80)))
    (h2 : ∀ i (hi : i < 480), (bs[i]'(by omega)).Contains (f2 (i / 80) (i % 80)))
    (hprod : ∀ j v, f1 j v * f2 j v = ((gridW v : ℝ) : ℂ) * (basisFunction d n.val j (gridT j v) * kernelMoment ell m (gridT j v))) :
    ((dotRe as bs).widen (3 * 10 ^ 8)).Contains (K (positiveData (columnVector n d)) ell m) := by
  have hdot := dotRe_contains (xs := as) (ys := bs) (zs := flatMap6x80 f1) (ws := flatMap6x80 f2)
    (by rw [ha, flatMap6x80_length]) (by rw [hb, flatMap6x80_length]) (by omega)
    (fun i hi => by
      have hi480 : i < 480 := by omega
      simpa only [flatMap6x80_getElem _ i hi480] using h1 i hi480)
    (fun i hi => by
      have hi480 : i < 480 := by omega
      simpa only [flatMap6x80_getElem _ i hi480] using h2 i hi480)
  rw [list_sum_flatMap6x80_zipWith] at hdot
  have hsum_eq : (∑ j : Fin 6, ∑ v : Fin 80, f1 j.val v.val * f2 j.val v.val) =
      ∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
        (complexBasis d n.val j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val)) := by
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro v _
    rw [hprod, complexBasis_real, complexKernelMom_real]
  rw [hsum_eq] at hdot
  have hK_eq : K (positiveData (columnVector n d)) ell m =
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        complexBasis d n.val j.val t * complexKernelMom ell m t).re := by
    unfold K positiveData
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; apply Finset.sum_congr rfl; intro j _
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; rw [complexBasis_real, complexKernelMom_real]
    change density (positiveData (columnVector n d)) j.val t * _ = _
    rw [density_column]
  rw [hK_eq]
  have herr := fejer80_sum_error (g := fun j t => complexBasis d n.val j t * complexKernelMom ell m t)
    (M := (10 : ℝ) ^ 30) (by positivity)
    (fun j => ⟨fun t ht => ((complexBasis_diff d n.val j.val).differentiableAt.differentiableWithinAt.mul
        ((complexKernelMom_diffContOnCl j.isLt ell m).differentiableOn t ht)),
      ((complexBasis_diff d n.val j.val).continuous.continuousOn.mul
        (complexKernelMom_diffContOnCl j.isLt ell m).continuousOn)⟩)
    (fun j t ht => singleBasis_integrand_disk_bound d j.isLt hn hm hell (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le))
  apply RBall.contains_widen hdot
  have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        complexBasis d n.val j.val t * complexKernelMom ell m t).re -
      (∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
        (complexBasis d n.val j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val))).re| ≤
      (10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer80_factor_lt.le (by positivity)))
  calc (scale : ℝ) * _ ≤ (scale : ℝ) * ((10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42)) :=
        mul_le_mul_of_nonneg_left habs scale_pos.le
    _ ≤ ((3 * 10 ^ 8 : ℕ) : ℝ) := by norm_num [scale]


lemma checkUColList_sound {n : Node} {d : Bool} {uCol : List RBall}
    (hlen : uCol.length = 6)
    (huCol : ∀ k : Fin 6, (uCol.getD k.val RBall.zero).Contains (S (columnVector n d) (jNode k, jDeriv k)))
    (hchk : checkUColList WplusRowsList WminusRowsList uCol = true) :
    (∑ i : Fin 6, |∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (354 : ℝ) / 100 ∧
    (∑ i : Fin 6, |∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (73 : ℝ) / 100 := by
  unfold checkUColList at hchk
  simp only [forceRBall_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨?_, ?_⟩
  · apply fin_sum_abs_lt_of_rball (bs := fun i : Fin 6 => intDotRBall ((List.finRange 6).map (WplusInt i)) uCol)
      (fun i => intDotRBall_contains hlen huCol) (by norm_num : 0 < 100)
    simpa only [WplusRowsList, List.map_map, ← Fin.sum_univ_def, Function.comp_apply] using hchk.1
  · apply fin_sum_abs_lt_of_rball (bs := fun i : Fin 6 => intDotRBall ((List.finRange 6).map (WminusInt i)) uCol)
      (fun i => intDotRBall_contains hlen huCol) (by norm_num : 0 < 100)
    simpa only [WminusRowsList, List.map_map, ← Fin.sum_univ_def, Function.comp_apply] using hchk.2

lemma checkUColSix_sound (hq : qOk = true) {n : Node} {d : Bool}
    {k0_1 k0_3 k0_4 k1_1 k1_3 k1_4 : RBall}
    (h01 : k0_1.Contains (K (positiveData (columnVector n d)) 0 (node1.val : ℝ)))
    (h03 : k0_3.Contains (K (positiveData (columnVector n d)) 0 (node3.val : ℝ)))
    (h04 : k0_4.Contains (K (positiveData (columnVector n d)) 0 (node4.val : ℝ)))
    (h11 : k1_1.Contains (K (positiveData (columnVector n d)) 1 (node1.val : ℝ)))
    (h13 : k1_3.Contains (K (positiveData (columnVector n d)) 1 (node3.val : ℝ)))
    (h14 : k1_4.Contains (K (positiveData (columnVector n d)) 1 (node4.val : ℝ)))
    (hchk : checkUColList WplusRowsList WminusRowsList
      [sEntryBallWith invQ6List D6List 1 false k0_1 k1_1, sEntryBallWith invQ6List D6List 3 false k0_3 k1_3, sEntryBallWith invQ6List D6List 4 false k0_4 k1_4,
       sEntryBallWith invQ6List D6List 1 true k0_1 k1_1, sEntryBallWith invQ6List D6List 3 true k0_3 k1_3, sEntryBallWith invQ6List D6List 4 true k0_4 k1_4] = true) :
    (∑ i : Fin 6, |∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (354 : ℝ) / 100 ∧
    (∑ i : Fin 6, |∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (73 : ℝ) / 100 := by
  apply checkUColList_sound (by rfl) _ hchk
  intro k; fin_cases k
  · change (sEntryBallWith invQ6List D6List 1 false k0_1 k1_1).Contains _; rw [sEntryBallWith_eq (m := 1) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node1) (d := d) (e := false) h01 h11
  · change (sEntryBallWith invQ6List D6List 3 false k0_3 k1_3).Contains _; rw [sEntryBallWith_eq (m := 3) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node3) (d := d) (e := false) h03 h13
  · change (sEntryBallWith invQ6List D6List 4 false k0_4 k1_4).Contains _; rw [sEntryBallWith_eq (m := 4) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node4) (d := d) (e := false) h04 h14
  · change (sEntryBallWith invQ6List D6List 1 true k0_1 k1_1).Contains _; rw [sEntryBallWith_eq (m := 1) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node1) (d := d) (e := true) h01 h11
  · change (sEntryBallWith invQ6List D6List 3 true k0_3 k1_3).Contains _; rw [sEntryBallWith_eq (m := 3) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node3) (d := d) (e := true) h03 h13
  · change (sEntryBallWith invQ6List D6List 4 true k0_4 k1_4).Contains _; rw [sEntryBallWith_eq (m := 4) (by decide)]
    exact sEntryBall_contains hq (n := n) (m := node4) (d := d) (e := true) h04 h14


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


-- 5. Fast transpose6x80, 80-node operator engine, and 3-way split checkers
-- =========================================================================

def transpose6x80Go : List CBall → List CBall → List CBall → List CBall → List CBall → List CBall → List (List CBall)
  | a :: as, b :: bs, c :: cs, d :: ds, e :: es, f :: fs => [a, b, c, d, e, f] :: transpose6x80Go as bs cs ds es fs
  | _, _, _, _, _, _ => []

def transpose6x80 (xs : List CBall) : List (List CBall) :=
  let p0 := xs.take 80
  let r1 := xs.drop 80; let p1 := r1.take 80
  let r2 := r1.drop 80; let p2 := r2.take 80
  let r3 := r2.drop 80; let p3 := r3.take 80
  let r4 := r3.drop 80; let p4 := r4.take 80
  let p5 := r4.drop 80
  transpose6x80Go p0 p1 p2 p3 p4 p5

private lemma transpose6x80Go_spec :
    ∀ (p0 p1 p2 p3 p4 p5 : List CBall) (n : ℕ)
      (h0 : p0.length = n) (h1 : p1.length = n) (h2 : p2.length = n)
      (h3 : p3.length = n) (h4 : p4.length = n) (h5 : p5.length = n),
      let res := transpose6x80Go p0 p1 p2 p3 p4 p5
      res.length = n ∧ ∀ v (hv : v < n) (hvr : v < res.length),
        res[v]'hvr = [p0[v]'(by omega), p1[v]'(by omega), p2[v]'(by omega), p3[v]'(by omega), p4[v]'(by omega), p5[v]'(by omega)]
  | [], [], [], [], [], [], 0, _, _, _, _, _, _ => ⟨rfl, fun _ hv _ => by omega⟩
  | a :: as, b :: bs, c :: cs, d :: ds, e :: es, f :: fs, n + 1, h0, h1, h2, h3, h4, h5 => by
    simp only [List.length_cons, Nat.succ_inj] at h0 h1 h2 h3 h4 h5
    have ih := transpose6x80Go_spec as bs cs ds es fs n h0 h1 h2 h3 h4 h5
    refine ⟨by simp [transpose6x80Go, ih.1], fun v hv hvr => ?_⟩
    cases v with
    | zero => rfl
    | succ v' => simp only [transpose6x80Go, List.getElem_cons_succ]; exact ih.2 v' (by omega) (by simpa [transpose6x80Go] using hvr)
  | [], _, _, _, _, _, _ + 1, h0, _, _, _, _, _ => by simp at h0
  | _ :: _, [], _, _, _, _, _ + 1, _, h1, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _ + 1, _, _, h2, _, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _ + 1, _, _, _, h3, _, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _ + 1, _, _, _, _, h4, _ => by simp at h4
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _ + 1, _, _, _, _, _, h5 => by simp at h5
  | _ :: _, _, _, _, _, _, 0, h0, _, _, _, _, _ => by simp at h0

private lemma transpose6x80_spec {xs : List CBall} (hlen : xs.length = 480) :
    (transpose6x80 xs).length = 80 ∧
    ∀ v (hv : v < 80) (hvr : v < (transpose6x80 xs).length),
      ((transpose6x80 xs)[v]'hvr).length = 6 ∧
      ∀ j (hj : j < 6) (hjr : j < ((transpose6x80 xs)[v]'hvr).length),
        (((transpose6x80 xs)[v]'hvr)[j]'hjr) = xs[80 * j + v]'(by omega) := by
  unfold transpose6x80
  have hsp := transpose6x80Go_spec (xs.take 80) ((xs.drop 80).take 80) (((xs.drop 80).drop 80).take 80)
    ((((xs.drop 80).drop 80).drop 80).take 80) (((((xs.drop 80).drop 80).drop 80).drop 80).take 80)
    (((((xs.drop 80).drop 80).drop 80).drop 80).drop 80) 80
    (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])
  refine ⟨hsp.1, fun v hv hvr => ?_⟩
  have hgv := hsp.2 v hv hvr
  refine ⟨by rw [hgv]; rfl, fun j hj hjr => ?_⟩
  simp only [hgv]
  have hge : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a = b → xs[a]'ha = xs[b]'hb := fun _ _ _ _ h => by subst h; rfl
  interval_cases j <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_take, List.getElem_drop] <;>
    exact hge _ _ _ _ (by omega)

private lemma sum_range80_zipWith (f g : ℕ → ℂ) :
    (List.zipWith (fun z w => (z * w).re) ((List.range 80).map f) ((List.range 80).map g)).sum =
      (∑ v : Fin 80, f v.val * g v.val).re := by
  have hzip : List.zipWith (fun z w => (z * w).re) ((List.range 80).map f) ((List.range 80).map g) =
      (List.range 80).map (fun v => (f v * g v).re) := by
    apply List.ext_getElem (by simp); intro i _ _; simp [List.getElem_map]
  have hsum : ∀ k (h : ℕ → ℝ), ((List.range k).map h).sum = ∑ v ∈ Finset.range k, h v := by
    intro k h; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]
  rw [hzip, hsum, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]

private lemma K_column_dotRe80_contains {n : Node} {d : Bool} {m ell : ℕ}
    (hn : n.val ≤ 100) (hm : m ≤ 16) (hell : ell ≤ 1)
    {as bs : List CBall}
    (ha : as.length = 80) (hb : bs.length = 80)
    (h1 : ∀ v (hv : v < 80), (as[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ n.val))
    (h2 : ∀ v (hv : v < 80), (bs[v]'(by omega)).Contains
      (∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
        (if d then
          2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)
        else
          -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            ((l : ℂ) / 6 - gridT j.val v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
        ((gridW v : ℝ) : ℂ) * kernelMoment ell m (gridT j.val v))) :
    ((dotRe as bs).widen (3 * 10 ^ 8)).Contains (K (positiveData (columnVector n d)) ell m) := by
  have hdot := dotRe_contains (xs := as) (ys := bs)
    (zs := (List.range 80).map fun v => Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ n.val)
    (ws := (List.range 80).map fun v =>
      ∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
        (if d then
          2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)
        else
          -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            ((l : ℂ) / 6 - gridT j.val v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
        ((gridW v : ℝ) : ℂ) * kernelMoment ell m (gridT j.val v))
    (by simp [ha]) (by simp [hb]) (by omega)
    (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact h1 v (by omega))
    (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact h2 v (by omega))
  rw [sum_range80_zipWith] at hdot
  have hsum_eq : (∑ v : Fin 80, Complex.exp (-Complex.I * Real.pi * gridT 0 v.val) ^ n.val *
      ∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
        (if d then
          2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)
        else
          -2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            ((l : ℂ) / 6 - gridT j.val v.val) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
        ((gridW v.val : ℝ) : ℂ) * kernelMoment ell m (gridT j.val v.val)) =
      ∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
        (complexBasis d n.val j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val)) := by
    rw [Finset.sum_congr rfl (fun v _ => Finset.mul_sum _ _ _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro v _
    have hexp : Complex.exp (-Complex.I * Real.pi * gridT 0 v.val) ^ n.val *
        Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) =
        Complex.exp (-Complex.I * Real.pi * gridT j.val v.val * n.val) := by
      rw [← Complex.exp_nat_mul, show (n.val : ℂ) * (-Complex.I * Real.pi * gridT 0 v.val) = -Complex.I * Real.pi * gridT 0 v.val * n.val by ring,
        mul_comm, ← exp_neg_shift_decompose]
    rw [complexKernelMom_real]
    cases d
    · simp only [Bool.false_eq_true, ite_false, complexBasis, complexU]
      rw [← hexp]; ring
    · simp only [ite_true, complexBasis, complexV]
      rw [← hexp]; ring
  rw [hsum_eq] at hdot
  have hK_eq : K (positiveData (columnVector n d)) ell m =
      (∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        complexBasis d n.val j.val t * complexKernelMom ell m t).re := by
    unfold K positiveData
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; apply Finset.sum_congr rfl; intro j _
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; rw [complexBasis_real, complexKernelMom_real]
    change density (positiveData (columnVector n d)) j.val t * _ = _
    rw [density_column]
  rw [hK_eq]
  have herr := fejer80_sum_error (g := fun j t => complexBasis d n.val j t * complexKernelMom ell m t)
    (M := (10 : ℝ) ^ 30) (by positivity)
    (fun j => ⟨fun t ht => ((complexBasis_diff d n.val j.val).differentiableAt.differentiableWithinAt.mul
        ((complexKernelMom_diffContOnCl j.isLt ell m).differentiableOn t ht)),
      ((complexBasis_diff d n.val j.val).continuous.continuousOn.mul
        (complexKernelMom_diffContOnCl j.isLt ell m).continuousOn)⟩)
    (fun j t ht => singleBasis_integrand_disk_bound d j.isLt hn hm hell (by rw [Metric.mem_sphere, dist_eq_norm] at ht; exact ht.le))
  apply RBall.contains_widen hdot
  have habs : |(∑ j : Fin 6, ∫ t in (j.val : ℝ) / 6..((j.val : ℝ) + 1) / 6,
        complexBasis d n.val j.val t * complexKernelMom ell m t).re -
      (∑ j : Fin 6, ∑ v : Fin 80, ((gridW v.val : ℝ) : ℂ) *
        (complexBasis d n.val j.val (gridT j.val v.val) * complexKernelMom ell m (gridT j.val v.val))).re| ≤
      (10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (herr.trans (mul_le_mul_of_nonneg_left fejer80_factor_lt.le (by positivity)))
  calc (scale : ℝ) * _ ≤ (scale : ℝ) * ((10 : ℝ) ^ 30 * (3 / (10 : ℝ) ^ 42)) :=
        mul_le_mul_of_nonneg_left habs scale_pos.le
    _ ≤ ((3 * 10 ^ 8 : ℕ) : ℝ) := by norm_num [scale]

-- Fast checkUColOne using forceRBall BEFORE widen and fRL on uCol!
def checkUColOneFast (invQ6 D6 : List RBall) (WplusRows WminusRows : List (List ℤ))
    (cur' : List CBall) (rows : List (List CBall)) : Bool :=
  forceRBall (dotRe cur' (rows.getD 0 [])) fun d01 =>
  forceRBall (dotRe cur' (rows.getD 1 [])) fun d03 =>
  forceRBall (dotRe cur' (rows.getD 2 [])) fun d04 =>
  forceRBall (dotRe cur' (rows.getD 3 [])) fun d11 =>
  forceRBall (dotRe cur' (rows.getD 4 [])) fun d13 =>
  forceRBall (dotRe cur' (rows.getD 5 [])) fun d14 =>
  let k0_1 := d01.widen (3 * 10 ^ 8)
  let k0_3 := d03.widen (3 * 10 ^ 8)
  let k0_4 := d04.widen (3 * 10 ^ 8)
  let k1_1 := d11.widen (3 * 10 ^ 8)
  let k1_3 := d13.widen (3 * 10 ^ 8)
  let k1_4 := d14.widen (3 * 10 ^ 8)
  let uCol := [
    sEntryBallWith invQ6 D6 1 false k0_1 k1_1, sEntryBallWith invQ6 D6 3 false k0_3 k1_3, sEntryBallWith invQ6 D6 4 false k0_4 k1_4,
    sEntryBallWith invQ6 D6 1 true k0_1 k1_1, sEntryBallWith invQ6 D6 3 true k0_3 k1_3, sEntryBallWith invQ6 D6 4 true k0_4 k1_4
  ]
  fRL uCol fun uCol' => checkUColList WplusRows WminusRows uCol'

def checkUCols80Go (en0 en2 en3 : List CBall) (invQ6 D6 : List RBall)
    (rowU80 rowV80 : List (List (List CBall))) : List ℕ → ℕ → List CBall → Bool
  | [], _, _ => true
  | n :: ns, prevN, cur =>
    fCL (stepPowList en0 en2 en3 prevN n cur) fun cur' =>
    let ri := resIdx n
    checkUColOneFast invQ6 D6 WplusRowsList WminusRowsList cur' (rowU80.getD ri []) &&
    checkUColOneFast invQ6 D6 WplusRowsList WminusRowsList cur' (rowV80.getD ri []) &&
      checkUCols80Go en0 en2 en3 invQ6 D6 rowU80 rowV80 ns n cur'


private lemma checkUCols80Go_sound (hq : qOk = true)
    {en0 en2 en3 : List CBall} {rowU80 rowV80 : List (List (List CBall))}
    (hen0_len : en0.length = 80) (hen2_len : en2.length = 80) (hen3_len : en3.length = 80)
    (hen0 : ∀ v (hv : v < 80), (en0[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v)))
    (hen2 : ∀ v (hv : v < 80), (en2[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ 2))
    (hen3 : ∀ v (hv : v < 80), (en3[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ 3))
    (hrowU80 : ∀ n : Node, ∀ mi (hmi : mi < 6),
      let r := (rowU80.getD (resIdx n.val) []).getD mi []
      r.length = 80 ∧ ∀ v (hv : v < 80) (hvr : v < r.length), (r[v]'hvr).Contains
        (∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
          (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            ((l : ℂ) / 6 - gridT j.val v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
          ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j.val v)))
    (hrowV80 : ∀ n : Node, ∀ mi (hmi : mi < 6),
      let r := (rowV80.getD (resIdx n.val) []).getD mi []
      r.length = 80 ∧ ∀ v (hv : v < 80) (hvr : v < r.length), (r[v]'hvr).Contains
        (∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
          (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
          ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j.val v))) :
    ∀ (ns : List ℕ) (prevN : ℕ) (cur : List CBall),
      List.Pairwise (· ≤ ·) (prevN :: ns) →
      (∀ n ∈ ns, 0 < n ∧ n % 12 ∈ residues ∧ n ≤ 100) →
      (hcur_len : cur.length = 80) →
      (∀ v (hv : v < 80), (cur[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ prevN)) →
      checkUCols80Go en0 en2 en3 invQ6List D6List rowU80 rowV80 ns prevN cur = true →
      ∀ (n : Node), n.val ∈ ns → ∀ d : Bool,
        (∑ i : Fin 6, |∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (354 : ℝ) / 100 ∧
        (∑ i : Fin 6, |∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * S (columnVector n d) (jNode k, jDeriv k)|) < (73 : ℝ) / 100
  | [], _, _, _, _, _, _, _, _, hmem, _ => by simp at hmem
  | m0 :: ms, prevN, cur, hord, hns, hcur_len, hcur, hchk, n, hmem, d => by
    simp only [checkUCols80Go, fCL_eq] at hchk
    have hle : prevN ≤ m0 := (List.pairwise_cons.mp hord).1 m0 (List.mem_cons_self ..)
    have hord' : List.Pairwise (· ≤ ·) (m0 :: ms) := (List.pairwise_cons.mp hord).2
    have hstep := stepPowList_contains (en := en0) (en2 := en2) (en3 := en3) (cur := cur)
      (vals := (List.range 80).map fun v => Complex.exp (-Complex.I * Real.pi * gridT 0 v))
      hle (by simp [hen0_len]) (by simp [hen2_len]) (by simp [hen3_len]) (by simp [hcur_len])
      (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact hen0 v (by simpa using hv))
      (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact hen2 v (by simpa using hv))
      (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact hen3 v (by simpa using hv))
      (fun v hv => by simp only [List.getElem_map, List.getElem_range]; exact hcur v (by simpa using hv))
    have hcur1_len : (stepPowList en0 en2 en3 prevN m0 cur).length = 80 := by simpa using hstep.1
    have hcur1 : ∀ v (hv : v < 80), ((stepPowList en0 en2 en3 prevN m0 cur)[v]'(by omega)).Contains
        (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ m0) := by
      intro v hv
      have h := hstep.2 v (by simp [hv]) (by rw [hcur1_len]; exact hv)
      simpa only [List.getElem_map, List.getElem_range] using h
    rw [Bool.and_eq_true] at hchk; obtain ⟨hcol, hrest⟩ := hchk
    rw [Bool.and_eq_true] at hcol
    rcases List.mem_cons.mp hmem with hnm | htail
    · have hm0_props := hns m0 (List.mem_cons_self ..)
      have hn100 : n.val ≤ 100 := by omega
      set cur' := stepPowList en0 en2 en3 prevN m0 cur
      set rows := (if d then rowV80 else rowU80).getD (resIdx m0) []
      have hcol_d : checkUColOneFast invQ6List D6List WplusRowsList WminusRowsList cur' rows = true := by
        cases d
        · exact hcol.1
        · exact hcol.2
      unfold checkUColOneFast at hcol_d
      simp only [forceRBall_eq, fRL_eq] at hcol_d
      have hK : ∀ (mi : ℕ) (hmi : mi < 6),
          ((dotRe cur' (rows.getD mi [])).widen (3 * 10 ^ 8)).Contains
            (K (positiveData (columnVector n d)) (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1)) := by
        intro mi hmi
        have hmi_le : (if mi < 3 then 0 else 1) ≤ 1 := by split_ifs <;> omega
        have hm16 : cNodes.getD (mi % 3) 1 ≤ 16 := by
          have : mi % 3 = 0 ∨ mi % 3 = 1 ∨ mi % 3 = 2 := by omega
          rcases this with h | h | h <;> simp [cNodes, h]
        have hrows_eq : rows = (if d then rowV80 else rowU80).getD (resIdx n.val) [] := by rw [hnm]
        cases d
        · have hri := hrowU80 n mi hmi
          rw [hrows_eq]; simp only [Bool.false_eq_true, ite_false]
          exact K_column_dotRe80_contains (d := false) hn100 hm16 hmi_le hcur1_len hri.1
            (fun v hv => by rw [hnm]; exact hcur1 v hv)
            (fun v hv => by simpa only [Bool.false_eq_true, ite_false] using hri.2 v hv (by rw [hri.1]; exact hv))
        · have hri := hrowV80 n mi hmi
          rw [hrows_eq]; simp only [ite_true]
          exact K_column_dotRe80_contains (d := true) hn100 hm16 hmi_le hcur1_len hri.1
            (fun v hv => by rw [hnm]; exact hcur1 v hv)
            (fun v hv => by simpa only [ite_true] using hri.2 v hv (by rw [hri.1]; exact hv))
      exact checkUColSix_sound hq
        (by simpa [cNodes, node1] using hK 0 (by omega))
        (by simpa [cNodes, node3] using hK 1 (by omega))
        (by simpa [cNodes, node4] using hK 2 (by omega))
        (by simpa [cNodes, node1] using hK 3 (by omega))
        (by simpa [cNodes, node3] using hK 4 (by omega))
        (by simpa [cNodes, node4] using hK 5 (by omega))
        hcol_d
    · exact checkUCols80Go_sound hq hen0_len hen2_len hen3_len hen0 hen2 hen3 hrowU80 hrowV80
        ms m0 _ hord' (fun k hk => hns k (List.mem_cons_of_mem _ hk)) hcur1_len hcur1 hrest n htail d

-- =========================================================================


def checkPreFast : Bool := gridExpOk && expNeg0Ok && atomOk && qOk


def checkDUV5 : Bool :=
  fCL ((List.range 12).map phase12Ball) fun ph12 =>
  fRL invQ6List fun invQ6 =>
  fRL D6List fun D6 =>
  fCLL uConst6x6 fun uC6 =>
  fCLL uLin6x6 fun uL6 =>
  fCLL vConst6x6 fun vC6 =>
  fCLL ((List.range 6).map fun ri =>
    let r := residueList.getD ri 0
    (List.range 6).map fun j => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul ((uC6.getD j []).getD ri CBall.zero)) fun puC6T =>
  fCLL ((List.range 6).map fun ri =>
    let r := residueList.getD ri 0
    (List.range 6).map fun j => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul ((uL6.getD j []).getD ri CBall.zero)) fun puL6T =>
  fCLL ((List.range 6).map fun ri =>
    let r := residueList.getD ri 0
    (List.range 6).map fun j => (ph12.getD ((12 - (j * r) % 12) % 12) CBall.one).mul ((vC6.getD j []).getD ri CBall.zero)) fun pvC6T =>
  fRL ((List.range 80).map fejerNodeBall80) fun nodes =>
  fRL ((List.range 80).map gridWBall) fun weights =>
  fRL ((List.range 6).flatMap fun (j : ℕ) => nodes.map fun nv => ((RBall.rat (2 * (j : ℤ) + 1) 1).add nv).scaleRat 1 12) fun ts =>
  fRL ((List.range 6).flatMap fun _ => weights) fun ws =>
  fCL (ts.map lamBall) fun lams =>
  fCL (ts.map izPiBall) fun izPis =>
  fCL ((ts.take 80).map fun t => ((itPiBall t).neg).expFast 2) fun expNeg0 =>
  fCL (List.zipWith CBall.mul expNeg0 expNeg0) fun en0_2 =>
  fCL (List.zipWith CBall.mul en0_2 expNeg0) fun en0_3 =>
  fCL (List.zipWith CBall.mul en0_3 expNeg0) fun en0_4 =>
  fCL (izPis.map expFast6Opt) fun expZs =>
  fCL (List.zipWith CBall.mul expZs expZs) fun ez2 =>
  fCL (List.zipWith CBall.mul ez2 expZs) fun ez3 =>
  fCL (List.zipWith CBall.mul ez3 expZs) fun ez4 =>
  fCL (List.zipWith CBall.mul lams izPis) fun lamIz =>
  fCL (List.zipWith CBall.mulReal lams ws) fun wLams =>
  fCL (List.zipWith CBall.mulReal lamIz ws) fun wLamIz =>
  fCLL [
    List.zipWith CBall.mul wLams expZs,
    List.zipWith CBall.mul wLams ez3,
    List.zipWith CBall.mul wLams ez4,
    List.zipWith CBall.mul wLamIz expZs,
    List.zipWith CBall.mul wLamIz ez3,
    List.zipWith CBall.mul wLamIz ez4
  ] fun wKC =>
  fCLL (wKC.map fun wk => List.zipWith CBall.mulReal wk ts) fun twKC =>
  fCL3 (wKC.map transpose6x80) fun kMat =>
  fCL3 (twKC.map transpose6x80) fun tkMat =>
  fCL3 ((List.range 6).map fun ri =>
    let uc := puC6T.getD ri []
    let ul := puL6T.getD ri []
    List.zipWith (fun km tkm => List.zipWith (fun kv tkv => dotCSub uc kv ul tkv) km tkm) kMat tkMat) fun rowU80 =>
  fCL3 ((List.range 6).map fun ri =>
    let vc := pvC6T.getD ri []
    kMat.map fun km => km.map fun kv => dotC vc kv) fun rowV80 =>
  fRLL (
    ([(1, expNeg0), (3, en0_3), (4, en0_4)].map fun (n, pN) =>
      let rows := rowU80.getD (resIdx n) []
      forceRBall (dotRe pN (rows.getD 0 [])) fun d01 =>
      forceRBall (dotRe pN (rows.getD 1 [])) fun d03 =>
      forceRBall (dotRe pN (rows.getD 2 [])) fun d04 =>
      forceRBall (dotRe pN (rows.getD 3 [])) fun d11 =>
      forceRBall (dotRe pN (rows.getD 4 [])) fun d13 =>
      forceRBall (dotRe pN (rows.getD 5 [])) fun d14 =>
      let k0_1 := d01.widen (3 * 10 ^ 8); let k0_3 := d03.widen (3 * 10 ^ 8); let k0_4 := d04.widen (3 * 10 ^ 8)
      let k1_1 := d11.widen (3 * 10 ^ 8); let k1_3 := d13.widen (3 * 10 ^ 8); let k1_4 := d14.widen (3 * 10 ^ 8)
      [sEntryBallWith invQ6 D6 1 false k0_1 k1_1, sEntryBallWith invQ6 D6 3 false k0_3 k1_3, sEntryBallWith invQ6 D6 4 false k0_4 k1_4,
       sEntryBallWith invQ6 D6 1 true k0_1 k1_1, sEntryBallWith invQ6 D6 3 true k0_3 k1_3, sEntryBallWith invQ6 D6 4 true k0_4 k1_4]) ++
    ([(1, expNeg0), (3, en0_3), (4, en0_4)].map fun (n, pN) =>
      let rows := rowV80.getD (resIdx n) []
      forceRBall (dotRe pN (rows.getD 0 [])) fun d01 =>
      forceRBall (dotRe pN (rows.getD 1 [])) fun d03 =>
      forceRBall (dotRe pN (rows.getD 2 [])) fun d04 =>
      forceRBall (dotRe pN (rows.getD 3 [])) fun d11 =>
      forceRBall (dotRe pN (rows.getD 4 [])) fun d13 =>
      forceRBall (dotRe pN (rows.getD 5 [])) fun d14 =>
      let k0_1 := d01.widen (3 * 10 ^ 8); let k0_3 := d03.widen (3 * 10 ^ 8); let k0_4 := d04.widen (3 * 10 ^ 8)
      let k1_1 := d11.widen (3 * 10 ^ 8); let k1_3 := d13.widen (3 * 10 ^ 8); let k1_4 := d14.widen (3 * 10 ^ 8)
      [sEntryBallWith invQ6 D6 1 false k0_1 k1_1, sEntryBallWith invQ6 D6 3 false k0_3 k1_3, sEntryBallWith invQ6 D6 4 false k0_4 k1_4,
       sEntryBallWith invQ6 D6 1 true k0_1 k1_1, sEntryBallWith invQ6 D6 3 true k0_3 k1_3, sEntryBallWith invQ6 D6 4 true k0_4 k1_4])
  ) fun dCols =>
  ((List.range 6).all fun j =>
    let dCol := dCols.getD j []
    fRL ((List.range 6).map fun i =>
      if i = j then RBall.one.sub (dCol.getD i RBall.zero) else (dCol.getD i RBall.zero).neg) fun aPCol =>
    fRL ((List.range 6).map fun i =>
      if i = j then RBall.one.add (dCol.getD i RBall.zero) else dCol.getD i RBall.zero) fun aMCol =>
    let sumP := (List.range 6).map (fun i =>
      let wa := intDotRBall (WplusRowsList.getD i []) aPCol
      let b := if i = j then RBall.one.sub wa else wa.neg
      b.mid.natAbs + b.rad) |>.sum
    let sumM := (List.range 6).map (fun i =>
      let wa := intDotRBall (WminusRowsList.getD i []) aMCol
      let b := if i = j then RBall.one.sub wa else wa.neg
      b.mid.natAbs + b.rad) |>.sum
    decide (sumP * 1000 < scale) && decide (sumM * 1000 < scale)) &&
  checkUCols80Go expNeg0 en0_2 en0_3 invQ6 D6 rowU80 rowV80 eNodeList 4 en0_4

def checkLmatV5 : Bool :=
  fCL ((List.range 12).map phase12Ball) fun ph12 =>
  fRL invQ6List fun invQ6 =>
  fRL D6List fun D6 =>
  fCLL uConst6x6 fun uC6 =>
  fCLL uLin6x6 fun uL6 =>
  fCLL vConst6x6 fun vC6 =>
  fRL ((List.range 80).map fejerNodeBall80) fun nodes =>
  fRL ((List.range 80).map gridWBall) fun weights =>
  fRL ((List.range 6).flatMap fun (j : ℕ) => nodes.map fun nv => ((RBall.rat (2 * (j : ℤ) + 1) 1).add nv).scaleRat 1 12) fun ts =>
  fRL ((List.range 6).flatMap fun _ => weights) fun ws =>
  fCL (ts.map lamBall) fun lams =>
  fCL (ts.map izPiBall) fun izPis =>
  fCL ((ts.take 80).map fun t => ((itPiBall t).neg).expFast 2) fun expNeg0 =>
  fCL ((List.range 6).flatMap fun j => let sh := ph12.getD ((12 - j) % 12) CBall.one; expNeg0.map fun e => sh.mul e) fun expNegs =>
  fCL (List.zipWith CBall.mul expNegs expNegs) fun en2 =>
  fCL (List.zipWith CBall.mul en2 expNegs) fun en3 =>
  fCL (List.zipWith CBall.mul en3 expNegs) fun en4 =>
  fCL (izPis.map expFast6Opt) fun expZs =>
  fCL (List.zipWith CBall.mul expZs expZs) fun ez2 =>
  fCL (List.zipWith CBall.mul ez2 expZs) fun ez3 =>
  fCL (List.zipWith CBall.mul ez3 expZs) fun ez4 =>
  fCL (List.zipWith CBall.mul ez4 ez3) fun ez7 =>
  fCL (List.zipWith CBall.mul ez7 ez2) fun ez9 =>
  fCL (List.zipWith CBall.mul ez9 ez3) fun ez12 =>
  fCL (List.zipWith CBall.mul ez12 expZs) fun ez13 =>
  fCL (List.zipWith CBall.mul ez13 ez2) fun ez15 =>
  fCL (List.zipWith CBall.mul ez15 expZs) fun ez16 =>
  fCL (List.zipWith CBall.mul lams izPis) fun lamIz =>
  fCL (List.zipWith CBall.mulReal lams ws) fun wLams =>
  fCL (List.zipWith CBall.mulReal lamIz ws) fun wLamIz =>
  let lEz := [ez7, ez9, ez12, ez13, ez15, ez16]
  fCLL (lEz.map fun pz => List.zipWith CBall.mul wLams pz) fun kL0 =>
  fCLL (lEz.map fun pz => List.zipWith CBall.mul wLamIz pz) fun kL1 =>
  fCLL (
    ([(1, expNegs), (3, en3), (4, en4)].map fun (n, pN) =>
      let ri := resIdx n
      let uF := (List.range 6).flatMap fun j =>
        let uc := (uC6.getD j []).getD ri CBall.zero
        let ul := (uL6.getD j []).getD ri CBall.zero
        ((ts.drop (80 * j)).take 80).map fun t => uc.sub (ul.mulReal t)
      List.zipWith CBall.mul pN uF) ++
    ([(1, expNegs), (3, en3), (4, en4)].map fun (n, pN) =>
      let ri := resIdx n
      let vF := (List.range 6).flatMap fun j =>
        List.replicate 80 ((vC6.getD j []).getD ri CBall.zero)
      List.zipWith CBall.mul pN vF)
  ) fun cBasis =>
  cBasis.all fun colVec =>
    let sumL := ((List.range 6).map fun idx =>
      let m := lNodes.getD idx 7
      forceRBall (dotRe colVec (kL0.getD idx [])) fun d0 =>
      forceRBall (dotRe colVec (kL1.getD idx [])) fun d1 =>
      let k0 := d0.widen (3 * 10 ^ 8)
      let k1 := d1.widen (3 * 10 ^ 8)
      let b0 := sEntryBallWith invQ6 D6 m false k0 k1
      let b1 := sEntryBallWith invQ6 D6 m true k0 k1
      (b0.mid.natAbs + b0.rad) + (b1.mid.natAbs + b1.rad)).sum
    decide (sumL * 1000 < 88 * scale)



lemma checkPreFast_ok : checkPreFast = true := by decide +kernel
lemma checkDUV5_ok : checkDUV5 = true := by decide +kernel
lemma checkLmatV5_ok : checkLmatV5 = true := by decide +kernel


-- Shared small helper lemmas for the 3 soundness proofs
private lemma lNodes_getD_eq : ∀ idx : Fin 6, lNodes.getD idx.val 7 = (lNode ⟨idx.val, by omega⟩).val := by decide +kernel
private lemma lNode_val_le_16 : ∀ idx : Fin 6, (lNode ⟨idx.val, by omega⟩).val ≤ 16 := by decide +kernel
private lemma lDeriv_eq_decide : ∀ i : Fin 12, decide (6 ≤ i.val) = lDeriv i := by decide +kernel
private lemma lNode_mod6_eq : ∀ i : Fin 12, lNode ⟨i.val % 6, by omega⟩ = lNode i := by decide +kernel
private lemma eNodeList_props : ∀ n ∈ eNodeList, 0 < n ∧ n % 12 ∈ residues ∧ n ≤ 100 := by decide +kernel
private lemma eNodeList_length_eq : eNodeList.length = 48 := by decide

private lemma fin12_sum_pair (f : ℕ → Bool → ℕ) :
    (∑ i : Fin 12, f (i.val % 6) (decide (6 ≤ i.val))) =
      ((List.range 6).map fun idx => f idx false + f idx true).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.range_eq_range',
    show List.range' 0 6 = [0, 1, 2, 3, 4, 5] by rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  dsimp only [Fin.val_zero, Fin.val_succ]; norm_num only
  simp only [show decide False = false from rfl, show decide True = true from rfl]; ring

private lemma fin6_sum_eq_range6 (f : ℕ → ℕ) : (∑ i : Fin 6, f i.val) = ((List.range 6).map f).sum := by
  rw [Fin.sum_univ_def]; rfl

private lemma kernelMoment_zero_nat (m : ℕ) (t : ℝ) :
    kernelMoment 0 (m : ℝ) t = lambda t * Complex.exp (Complex.I * Real.pi * z t) ^ m := by
  unfold kernelMoment; rw [pow_zero, mul_one, ← Complex.exp_nat_mul]
  apply congrArg (lambda t * ·); apply congrArg Complex.exp; rw [Complex.ofReal_natCast]; ring

private lemma kernelMoment_one_nat (m : ℕ) (t : ℝ) :
    kernelMoment 1 (m : ℝ) t = (lambda t * (Complex.I * Real.pi * z t)) * Complex.exp (Complex.I * Real.pi * z t) ^ m := by
  unfold kernelMoment; rw [pow_one, ← Complex.exp_nat_mul]
  apply congrArg ((lambda t * (Complex.I * Real.pi * z t)) * ·); apply congrArg Complex.exp; rw [Complex.ofReal_natCast]; ring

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

lemma checkDUV5_sound (hpre : checkPreFast = true) (hdu : checkDUV5 = true) :
    (∀ j : Fin 6, (∑ i : Fin 6, |(if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) -
          S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))|) < (1 : ℝ) / 1000) ∧
    (∀ j : Fin 6, (∑ i : Fin 6, |(if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) +
          S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))|) < (1 : ℝ) / 1000) ∧
    (∀ (j : Fin 48 × Fin 2),
      (∑ i : Fin 6, |∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * S (columnVector (eNode j.1) (decide (j.2.val = 1))) (jNode k, jDeriv k)|) < (354 : ℝ) / 100 ∧
      (∑ i : Fin 6, |∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * S (columnVector (eNode j.1) (decide (j.2.val = 1))) (jNode k, jDeriv k)|) < (73 : ℝ) / 100) := by
  unfold checkPreFast at hpre; simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨hgridOk, hexp0Ok⟩, _⟩, hqOk⟩ := hpre
  unfold checkDUV5 at hdu
  have ⟨ph12, hph12_def, hf1⟩ := of_force_ex fCL_eq hdu; clear hdu
  have ⟨invQ6, hinvQ6_def, hf2⟩ := of_force_ex fRL_eq hf1; clear hf1
  have ⟨D6, hD6_def, hf3⟩ := of_force_ex fRL_eq hf2; clear hf2
  have ⟨uC6, huC6_def, hf4⟩ := of_force_ex fCLL_eq hf3; clear hf3
  have ⟨uL6, huL6_def, hf5⟩ := of_force_ex fCLL_eq hf4; clear hf4
  have ⟨vC6, hvC6_def, hf6⟩ := of_force_ex fCLL_eq hf5; clear hf5
  have ⟨puC6T, hpuC6T_def, hf7⟩ := of_force_ex fCLL_eq hf6; clear hf6
  have ⟨puL6T, hpuL6T_def, hf8⟩ := of_force_ex fCLL_eq hf7; clear hf7
  have ⟨pvC6T, hpvC6T_def, hf9⟩ := of_force_ex fCLL_eq hf8; clear hf8
  have ⟨nodes, hnodes_def, hf10⟩ := of_force_ex fRL_eq hf9; clear hf9
  have ⟨weights, hweights_def, hf11⟩ := of_force_ex fRL_eq hf10; clear hf10
  have ⟨ts, hts_def, hf12⟩ := of_force_ex fRL_eq hf11; clear hf11
  have ⟨ws, hws_def, hf13⟩ := of_force_ex fRL_eq hf12; clear hf12
  have ⟨lams, hlams_def, hf14⟩ := of_force_ex fCL_eq hf13; clear hf13
  have ⟨izPis, hizPis_def, hf15⟩ := of_force_ex fCL_eq hf14; clear hf14
  have ⟨expNeg0, hexpNeg0_def, hf16⟩ := of_force_ex fCL_eq hf15; clear hf15
  have ⟨en0_2, hen0_2_def, hf17⟩ := of_force_ex fCL_eq hf16; clear hf16
  have ⟨en0_3, hen0_3_def, hf18⟩ := of_force_ex fCL_eq hf17; clear hf17
  have ⟨en0_4, hen0_4_def, hf19⟩ := of_force_ex fCL_eq hf18; clear hf18
  have ⟨expZs, hexpZs_def, hf20⟩ := of_force_ex fCL_eq hf19; clear hf19
  have ⟨ez2, hez2_def, hf21⟩ := of_force_ex fCL_eq hf20; clear hf20
  have ⟨ez3, hez3_def, hf22⟩ := of_force_ex fCL_eq hf21; clear hf21
  have ⟨ez4, hez4_def, hf23⟩ := of_force_ex fCL_eq hf22; clear hf22
  have ⟨lamIz, hlamIz_def, hf24⟩ := of_force_ex fCL_eq hf23; clear hf23
  have ⟨wLams, hwLams_def, hf25⟩ := of_force_ex fCL_eq hf24; clear hf24
  have ⟨wLamIz, hwLamIz_def, hf26⟩ := of_force_ex fCL_eq hf25; clear hf25
  have ⟨wKC, hwKC_def, hf27⟩ := of_force_ex fCLL_eq hf26; clear hf26
  have ⟨twKC, htwKC_def, hf28⟩ := of_force_ex fCLL_eq hf27; clear hf27
  have ⟨kMat, hkMat_def, hf29⟩ := of_force_ex fCL3_eq hf28; clear hf28
  have ⟨tkMat, htkMat_def, hf30⟩ := of_force_ex fCL3_eq hf29; clear hf29
  have ⟨rowU80, hrowU80_def, hf31⟩ := of_force_ex fCL3_eq hf30; clear hf30
  have ⟨rowV80, hrowV80_def, hf32⟩ := of_force_ex fCL3_eq hf31; clear hf31
  have ⟨dCols, hdCols_def, hf33⟩ := of_force_ex fRLL_eq hf32; clear hf32
  rw [Bool.and_eq_true] at hf33; obtain ⟨hdef_ok, hu_ok⟩ := hf33
  subst hinvQ6_def hD6_def huC6_def huL6_def hvC6_def
  have hts_eq : ts = flatMap6x80 gridTBall := by rw [hts_def, hnodes_def]; exact ts_flatMap_eq
  have hws_eq : ws = flatMap6x80 (fun _ v => gridWBall v) := by rw [hws_def, hweights_def]; exact ws_flatMap_eq
  have hts_len : ts.length = 480 := by rw [hts_eq, flatMap6x80_length]
  have hws_len : ws.length = 480 := by rw [hws_eq, flatMap6x80_length]
  have hlam_len : lams.length = 480 := by rw [hlams_def, List.length_map, hts_len]
  have hiz_len : izPis.length = 480 := by rw [hizPis_def, List.length_map, hts_len]
  have hez_len : expZs.length = 480 := by rw [hexpZs_def, List.length_map, hiz_len]
  have hez2_len : ez2.length = 480 := by simp [hez2_def, hez_len]
  have hez3_len : ez3.length = 480 := by simp [hez3_def, hez2_len, hez_len]
  have hez4_len : ez4.length = 480 := by simp [hez4_def, hez3_len, hez_len]
  have hlamIz_len : lamIz.length = 480 := by simp [hlamIz_def, hlam_len, hiz_len]
  have hwLams_len : wLams.length = 480 := by simp [hwLams_def, hlam_len, hws_len]
  have hwLamIz_len : wLamIz.length = 480 := by simp [hwLamIz_def, hlamIz_len, hws_len]
  have hexpNeg0_eq : expNeg0 = (List.range 80).map fun v => ((itPiBall (gridTBall 0 v)).neg).expFast 2 := by
    rw [hexpNeg0_def, hts_eq, flatMap6x80_take80, List.map_map]; rfl
  have hen0_len : expNeg0.length = 80 := by simp [hexpNeg0_eq]
  have hen0_2_len : en0_2.length = 80 := by simp [hen0_2_def, hen0_len]
  have hen0_3_len : en0_3.length = 80 := by simp [hen0_3_def, hen0_2_len, hen0_len]
  have hen0_4_len : en0_4.length = 80 := by simp [hen0_4_def, hen0_3_len, hen0_len]
  have hen0_cont : ∀ v (hv : v < 80), (expNeg0[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v)) := by
    intro v hv; simp only [hexpNeg0_eq, List.getElem_map, List.getElem_range]; exact expNeg0_grid_contains hexp0Ok hv
  have hen0_2_cont : ∀ v (hv : v < 80), (en0_2[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ 2) := by
    intro v hv; simp only [hen0_2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hen0_cont v hv) (hen0_cont v hv)
  have hen0_3_cont : ∀ v (hv : v < 80), (en0_3[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ 3) := by
    intro v hv; simp only [hen0_3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hen0_2_cont v hv) (hen0_cont v hv)
  have hen0_4_cont : ∀ v (hv : v < 80), (en0_4[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ 4) := by
    intro v hv; simp only [hen0_4_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hen0_3_cont v hv) (hen0_cont v hv)
  have hlam_cont : ∀ i (hi : i < 480), (lams[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hlams_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact lamGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hiz_cont : ∀ i (hi : i < 480), (izPis[i]'(by omega)).Contains (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact izPiGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hlamIz_cont : ∀ i (hi : i < 480), (lamIz[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hlamIz_def, List.getElem_zipWith]; exact CBall.contains_mul (hlam_cont i hi) (hiz_cont i hi)
  have hwLams_cont : ∀ i (hi : i < 480), (wLams[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80)) * ((gridW (i % 80) : ℝ) : ℂ)) := by
    intro i hi; simp only [hwLams_def, List.getElem_zipWith, hws_eq, flatMap6x80_getElem _ i hi]
    exact CBall.contains_mulReal (hlam_cont i hi) (gridWBall_contains (i % 80))
  have hwLamIz_cont : ∀ i (hi : i < 480), (wLamIz[i]'(by omega)).Contains ((lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) * ((gridW (i % 80) : ℝ) : ℂ)) := by
    intro i hi; simp only [hwLamIz_def, List.getElem_zipWith, hws_eq, flatMap6x80_getElem _ i hi]
    exact CBall.contains_mulReal (hlamIz_cont i hi) (gridWBall_contains (i % 80))
  have hez_cont : ∀ i (hi : i < 480), (expZs[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hexpZs_def, hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]
    exact expFast6Opt_grid_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hez2_cont : ∀ i (hi : i < 480), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 2) := by
    intro i hi; simp only [hez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hez_cont i hi) (hez_cont i hi)
  have hez3_cont : ∀ i (hi : i < 480), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 3) := by
    intro i hi; simp only [hez3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hez2_cont i hi) (hez_cont i hi)
  have hez4_cont : ∀ i (hi : i < 480), (ez4[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 4) := by
    intro i hi; simp only [hez4_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hez3_cont i hi) (hez_cont i hi)
  have hwKC_cont : ∀ (mi : ℕ) (hmi : mi < 6),
      (wKC.getD mi []).length = 480 ∧
      ∀ i (hi : i < 480) (hir : i < (wKC.getD mi []).length), ((wKC.getD mi [])[i]'hir).Contains
        (((gridW (i % 80) : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT (i / 80) (i % 80))) := by
    intro mi hmi
    interval_cases mi
    · refine ⟨by simp [hwKC_def, hwLams_len, hez_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (0 : ℕ) % 3 = 0 by rfl, List.getD_cons_zero, List.getElem_zipWith, show (0 : ℕ) < 3 by decide, ite_true]
      rw [kernelMoment_zero_nat 1, pow_one]; convert CBall.contains_mul (hwLams_cont i hi) (hez_cont i hi) using 1; ring
    · refine ⟨by simp [hwKC_def, hwLams_len, hez3_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (1 : ℕ) % 3 = 1 by rfl, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith, show (1 : ℕ) < 3 by decide, ite_true]
      rw [kernelMoment_zero_nat 3]; convert CBall.contains_mul (hwLams_cont i hi) (hez3_cont i hi) using 1; ring
    · refine ⟨by simp [hwKC_def, hwLams_len, hez4_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (2 : ℕ) % 3 = 2 by rfl, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith, show (2 : ℕ) < 3 by decide, ite_true]
      rw [kernelMoment_zero_nat 4]; convert CBall.contains_mul (hwLams_cont i hi) (hez4_cont i hi) using 1; ring
    · refine ⟨by simp [hwKC_def, hwLamIz_len, hez_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (3 : ℕ) % 3 = 0 by rfl, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith, show ¬ (3 : ℕ) < 3 by decide, ite_false]
      rw [kernelMoment_one_nat 1, pow_one]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez_cont i hi) using 1; ring
    · refine ⟨by simp [hwKC_def, hwLamIz_len, hez3_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (4 : ℕ) % 3 = 1 by rfl, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith, show ¬ (4 : ℕ) < 3 by decide, ite_false]
      rw [kernelMoment_one_nat 3]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez3_cont i hi) using 1; ring
    · refine ⟨by simp [hwKC_def, hwLamIz_len, hez4_len], fun i hi _ => ?_⟩
      simp only [hwKC_def, cNodes, show (5 : ℕ) % 3 = 2 by rfl, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith, show ¬ (5 : ℕ) < 3 by decide, ite_false]
      rw [kernelMoment_one_nat 4]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez4_cont i hi) using 1; ring
  have hwKC_len : wKC.length = 6 := by simp [hwKC_def]
  have htwKC_len : twKC.length = 6 := by simp [htwKC_def, hwKC_len]
  have hkMat_len : kMat.length = 6 := by simp [hkMat_def, hwKC_len]
  have htkMat_len : tkMat.length = 6 := by simp [htkMat_def, htwKC_len]
  have hkMat_cont : ∀ (mi : ℕ) (hmi : mi < 6),
      (kMat[mi]'(by omega)).length = 80 ∧
      ∀ v (hv : v < 80) (hvr : v < (kMat[mi]'(by omega)).length),
        ((kMat[mi]'(by omega))[v]'hvr).length = 6 ∧
        ∀ j (hj : j < 6) (hjr : j < ((kMat[mi]'(by omega))[v]'hvr).length),
          (((kMat[mi]'(by omega))[v]'hvr)[j]'hjr).Contains
            (((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j v)) := by
    intro mi hmi
    have hw_mi := hwKC_cont mi hmi
    have hw_eq : wKC.getD mi [] = wKC[mi]'(by omega) := List.getD_eq_getElem wKC [] (by omega)
    rw [hw_eq] at hw_mi
    have htr := transpose6x80_spec hw_mi.1
    simp only [hkMat_def, List.getElem_map]
    refine ⟨htr.1, fun v hv hvr => ⟨(htr.2 v hv hvr).1, fun j hj hjr => ?_⟩⟩
    rw [(htr.2 v hv hvr).2 j hj hjr]
    have hidx : 80 * j + v < 480 := by omega
    have hq : (80 * j + v) / 80 = j := by omega
    have hr : (80 * j + v) % 80 = v := by omega
    have h1 := hw_mi.2 (80 * j + v) hidx (by rw [hw_mi.1]; exact hidx)
    rwa [hq, hr] at h1
  have htwKC_cont : ∀ (mi : ℕ) (hmi : mi < 6),
      (twKC[mi]'(by omega)).length = 480 ∧
      ∀ i (hi : i < 480) (hir : i < (twKC[mi]'(by omega)).length), ((twKC[mi]'(by omega))[i]'hir).Contains
        (((gridW (i % 80) : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT (i / 80) (i % 80)) * (gridT (i / 80) (i % 80) : ℂ)) := by
    intro mi hmi
    have hw_mi := hwKC_cont mi hmi
    have hw_eq : wKC.getD mi [] = wKC[mi]'(by omega) := List.getD_eq_getElem wKC [] (by omega)
    rw [hw_eq] at hw_mi
    simp only [htwKC_def, List.getElem_map]
    refine ⟨by rw [List.length_zipWith, hw_mi.1, hts_len, min_self], fun i hi _ => ?_⟩
    simp only [List.getElem_zipWith, hts_eq, flatMap6x80_getElem _ i hi]
    exact CBall.contains_mulReal (hw_mi.2 i hi (by rw [hw_mi.1]; exact hi)) (gridTBall_contains (i / 80) (i % 80))
  have htkMat_cont : ∀ (mi : ℕ) (hmi : mi < 6),
      (tkMat[mi]'(by omega)).length = 80 ∧
      ∀ v (hv : v < 80) (hvr : v < (tkMat[mi]'(by omega)).length),
        ((tkMat[mi]'(by omega))[v]'hvr).length = 6 ∧
        ∀ j (hj : j < 6) (hjr : j < ((tkMat[mi]'(by omega))[v]'hvr).length),
          (((tkMat[mi]'(by omega))[v]'hvr)[j]'hjr).Contains
            (((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j v) * (gridT j v : ℂ)) := by
    intro mi hmi
    have htw := htwKC_cont mi hmi
    have htr := transpose6x80_spec htw.1
    simp only [htkMat_def, List.getElem_map]
    refine ⟨htr.1, fun v hv hvr => ⟨(htr.2 v hv hvr).1, fun j hj hjr => ?_⟩⟩
    rw [(htr.2 v hv hvr).2 j hj hjr]
    have hidx : 80 * j + v < 480 := by omega
    have hq : (80 * j + v) / 80 = j := by omega
    have hr : (80 * j + v) % 80 = v := by omega
    have h1 := htw.2 (80 * j + v) hidx (by rw [htw.1]; exact hidx)
    rwa [hq, hr] at h1
  have hph12_get : ∀ m, m < 12 → ph12.getD m CBall.one = phase12Ball m := by
    intro m hm; rw [hph12_def, List.getD_eq_getElem _ _ (by simp; exact hm)]; simp
  have hpuT_c : ∀ (n : Node),
      (puC6T.getD (resIdx n.val) []).length = 6 ∧ (puL6T.getD (resIdx n.val) []).length = 6 ∧ (pvC6T.getD (resIdx n.val) []).length = 6 ∧
      ∀ j (hj : j < 6) (h1 : j < (puC6T.getD (resIdx n.val) []).length)
          (h2 : j < (puL6T.getD (resIdx n.val) []).length) (h3 : j < (pvC6T.getD (resIdx n.val) []).length),
        ((puC6T.getD (resIdx n.val) [])[j]'h1).Contains
          (Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val))) ∧
        ((puL6T.getD (resIdx n.val) [])[j]'h2).Contains
          (Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
            (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val))) ∧
        ((pvC6T.getD (resIdx n.val) [])[j]'h3).Contains
          (Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
            (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val))) := by
    intro n
    have hri := resIdx_lt n.prop.2
    have hrm : residueList.getD (resIdx n.val) 0 = n.val % 12 := by
      rw [residueList_getD_eq _ hri, residueList_resIdx n.prop.2]
    have h1 : puC6T.getD (resIdx n.val) [] = (List.range 6).map fun j =>
        (ph12.getD ((12 - (j * (n.val % 12)) % 12) % 12) CBall.one).mul ((uConst6x6.getD j []).getD (resIdx n.val) CBall.zero) := by
      rw [hpuC6T_def, List.getD_eq_getElem _ _ (by simp; exact hri)]
      simp only [List.getElem_map, List.getElem_range, hrm]
    have h2 : puL6T.getD (resIdx n.val) [] = (List.range 6).map fun j =>
        (ph12.getD ((12 - (j * (n.val % 12)) % 12) % 12) CBall.one).mul ((uLin6x6.getD j []).getD (resIdx n.val) CBall.zero) := by
      rw [hpuL6T_def, List.getD_eq_getElem _ _ (by simp; exact hri)]
      simp only [List.getElem_map, List.getElem_range, hrm]
    have h3 : pvC6T.getD (resIdx n.val) [] = (List.range 6).map fun j =>
        (ph12.getD ((12 - (j * (n.val % 12)) % 12) % 12) CBall.one).mul ((vConst6x6.getD j []).getD (resIdx n.val) CBall.zero) := by
      rw [hpvC6T_def, List.getD_eq_getElem _ _ (by simp; exact hri)]
      simp only [List.getElem_map, List.getElem_range, hrm]
    refine ⟨by rw [h1]; simp, by rw [h2]; simp, by rw [h3]; simp, fun j hj _ _ _ => ?_⟩
    simp only [h1, h2, h3, List.getElem_map, List.getElem_range]
    rw [hph12_get _ (Nat.mod_lt _ (by omega))]
    unfold uConst6x6 uLin6x6 vConst6x6
    rw [map_piece_res_getD uConstBall n.prop.2 hj, map_piece_res_getD uLinBall n.prop.2 hj, map_piece_res_getD vConstBall n.prop.2 hj]
    exact ⟨CBall.contains_mul (phase12_neg_mul_contains j _) (uConstBall_contains n.val j),
           CBall.contains_mul (phase12_neg_mul_contains j _) (uLinBall_contains n.val j),
           CBall.contains_mul (phase12_neg_mul_contains j _) (vConstBall_contains n.val j)⟩
  have hsum6_zip : ∀ (f g : ℕ → ℂ),
      (List.zipWith (· * ·) ((List.range 6).map f) ((List.range 6).map g)).sum = ∑ j : Fin 6, f j.val * g j.val := by
    intro f g
    have hzip : List.zipWith (· * ·) ((List.range 6).map f) ((List.range 6).map g) = (List.range 6).map (fun j => f j * g j) := by
      apply List.ext_getElem (by simp); intro i _ _; simp [List.getElem_map]
    have hs : ∀ k (h : ℕ → ℂ), ((List.range k).map h).sum = ∑ j ∈ Finset.range k, h j := by
      intro k h; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]
    rw [hzip, hs 6, ← Fin.sum_univ_eq_sum_range]
  have hrowU80 : ∀ n : Node, ∀ mi (hmi : mi < 6),
      let r := (rowU80.getD (resIdx n.val) []).getD mi []
      r.length = 80 ∧ ∀ v (hv : v < 80) (hvr : v < r.length), (r[v]'hvr).Contains
        (∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
          (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            ((l : ℂ) / 6 - gridT j.val v) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
          ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j.val v)) := by
    intro n mi hmi
    have hri := resIdx_lt n.prop.2
    have hpu := hpuT_c n
    have hk := hkMat_cont mi hmi; have htk := htkMat_cont mi hmi
    have hreq : (rowU80.getD (resIdx n.val) []).getD mi [] =
        List.zipWith (fun kv tkv => dotCSub (puC6T.getD (resIdx n.val) []) kv (puL6T.getD (resIdx n.val) []) tkv)
          (kMat[mi]'(by omega)) (tkMat[mi]'(by omega)) := by
      rw [List.getD_eq_getElem rowU80 [] (by simp [hrowU80_def]; exact hri)]
      simp only [hrowU80_def, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ [] (by simp [hkMat_len, htkMat_len]; exact hmi)]
      simp only [List.getElem_zipWith]
    rw [hreq]
    refine ⟨by rw [List.length_zipWith, hk.1, htk.1, min_self], fun v hv _ => ?_⟩
    simp only [List.getElem_zipWith]
    have hkv := hk.2 v hv (by rw [hk.1]; exact hv)
    have htkv := htk.2 v hv (by rw [htk.1]; exact hv)
    have hdot := dotCSub_contains
      (u1 := puC6T.getD (resIdx n.val) []) (v1 := (kMat[mi]'(by omega))[v]'(by rw [hk.1]; exact hv))
      (u2 := puL6T.getD (resIdx n.val) []) (v2 := (tkMat[mi]'(by omega))[v]'(by rw [htk.1]; exact hv))
      (z1 := (List.range 6).map fun j => Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, ((l : ℂ) / 6) * Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)))
      (w1 := (List.range 6).map fun j => ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j v))
      (z2 := (List.range 6).map fun j => Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
        (-2 * (Real.pi : ℂ) ^ 2 * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)))
      (w2 := (List.range 6).map fun j => ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j v) * (gridT j v : ℂ))
      (by rw [hpu.1]; simp) (by rw [hkv.1]; simp) (by rw [hpu.1, hkv.1])
      (by rw [hpu.2.1]; simp) (by rw [htkv.1]; simp) (by rw [hpu.2.1, htkv.1])
      (fun j hj => by
        have hj6 : j < 6 := by rw [hpu.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]
        exact (hpu.2.2.2 j hj6 hj (by rw [hpu.2.1]; exact hj6) (by rw [hpu.2.2.1]; exact hj6)).1)
      (fun j hj => by
        have hj6 : j < 6 := by rw [hkv.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]; exact hkv.2 j hj6 hj)
      (fun j hj => by
        have hj6 : j < 6 := by rw [hpu.2.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]
        exact (hpu.2.2.2 j hj6 (by rw [hpu.1]; exact hj6) hj (by rw [hpu.2.2.1]; exact hj6)).2.1)
      (fun j hj => by
        have hj6 : j < 6 := by rw [htkv.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]; exact htkv.2 j hj6 hj)
    rw [hsum6_zip, hsum6_zip, ← Finset.sum_sub_distrib] at hdot
    convert hdot using 1
    apply Finset.sum_congr rfl; intro j _
    rw [← uConst_sub_t_uLin n.val j.val (gridT j.val v)]; ring
  have hrowV80 : ∀ n : Node, ∀ mi (hmi : mi < 6),
      let r := (rowV80.getD (resIdx n.val) []).getD mi []
      r.length = 80 ∧ ∀ v (hv : v < 80) (hvr : v < r.length), (r[v]'hvr).Contains
        (∑ j : Fin 6, Complex.exp (-Complex.I * Real.pi * ((j.val * (n.val % 12) : ℕ) : ℝ) / 6) *
          (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j.val + 1) 6,
            Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)) *
          ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j.val v)) := by
    intro n mi hmi
    have hri := resIdx_lt n.prop.2
    have hpu := hpuT_c n
    have hk := hkMat_cont mi hmi
    have hreq : (rowV80.getD (resIdx n.val) []).getD mi [] =
        (kMat[mi]'(by omega)).map fun kv => dotC (pvC6T.getD (resIdx n.val) []) kv := by
      rw [List.getD_eq_getElem rowV80 [] (by simp [hrowV80_def]; exact hri)]
      simp only [hrowV80_def, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ [] (by simp [hkMat_len]; exact hmi)]
      simp only [List.getElem_map]
    rw [hreq]
    refine ⟨by rw [List.length_map, hk.1], fun v hv _ => ?_⟩
    simp only [List.getElem_map]
    have hkv := hk.2 v hv (by rw [hk.1]; exact hv)
    have hdot := dotC_contains
      (xs := pvC6T.getD (resIdx n.val) []) (ys := (kMat[mi]'(by omega))[v]'(by rw [hk.1]; exact hv))
      (zs := (List.range 6).map fun j => Complex.exp (-Complex.I * Real.pi * ((j * (n.val % 12) : ℕ) : ℝ) / 6) *
        (2 * Complex.I * Real.pi * ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (Complex.I * Real.pi * (l : ℂ) / 6 * n.val)))
      (ws := (List.range 6).map fun j => ((gridW v : ℝ) : ℂ) * kernelMoment (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1) (gridT j v))
      (by rw [hpu.2.2.1]; simp) (by rw [hkv.1]; simp) (by rw [hpu.2.2.1, hkv.1])
      (fun j hj => by
        have hj6 : j < 6 := by rw [hpu.2.2.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]
        exact (hpu.2.2.2 j hj6 (by rw [hpu.1]; exact hj6) (by rw [hpu.2.1]; exact hj6) hj).2.2)
      (fun j hj => by
        have hj6 : j < 6 := by rw [hkv.1] at hj; exact hj
        simp only [List.getElem_map, List.getElem_range]; exact hkv.2 j hj6 hj)
    rw [hsum6_zip] at hdot
    convert hdot using 1; apply Finset.sum_congr rfl; intro j _; ring
  -- Dmat + defectplus + defectminus
  have hdCol_cont : ∀ j : Fin 6,
      (dCols.getD j.val []).length = 6 ∧ ∀ k : Fin 6, ((dCols.getD j.val []).getD k.val RBall.zero).Contains (S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k)) := by
    have hKgen : ∀ (n : Node) (hn : n.val ≤ 100) (d : Bool) (pN : List CBall) (hlen : pN.length = 80)
        (hpN : ∀ v (hv : v < 80), (pN[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ n.val))
        (mi : ℕ) (hmi : mi < 6),
        ((dotRe pN (((if d then rowV80 else rowU80).getD (resIdx n.val) []).getD mi [])).widen (3 * 10 ^ 8)).Contains
          (K (positiveData (columnVector n d)) (if mi < 3 then 0 else 1) (cNodes.getD (mi % 3) 1)) := by
      intro n hn d pN hlen hpN mi hmi
      have hmi_le : (if mi < 3 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have hm16 : cNodes.getD (mi % 3) 1 ≤ 16 := by
        have : mi % 3 = 0 ∨ mi % 3 = 1 ∨ mi % 3 = 2 := by omega
        rcases this with h | h | h <;> simp [cNodes, h]
      cases d
      · have hri := hrowU80 n mi hmi
        simp only [Bool.false_eq_true, ite_false]
        exact K_column_dotRe80_contains (d := false) hn hm16 hmi_le hlen hri.1 hpN
          (fun v hv => by simpa only [Bool.false_eq_true, ite_false] using hri.2 v hv (by rw [hri.1]; exact hv))
      · have hri := hrowV80 n mi hmi
        simp only [ite_true]
        exact K_column_dotRe80_contains (d := true) hn hm16 hmi_le hlen hri.1 hpN
          (fun v hv => by simpa only [ite_true] using hri.2 v hv (by rw [hri.1]; exact hv))
    have h1_pN : ∀ v (hv : v < 80), (expNeg0[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ node1.val) := by
      intro v hv; simpa [node1] using hen0_cont v hv
    have hdCol_one : ∀ (n : Node) (hn : n.val ≤ 100) (d : Bool) (pN : List CBall) (hlen : pN.length = 80)
        (hpN : ∀ v (hv : v < 80), (pN[v]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT 0 v) ^ n.val)),
        let rows := (if d then rowV80 else rowU80).getD (resIdx n.val) []
        let k0_1 := (dotRe pN (rows.getD 0 [])).widen (3 * 10 ^ 8)
        let k0_3 := (dotRe pN (rows.getD 1 [])).widen (3 * 10 ^ 8)
        let k0_4 := (dotRe pN (rows.getD 2 [])).widen (3 * 10 ^ 8)
        let k1_1 := (dotRe pN (rows.getD 3 [])).widen (3 * 10 ^ 8)
        let k1_3 := (dotRe pN (rows.getD 4 [])).widen (3 * 10 ^ 8)
        let k1_4 := (dotRe pN (rows.getD 5 [])).widen (3 * 10 ^ 8)
        let col := [sEntryBallWith invQ6List D6List 1 false k0_1 k1_1, sEntryBallWith invQ6List D6List 3 false k0_3 k1_3, sEntryBallWith invQ6List D6List 4 false k0_4 k1_4,
                    sEntryBallWith invQ6List D6List 1 true k0_1 k1_1, sEntryBallWith invQ6List D6List 3 true k0_3 k1_3, sEntryBallWith invQ6List D6List 4 true k0_4 k1_4]
        col.length = 6 ∧ ∀ k : Fin 6, (col.getD k.val RBall.zero).Contains (S (columnVector n d) (jNode k, jDeriv k)) := by
      intro n hn d pN hlen hpN; dsimp only; refine ⟨rfl, fun k => ?_⟩
      fin_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node1) (d := d) (e := false) (hKgen n hn d pN hlen hpN 0 (by omega)) (hKgen n hn d pN hlen hpN 3 (by omega))
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node3) (d := d) (e := false) (hKgen n hn d pN hlen hpN 1 (by omega)) (hKgen n hn d pN hlen hpN 4 (by omega))
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node4) (d := d) (e := false) (hKgen n hn d pN hlen hpN 2 (by omega)) (hKgen n hn d pN hlen hpN 5 (by omega))
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node1) (d := d) (e := true) (hKgen n hn d pN hlen hpN 0 (by omega)) (hKgen n hn d pN hlen hpN 3 (by omega))
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node3) (d := d) (e := true) (hKgen n hn d pN hlen hpN 1 (by omega)) (hKgen n hn d pN hlen hpN 4 (by omega))
      · rw [sEntryBallWith_eq (by decide)]; exact sEntryBall_contains hqOk (n := n) (m := node4) (d := d) (e := true) (hKgen n hn d pN hlen hpN 2 (by omega)) (hKgen n hn d pN hlen hpN 5 (by omega))
    intro j
    fin_cases j <;> simp only [hdCols_def, forceRBall_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
    · exact hdCol_one node1 (by decide) false expNeg0 hen0_len h1_pN
    · exact hdCol_one node3 (by decide) false en0_3 hen0_3_len hen0_3_cont
    · exact hdCol_one node4 (by decide) false en0_4 hen0_4_len hen0_4_cont
    · exact hdCol_one node1 (by decide) true expNeg0 hen0_len h1_pN
    · exact hdCol_one node3 (by decide) true en0_3 hen0_3_len hen0_3_cont
    · exact hdCol_one node4 (by decide) true en0_4 hen0_4_len hen0_4_cont
  have hdef_plus : ∀ j : Fin 6, (∑ i : Fin 6, |(if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) -
          S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))|) < (1 : ℝ) / 1000 := by
    intro j
    have hj := List.all_eq_true.mp hdef_ok j.val (List.mem_range.mpr j.isLt)
    simp only [fRL_eq, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hd := hdCol_cont j
    set dCol := dCols.getD j.val []
    set aPCol := (List.range 6).map fun k =>
      if k = j.val then RBall.one.sub (dCol.getD k RBall.zero) else (dCol.getD k RBall.zero).neg
    have haP : ∀ k : Fin 6, (aPCol.getD k.val RBall.zero).Contains
        ((if k = j then (1 : ℝ) else 0) - S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k)) := by
      intro k; rw [List.getD_eq_getElem _ _ (by simp [aPCol])]; simp only [aPCol, List.getElem_map, List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]; exact RBall.contains_sub RBall.contains_one (hd.2 k)
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp only [hne, hkj, ite_false, zero_sub]; exact RBall.contains_neg (hd.2 k)
    rw [show (1 : ℝ) / 1000 = ((1 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) by norm_num]
    apply fin_sum_abs_lt_of_rball (bs := fun i : Fin 6 =>
        let wa := intDotRBall (WplusRowsList.getD i.val []) aPCol
        if i.val = j.val then RBall.one.sub wa else wa.neg)
      (fun i => by
        have hwr : WplusRowsList.getD i.val [] = (List.finRange 6).map (WplusInt i) := by
          rw [List.getD_eq_getElem _ _ (by simp [WplusRowsList])]; simp [WplusRowsList]
        have hwa : (intDotRBall (WplusRowsList.getD i.val []) aPCol).Contains
            (∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) -
              S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))) := by
          rw [hwr]; exact intDotRBall_contains (by simp [aPCol]) haP
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; exact RBall.contains_sub RBall.contains_one hwa
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp only [hne, hij, ite_false, zero_sub]; exact RBall.contains_neg hwa)
      (by norm_num : 0 < 1000)
    rw [fin6_sum_eq_range6 (fun i => let wa := intDotRBall (WplusRowsList.getD i []) aPCol
      let b := if i = j.val then RBall.one.sub wa else wa.neg; b.mid.natAbs + b.rad)]
    simpa only [one_mul] using hj.1
  have hdef_minus : ∀ j : Fin 6, (∑ i : Fin 6, |(if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) +
          S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))|) < (1 : ℝ) / 1000 := by
    intro j
    have hj := List.all_eq_true.mp hdef_ok j.val (List.mem_range.mpr j.isLt)
    simp only [fRL_eq, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hd := hdCol_cont j
    set dCol := dCols.getD j.val []
    set aMCol := (List.range 6).map fun k =>
      if k = j.val then RBall.one.add (dCol.getD k RBall.zero) else dCol.getD k RBall.zero
    have haM : ∀ k : Fin 6, (aMCol.getD k.val RBall.zero).Contains
        ((if k = j then (1 : ℝ) else 0) + S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k)) := by
      intro k; rw [List.getD_eq_getElem _ _ (by simp [aMCol])]; simp only [aMCol, List.getElem_map, List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]; exact RBall.contains_add RBall.contains_one (hd.2 k)
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp only [hne, hkj, ite_false, zero_add]; exact hd.2 k
    rw [show (1 : ℝ) / 1000 = ((1 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) by norm_num]
    apply fin_sum_abs_lt_of_rball (bs := fun i : Fin 6 =>
        let wa := intDotRBall (WminusRowsList.getD i.val []) aMCol
        if i.val = j.val then RBall.one.sub wa else wa.neg)
      (fun i => by
        have hwr : WminusRowsList.getD i.val [] = (List.finRange 6).map (WminusInt i) := by
          rw [List.getD_eq_getElem _ _ (by simp [WminusRowsList])]; simp [WminusRowsList]
        have hwa : (intDotRBall (WminusRowsList.getD i.val []) aMCol).Contains
            (∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * ((if k = j then (1 : ℝ) else 0) +
              S (columnVector (jNode j) (jDeriv j)) (jNode k, jDeriv k))) := by
          rw [hwr]; exact intDotRBall_contains (by simp [aMCol]) haM
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; exact RBall.contains_sub RBall.contains_one hwa
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp only [hne, hij, ite_false, zero_sub]; exact RBall.contains_neg hwa)
      (by norm_num : 0 < 1000)
    rw [fin6_sum_eq_range6 (fun i => let wa := intDotRBall (WminusRowsList.getD i []) aMCol
      let b := if i = j.val then RBall.one.sub wa else wa.neg; b.mid.natAbs + b.rad)]
    simpa only [one_mul] using hj.2
  have hU_ok : ∀ (j : Fin 48 × Fin 2),
      (∑ i : Fin 6, |∑ k : Fin 6, ((WplusInt i k : ℝ) / 10000) * S (columnVector (eNode j.1) (decide (j.2.val = 1))) (jNode k, jDeriv k)|) < (354 : ℝ) / 100 ∧
      (∑ i : Fin 6, |∑ k : Fin 6, ((WminusInt i k : ℝ) / 10000) * S (columnVector (eNode j.1) (decide (j.2.val = 1))) (jNode k, jDeriv k)|) < (73 : ℝ) / 100 := by
    have hgo := checkUCols80Go_sound hqOk hen0_len hen0_2_len hen0_3_len hen0_cont hen0_2_cont hen0_3_cont
      hrowU80 hrowV80 eNodeList 4 en0_4 eNodeList_sorted eNodeList_props hen0_4_len hen0_4_cont hu_ok
    intro j
    have hmem : (eNode j.1).val ∈ eNodeList := by
      have hget := eNodeList_eq_eNode j.1
      rw [← hget, List.getD_eq_getElem _ _ (by rw [eNodeList_length_eq]; exact j.1.isLt)]
      exact List.getElem_mem _
    exact hgo (eNode j.1) hmem (decide (j.2.val = 1))
  exact ⟨hdef_plus, hdef_minus, hU_ok⟩

lemma checkLmatV5_sound (hpre : checkPreFast = true) (hlmat : checkLmatV5 = true) :
    ∀ j : Fin 6, (∑ i : Fin 12, |S (columnVector (jNode j) (jDeriv j)) (lNode i, lDeriv i)|) < (88 : ℝ) / 1000 := by
  unfold checkPreFast at hpre; simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨hgridOk, hexp0Ok⟩, _⟩, hqOk⟩ := hpre
  unfold checkLmatV5 at hlmat
  have ⟨ph12, hph12_def, hf1⟩ := of_force_ex fCL_eq hlmat; clear hlmat
  have ⟨invQ6, hinvQ6_def, hf2⟩ := of_force_ex fRL_eq hf1; clear hf1
  have ⟨D6, hD6_def, hf3⟩ := of_force_ex fRL_eq hf2; clear hf2
  have ⟨uC6, huC6_def, hf4⟩ := of_force_ex fCLL_eq hf3; clear hf3
  have ⟨uL6, huL6_def, hf5⟩ := of_force_ex fCLL_eq hf4; clear hf4
  have ⟨vC6, hvC6_def, hf6⟩ := of_force_ex fCLL_eq hf5; clear hf5
  have ⟨nodes, hnodes_def, hf7⟩ := of_force_ex fRL_eq hf6; clear hf6
  have ⟨weights, hweights_def, hf8⟩ := of_force_ex fRL_eq hf7; clear hf7
  have ⟨ts, hts_def, hf9⟩ := of_force_ex fRL_eq hf8; clear hf8
  have ⟨ws, hws_def, hf10⟩ := of_force_ex fRL_eq hf9; clear hf9
  have ⟨lams, hlams_def, hf11⟩ := of_force_ex fCL_eq hf10; clear hf10
  have ⟨izPis, hizPis_def, hf12⟩ := of_force_ex fCL_eq hf11; clear hf11
  have ⟨expNeg0, hexpNeg0_def, hf13⟩ := of_force_ex fCL_eq hf12; clear hf12
  have ⟨expNegs, hexpNegs_def, hf14⟩ := of_force_ex fCL_eq hf13; clear hf13
  have ⟨en2, hen2_def, hf15⟩ := of_force_ex fCL_eq hf14; clear hf14
  have ⟨en3, hen3_def, hf16⟩ := of_force_ex fCL_eq hf15; clear hf15
  have ⟨en4, hen4_def, hf17⟩ := of_force_ex fCL_eq hf16; clear hf16
  have ⟨expZs, hexpZs_def, hf18⟩ := of_force_ex fCL_eq hf17; clear hf17
  have ⟨ez2, hez2_def, hf19⟩ := of_force_ex fCL_eq hf18; clear hf18
  have ⟨ez3, hez3_def, hf20⟩ := of_force_ex fCL_eq hf19; clear hf19
  have ⟨ez4, hez4_def, hf21⟩ := of_force_ex fCL_eq hf20; clear hf20
  have ⟨ez7, hez7_def, hf22⟩ := of_force_ex fCL_eq hf21; clear hf21
  have ⟨ez9, hez9_def, hf23⟩ := of_force_ex fCL_eq hf22; clear hf22
  have ⟨ez12, hez12_def, hf24⟩ := of_force_ex fCL_eq hf23; clear hf23
  have ⟨ez13, hez13_def, hf25⟩ := of_force_ex fCL_eq hf24; clear hf24
  have ⟨ez15, hez15_def, hf26⟩ := of_force_ex fCL_eq hf25; clear hf25
  have ⟨ez16, hez16_def, hf27⟩ := of_force_ex fCL_eq hf26; clear hf26
  have ⟨lamIz, hlamIz_def, hf28⟩ := of_force_ex fCL_eq hf27; clear hf27
  have ⟨wLams, hwLams_def, hf29⟩ := of_force_ex fCL_eq hf28; clear hf28
  have ⟨wLamIz, hwLamIz_def, hf30⟩ := of_force_ex fCL_eq hf29; clear hf29
  have ⟨kL0, hkL0_def, hf31⟩ := of_force_ex fCLL_eq hf30; clear hf30
  have ⟨kL1, hkL1_def, hf32⟩ := of_force_ex fCLL_eq hf31; clear hf31
  have ⟨cBasis, hcBasis_def, hl_ok⟩ := of_force_ex fCLL_eq hf32; clear hf32
  subst hinvQ6_def hD6_def huC6_def huL6_def hvC6_def
  have hts_eq : ts = flatMap6x80 gridTBall := by rw [hts_def, hnodes_def]; exact ts_flatMap_eq
  have hws_eq : ws = flatMap6x80 (fun _ v => gridWBall v) := by rw [hws_def, hweights_def]; exact ws_flatMap_eq
  have hts_len : ts.length = 480 := by rw [hts_eq, flatMap6x80_length]
  have hws_len : ws.length = 480 := by rw [hws_eq, flatMap6x80_length]
  have hlam_len : lams.length = 480 := by rw [hlams_def, List.length_map, hts_len]
  have hiz_len : izPis.length = 480 := by rw [hizPis_def, List.length_map, hts_len]
  have hez_len : expZs.length = 480 := by rw [hexpZs_def, List.length_map, hiz_len]
  have hez2_len : ez2.length = 480 := by simp [hez2_def, hez_len]
  have hez3_len : ez3.length = 480 := by simp [hez3_def, hez2_len, hez_len]
  have hez4_len : ez4.length = 480 := by simp [hez4_def, hez3_len, hez_len]
  have hez7_len : ez7.length = 480 := by simp [hez7_def, hez4_len, hez3_len]
  have hez9_len : ez9.length = 480 := by simp [hez9_def, hez7_len, hez2_len]
  have hez12_len : ez12.length = 480 := by simp [hez12_def, hez9_len, hez3_len]
  have hez13_len : ez13.length = 480 := by simp [hez13_def, hez12_len, hez_len]
  have hez15_len : ez15.length = 480 := by simp [hez15_def, hez13_len, hez2_len]
  have hez16_len : ez16.length = 480 := by simp [hez16_def, hez15_len, hez_len]
  have hlamIz_len : lamIz.length = 480 := by simp [hlamIz_def, hlam_len, hiz_len]
  have hwLams_len : wLams.length = 480 := by simp [hwLams_def, hlam_len, hws_len]
  have hwLamIz_len : wLamIz.length = 480 := by simp [hwLamIz_def, hlamIz_len, hws_len]
  have hexpNeg0_eq : expNeg0 = (List.range 80).map fun v => expNeg0Ball v := by
    rw [hexpNeg0_def, hts_eq, flatMap6x80_take80, List.map_map]; rfl
  have hexpNeg_eq : expNegs = flatMap6x80 expNegGridBall := by
    rw [hexpNegs_def, hexpNeg0_eq]; unfold flatMap6x80
    exact list_flatMap_congr fun j _ => by
      have hsh : ph12.getD ((12 - j) % 12) CBall.one = phase12Ball ((12 - j) % 12) := by
        rw [hph12_def, List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by omega))]; simp
      dsimp only; rw [hsh, List.map_map]; rfl
  have hen_len : expNegs.length = 480 := by rw [hexpNeg_eq, flatMap6x80_length]
  have hen2_len : en2.length = 480 := by simp [hen2_def, hen_len]
  have hen3_len : en3.length = 480 := by simp [hen3_def, hen2_len, hen_len]
  have hen4_len : en4.length = 480 := by simp [hen4_def, hen3_len, hen_len]
  have hen_cont : ∀ i (hi : i < 480), (expNegs[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hexpNeg_eq, flatMap6x80_getElem _ i hi]; exact expNegGridBall_contains hexp0Ok (by omega) (Nat.mod_lt _ (by omega))
  have hen2_cont : ∀ i (hi : i < 480), (en2[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) ^ 2) := by
    intro i hi; simp only [hen2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hen_cont i hi) (hen_cont i hi)
  have hen3_cont : ∀ i (hi : i < 480), (en3[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) ^ 3) := by
    intro i hi; simp only [hen3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hen2_cont i hi) (hen_cont i hi)
  have hen4_cont : ∀ i (hi : i < 480), (en4[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) ^ 4) := by
    intro i hi; simp only [hen4_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hen3_cont i hi) (hen_cont i hi)
  have hlam_cont : ∀ i (hi : i < 480), (lams[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hlams_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]; exact lamGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hiz_cont : ∀ i (hi : i < 480), (izPis[i]'(by omega)).Contains (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]; exact izPiGridBall_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hlamIz_cont : ∀ i (hi : i < 480), (lamIz[i]'(by omega)).Contains (lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hlamIz_def, List.getElem_zipWith]; exact CBall.contains_mul (hlam_cont i hi) (hiz_cont i hi)
  have hwLams_cont : ∀ i (hi : i < 480), (wLams[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * lambda (gridT (i / 80) (i % 80))) := by
    intro i hi; simp only [hwLams_def, List.getElem_zipWith, hws_eq, flatMap6x80_getElem _ i hi]
    convert CBall.contains_mulReal (hlam_cont i hi) (gridWBall_contains (i % 80)) using 1; ring
  have hwLamIz_cont : ∀ i (hi : i < 480), (wLamIz[i]'(by omega)).Contains (((gridW (i % 80) : ℝ) : ℂ) * (lambda (gridT (i / 80) (i % 80)) * (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))))) := by
    intro i hi; simp only [hwLamIz_def, List.getElem_zipWith, hws_eq, flatMap6x80_getElem _ i hi]
    convert CBall.contains_mulReal (hlamIz_cont i hi) (gridWBall_contains (i % 80)) using 1; ring
  have hez_cont : ∀ i (hi : i < 480), (expZs[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80)))) := by
    intro i hi; simp only [hexpZs_def, hizPis_def, List.getElem_map, hts_eq, flatMap6x80_getElem _ i hi]; exact expFast6Opt_grid_contains hgridOk (by omega) (Nat.mod_lt _ (by omega))
  have hez2_c : ∀ i (hi : i < 480), (ez2[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 2) := by
    intro i hi; simp only [hez2_def, List.getElem_zipWith, sq]; exact CBall.contains_mul (hez_cont i hi) (hez_cont i hi)
  have hez3_c : ∀ i (hi : i < 480), (ez3[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 3) := by
    intro i hi; simp only [hez3_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hez2_c i hi) (hez_cont i hi)
  have hez4_c : ∀ i (hi : i < 480), (ez4[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 4) := by
    intro i hi; simp only [hez4_def, List.getElem_zipWith, pow_succ]; exact CBall.contains_mul (hez3_c i hi) (hez_cont i hi)
  have hez7_c : ∀ i (hi : i < 480), (ez7[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 7) := by
    intro i hi; simp only [hez7_def, List.getElem_zipWith]; convert CBall.contains_mul (hez4_c i hi) (hez3_c i hi) using 1; ring
  have hez9_c : ∀ i (hi : i < 480), (ez9[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 9) := by
    intro i hi; simp only [hez9_def, List.getElem_zipWith]; convert CBall.contains_mul (hez7_c i hi) (hez2_c i hi) using 1; ring
  have hez12_c : ∀ i (hi : i < 480), (ez12[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 12) := by
    intro i hi; simp only [hez12_def, List.getElem_zipWith]; convert CBall.contains_mul (hez9_c i hi) (hez3_c i hi) using 1; ring
  have hez13_c : ∀ i (hi : i < 480), (ez13[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 13) := by
    intro i hi; simp only [hez13_def, List.getElem_zipWith]; convert CBall.contains_mul (hez12_c i hi) (hez_cont i hi) using 1; ring
  have hez15_c : ∀ i (hi : i < 480), (ez15[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 15) := by
    intro i hi; simp only [hez15_def, List.getElem_zipWith]; convert CBall.contains_mul (hez13_c i hi) (hez2_c i hi) using 1; ring
  have hez16_c : ∀ i (hi : i < 480), (ez16[i]'(by omega)).Contains (Complex.exp (Complex.I * Real.pi * z (gridT (i / 80) (i % 80))) ^ 16) := by
    intro i hi; simp only [hez16_def, List.getElem_zipWith]; convert CBall.contains_mul (hez15_c i hi) (hez_cont i hi) using 1; ring
  have hkL_c : ∀ (idx : Fin 6),
      (kL0.getD idx.val []).length = 480 ∧ (kL1.getD idx.val []).length = 480 ∧
      (∀ i (hi : i < 480) (hir : i < (kL0.getD idx.val []).length), ((kL0.getD idx.val [])[i]'hir).Contains
        (((gridW (i % 80) : ℝ) : ℂ) * kernelMoment 0 (lNodes.getD idx.val 7) (gridT (i / 80) (i % 80)))) ∧
      (∀ i (hi : i < 480) (hir : i < (kL1.getD idx.val []).length), ((kL1.getD idx.val [])[i]'hir).Contains
        (((gridW (i % 80) : ℝ) : ℂ) * kernelMoment 1 (lNodes.getD idx.val 7) (gridT (i / 80) (i % 80)))) := by
    intro idx; fin_cases idx
    · refine ⟨by simp [hkL0_def, hwLams_len, hez7_len], by simp [hkL1_def, hwLamIz_len, hez7_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 7]; convert CBall.contains_mul (hwLams_cont i hi) (hez7_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 7]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez7_c i hi) using 1; ring
    · refine ⟨by simp [hkL0_def, hwLams_len, hez9_len], by simp [hkL1_def, hwLamIz_len, hez9_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 9]; convert CBall.contains_mul (hwLams_cont i hi) (hez9_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 9]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez9_c i hi) using 1; ring
    · refine ⟨by simp [hkL0_def, hwLams_len, hez12_len], by simp [hkL1_def, hwLamIz_len, hez12_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 12]; convert CBall.contains_mul (hwLams_cont i hi) (hez12_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 12]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez12_c i hi) using 1; ring
    · refine ⟨by simp [hkL0_def, hwLams_len, hez13_len], by simp [hkL1_def, hwLamIz_len, hez13_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 13]; convert CBall.contains_mul (hwLams_cont i hi) (hez13_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 13]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez13_c i hi) using 1; ring
    · refine ⟨by simp [hkL0_def, hwLams_len, hez15_len], by simp [hkL1_def, hwLamIz_len, hez15_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 15]; convert CBall.contains_mul (hwLams_cont i hi) (hez15_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 15]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez15_c i hi) using 1; ring
    · refine ⟨by simp [hkL0_def, hwLams_len, hez16_len], by simp [hkL1_def, hwLamIz_len, hez16_len], fun i hi _ => ?_, fun i hi _ => ?_⟩
      · simp only [hkL0_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_zero_nat 16]; convert CBall.contains_mul (hwLams_cont i hi) (hez16_c i hi) using 1; ring
      · simp only [hkL1_def, lNodes, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getElem_zipWith]; rw [kernelMoment_one_nat 16]; convert CBall.contains_mul (hwLamIz_cont i hi) (hez16_c i hi) using 1; ring
  have hcBasis_c : ∀ j : Fin 6,
      (cBasis.getD j.val []).length = 480 ∧ ∀ i (hi : i < 480) (hir : i < (cBasis.getD j.val []).length), ((cBasis.getD j.val [])[i]'hir).Contains
        (basisFunction (jDeriv j) (jNode j).val (i / 80) (gridT (i / 80) (i % 80))) := by
    have huF_eq : ∀ (n : Node),
        ((List.range 6).flatMap fun j =>
          let uc := (uConst6x6.getD j []).getD (resIdx n.val) CBall.zero
          let ul := (uLin6x6.getD j []).getD (resIdx n.val) CBall.zero
          ((ts.drop (80 * j)).take 80).map fun t => uc.sub (ul.mulReal t)) =
        flatMap6x80 (fun j v => (uConstBall (n.val % 12) j).sub ((uLinBall (n.val % 12) j).mulReal (gridTBall j v))) := by
      intro n; unfold flatMap6x80
      exact list_flatMap_congr fun j hj => by
        have hj6 : j < 6 := List.mem_range.mp hj
        have htsJ : (ts.drop (80 * j)).take 80 = (List.range 80).map fun v => gridTBall j v := by
          rw [hts_eq]; exact flatMap6x80_drop_take gridTBall hj6
        dsimp only; unfold uConst6x6 uLin6x6
        rw [htsJ, map_piece_res_getD uConstBall n.prop.2 hj6, map_piece_res_getD uLinBall n.prop.2 hj6, List.map_map]; rfl
    have hvF_eq : ∀ (n : Node),
        ((List.range 6).flatMap fun j => List.replicate 80 ((vConst6x6.getD j []).getD (resIdx n.val) CBall.zero)) =
        flatMap6x80 (fun j _ => vConstBall (n.val % 12) j) := by
      intro n; unfold flatMap6x80
      exact list_flatMap_congr fun j hj => by
        have hj6 : j < 6 := List.mem_range.mp hj
        dsimp only; unfold vConst6x6; rw [map_piece_res_getD vConstBall n.prop.2 hj6]
        apply List.ext_getElem (by simp); intro v _ _; simp
    have hauxU : ∀ (n : Node) (pN : List CBall) (hlen : pN.length = 480)
        (hp : ∀ i (hi : i < 480), (pN[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) ^ n.val)),
        let vec := List.zipWith CBall.mul pN ((List.range 6).flatMap fun j =>
          let uc := (uConst6x6.getD j []).getD (resIdx n.val) CBall.zero
          let ul := (uLin6x6.getD j []).getD (resIdx n.val) CBall.zero
          ((ts.drop (80 * j)).take 80).map fun t => uc.sub (ul.mulReal t))
        vec.length = 480 ∧ ∀ i (hi : i < 480) (hir : i < vec.length), (vec[i]'hir).Contains
          (basisFunction false n.val (i / 80) (gridT (i / 80) (i % 80))) := by
      intro n pN hlen hp; dsimp only; rw [huF_eq n]
      refine ⟨by rw [List.length_zipWith, hlen, flatMap6x80_length, min_self], fun i hi _ => ?_⟩
      simp only [List.getElem_zipWith, flatMap6x80_getElem _ i hi]
      have hm := CBall.contains_mul (hp i hi) (uFactor_contains n.val (i / 80) (gridTBall_contains (i / 80) (i % 80)))
      convert hm using 1; rw [← Complex.exp_nat_mul]; unfold basisFunction u
      simp only [Bool.false_eq_true, ite_false]
      rw [show (n.val : ℂ) * (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) = -Complex.I * Real.pi * gridT (i / 80) (i % 80) * n.val by ring]
      ring
    have hauxV : ∀ (n : Node) (pN : List CBall) (hlen : pN.length = 480)
        (hp : ∀ i (hi : i < 480), (pN[i]'(by omega)).Contains (Complex.exp (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) ^ n.val)),
        let vec := List.zipWith CBall.mul pN ((List.range 6).flatMap fun j =>
          List.replicate 80 ((vConst6x6.getD j []).getD (resIdx n.val) CBall.zero))
        vec.length = 480 ∧ ∀ i (hi : i < 480) (hir : i < vec.length), (vec[i]'hir).Contains
          (basisFunction true n.val (i / 80) (gridT (i / 80) (i % 80))) := by
      intro n pN hlen hp; dsimp only; rw [hvF_eq n]
      refine ⟨by rw [List.length_zipWith, hlen, flatMap6x80_length, min_self], fun i hi _ => ?_⟩
      simp only [List.getElem_zipWith, flatMap6x80_getElem _ i hi]
      have hm := CBall.contains_mul (hp i hi) (vConstBall_contains n.val (i / 80))
      convert hm using 1; rw [← Complex.exp_nat_mul]; unfold basisFunction OAI.SharpPlanar.v
      simp only [ite_true]
      rw [show (n.val : ℂ) * (-Complex.I * Real.pi * gridT (i / 80) (i % 80)) = -Complex.I * Real.pi * gridT (i / 80) (i % 80) * n.val by ring]
      ring
    intro j
    fin_cases j <;> simp only [hcBasis_def, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    · exact hauxU node1 expNegs hen_len (fun i hi => by simpa [node1] using hen_cont i hi)
    · exact hauxU node3 en3 hen3_len hen3_cont
    · exact hauxU node4 en4 hen4_len hen4_cont
    · exact hauxV node1 expNegs hen_len (fun i hi => by simpa [node1] using hen_cont i hi)
    · exact hauxV node3 en3 hen3_len hen3_cont
    · exact hauxV node4 en4 hen4_len hen4_cont
  intro j
  have hcb_mem : cBasis.getD j.val [] ∈ cBasis := by
    rw [List.getD_eq_getElem _ _ (by simp [hcBasis_def])]; exact List.getElem_mem _
  have hcol_ok := of_decide_eq_true (List.all_eq_true.mp hl_ok _ hcb_mem)
  simp only [forceRBall_eq] at hcol_ok
  have hcj := hcBasis_c j
  have hK_c : ∀ (idx : Fin 6) (ell : ℕ) (hell : ell ≤ 1),
      ((dotRe (cBasis.getD j.val []) ((if ell = 0 then kL0 else kL1).getD idx.val [])).widen (3 * 10 ^ 8)).Contains
        (K (positiveData (columnVector (jNode j) (jDeriv j))) ell (lNode ⟨idx.val, by omega⟩).val) := by
    intro idx ell hell
    have hk := hkL_c idx
    have hn100 : (jNode j).val ≤ 100 := by fin_cases j <;> decide
    have hm16 : (lNode ⟨idx.val, by omega⟩).val ≤ 16 := lNode_val_le_16 idx
    rw [← lNodes_getD_eq idx]
    interval_cases ell
    · apply K_column_dotRe_contains
        (f1 := fun a b => basisFunction (jDeriv j) (jNode j).val a (gridT a b))
        (f2 := fun a b => ((gridW b : ℝ) : ℂ) * kernelMoment 0 (lNodes.getD idx.val 7) (gridT a b))
        hn100 (by rw [lNodes_getD_eq]; exact hm16) (by omega) hcj.1 hk.1
        (fun i hi => hcj.2 i hi (by rw [hcj.1]; exact hi)) (fun i hi => hk.2.2.1 i hi (by rw [hk.1]; exact hi))
      intro a b; ring
    · apply K_column_dotRe_contains
        (f1 := fun a b => basisFunction (jDeriv j) (jNode j).val a (gridT a b))
        (f2 := fun a b => ((gridW b : ℝ) : ℂ) * kernelMoment 1 (lNodes.getD idx.val 7) (gridT a b))
        hn100 (by rw [lNodes_getD_eq]; exact hm16) (by omega) hcj.1 hk.2.1
        (fun i hi => hcj.2 i hi (by rw [hcj.1]; exact hi)) (fun i hi => hk.2.2.2 i hi (by rw [hk.2.1]; exact hi))
      intro a b; ring
  let mkB : Fin 12 → RBall := fun i =>
    let idx : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩
    let m := lNodes.getD idx.val 7
    let k0 := (dotRe (cBasis.getD j.val []) (kL0.getD idx.val [])).widen (3 * 10 ^ 8)
    let k1 := (dotRe (cBasis.getD j.val []) (kL1.getD idx.val [])).widen (3 * 10 ^ 8)
    sEntryBallWith invQ6List D6List m (decide (6 ≤ i.val)) k0 k1
  apply fin_sum_abs_lt_of_rball (bs := mkB) (fun i => by
    have hid := lDeriv_eq_decide i; have hidx := lNode_mod6_eq i
    dsimp only [mkB]; rw [hid, lNodes_getD_eq ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩, hidx, sEntryBallWith_eq (lNode i).prop.2]
    have hk0 := hK_c ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩ 0 (by omega)
    have hk1 := hK_c ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩ 1 (by omega)
    rw [hidx] at hk0 hk1; exact sEntryBall_contains hqOk hk0 hk1) (by norm_num : 0 < 1000)
  have hsum12 : (∑ i : Fin 12, ((mkB i).mid.natAbs + (mkB i).rad)) =
      ((List.range 6).map fun idx =>
        let m := lNodes.getD idx 7
        let k0 := (dotRe (cBasis.getD j.val []) (kL0.getD idx [])).widen (3 * 10 ^ 8)
        let k1 := (dotRe (cBasis.getD j.val []) (kL1.getD idx [])).widen (3 * 10 ^ 8)
        let b0 := sEntryBallWith invQ6List D6List m false k0 k1
        let b1 := sEntryBallWith invQ6List D6List m true k0 k1
        (b0.mid.natAbs + b0.rad) + (b1.mid.natAbs + b1.rad)).sum := by
    let fB : ℕ → Bool → ℕ := fun idx e =>
      let m := lNodes.getD idx 7
      let k0 := (dotRe (cBasis.getD j.val []) (kL0.getD idx [])).widen (3 * 10 ^ 8)
      let k1 := (dotRe (cBasis.getD j.val []) (kL1.getD idx [])).widen (3 * 10 ^ 8)
      let b := sEntryBallWith invQ6List D6List m e k0 k1
      b.mid.natAbs + b.rad
    exact fin12_sum_pair fB
  rw [hsum12]; exact hcol_ok



end OAI.SharpPlanar.OpFast

namespace OAI.SharpPlanar.Numerical
open scoped BigOperators
open OAI.SharpPlanar.OpFast

noncomputable def Wplus : Matrix (Fin 6) (Fin 6) ℝ := fun i j => (WplusInt i j : ℝ) / 10000
noncomputable def Wminus : Matrix (Fin 6) (Fin 6) ℝ := fun i j => (WminusInt i j : ℝ) / 10000
noncomputable def Dmat : Matrix (Fin 6) (Fin 6) ℝ := fun i j => S (columnVector (jNode j) (jDeriv j)) (jNode i, jDeriv i)
noncomputable def Aplus : Matrix (Fin 6) (Fin 6) ℝ := 1 - Dmat
noncomputable def Aminus : Matrix (Fin 6) (Fin 6) ℝ := 1 + Dmat
noncomputable def Lmat : Matrix (Fin 12) (Fin 6) ℝ := fun i j => S (columnVector (jNode j) (jDeriv j)) (lNode i, lDeriv i)
noncomputable def Umat : Matrix (Fin 6) (Fin 48 × Fin 2) ℝ := fun i j => S (columnVector (eNode j.1) (decide (j.2.val = 1))) (jNode i, jDeriv i)

lemma Wplus_column (j : Fin 6) : ∑ i : Fin 6, |Wplus i j| < (3084 : ℝ) / 100 := by
  have hq : ∀ j : Fin 6, (∑ i : Fin 6, (WplusInt i j).natAbs) < 308400 := by decide +kernel
  have h1 : ∑ i : Fin 6, |Wplus i j| = ((∑ i : Fin 6, (WplusInt i j).natAbs : ℕ) : ℝ) / 10000 := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
    simp only [Wplus, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), FastBall.abs_int_cast_natAbs]
  rw [h1, div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hqR : ((∑ i : Fin 6, (WplusInt i j).natAbs : ℕ) : ℝ) < 308400 := by exact_mod_cast hq j
  linarith

lemma Wminus_column (j : Fin 6) : ∑ i : Fin 6, |Wminus i j| < (183 : ℝ) / 100 := by
  have hq : ∀ j : Fin 6, (∑ i : Fin 6, (WminusInt i j).natAbs) < 18300 := by decide +kernel
  have h1 : ∑ i : Fin 6, |Wminus i j| = ((∑ i : Fin 6, (WminusInt i j).natAbs : ℕ) : ℝ) / 10000 := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
    simp only [Wminus, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), FastBall.abs_int_cast_natAbs]
  rw [h1, div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hqR : ((∑ i : Fin 6, (WminusInt i j).natAbs : ℕ) : ℝ) < 18300 := by exact_mod_cast hq j
  linarith

lemma defectplus_column (j : Fin 6) : ∑ i : Fin 6, |(1 - Wplus * Aplus) i j| < (1 : ℝ) / 1000 := by
  simpa only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Wplus, Aplus, Dmat] using
    (checkDUV5_sound checkPreFast_ok checkDUV5_ok).1 j

lemma defectminus_column (j : Fin 6) : ∑ i : Fin 6, |(1 - Wminus * Aminus) i j| < (1 : ℝ) / 1000 := by
  simpa only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.add_apply, Wminus, Aminus, Dmat] using
    (checkDUV5_sound checkPreFast_ok checkDUV5_ok).2.1 j

lemma Lmat_column (j : Fin 6) : ∑ i : Fin 12, |Lmat i j| < (88 : ℝ) / 1000 :=
  checkLmatV5_sound checkPreFast_ok checkLmatV5_ok j

lemma WUplus_column (j : Fin 48 × Fin 2) : ∑ i : Fin 6, |(Wplus * Umat) i j| < (354 : ℝ) / 100 := by
  simpa only [Matrix.mul_apply, Wplus, Umat] using (checkDUV5_sound checkPreFast_ok checkDUV5_ok).2.2 j |>.1

lemma WUminus_column (j : Fin 48 × Fin 2) : ∑ i : Fin 6, |(Wminus * Umat) i j| < (73 : ℝ) / 100 := by
  simpa only [Matrix.mul_apply, Wminus, Umat] using (checkDUV5_sound checkPreFast_ok checkDUV5_ok).2.2 j |>.2

end OAI.SharpPlanar.Numerical



namespace OAI

/-!
# Inverse bounds for the central interpolation block

Exact rational approximate inverses give bounds for the two central blocks.
-/

namespace SharpPlanar.Numerical
lemma defectplus_norm : ‖1-(matrixL1 Wplus)*(matrixL1 Aplus)‖ < (1:ℝ)/1000 := by
  have hh := matrixL1_norm_lt defectplus_column
  rw [matrixL1_sub,matrixL1_one,matrixL1_mul] at hh
  exact hh
lemma defectminus_norm : ‖1-(matrixL1 Wminus)*(matrixL1 Aminus)‖ < (1:ℝ)/1000 := by
  have hh := matrixL1_norm_lt defectminus_column
  rw [matrixL1_sub,matrixL1_one,matrixL1_mul] at hh
  exact hh
lemma Wplus_norm : ‖matrixL1 Wplus‖ < (3084:ℝ)/100 := matrixL1_norm_lt Wplus_column
lemma Wminus_norm : ‖matrixL1 Wminus‖ < (183:ℝ)/100 := matrixL1_norm_lt Wminus_column
lemma defectplus_lt_one : ‖1-(matrixL1 Wplus)*(matrixL1 Aplus)‖ < 1 :=
  defectplus_norm.trans (by norm_num)
lemma defectminus_lt_one : ‖1-(matrixL1 Wminus)*(matrixL1 Aminus)‖ < 1 :=
  defectminus_norm.trans (by norm_num)
noncomputable def inversePlusEquiv : L1Finite (Fin 6) ≃L[ℝ] L1Finite (Fin 6) :=
  (certifiedEquiv (matrixL1 Aplus) (matrixL1 Wplus) defectplus_lt_one).symm
noncomputable def inverseMinusEquiv : L1Finite (Fin 6) ≃L[ℝ] L1Finite (Fin 6) :=
  (certifiedEquiv (matrixL1 Aminus) (matrixL1 Wminus) defectminus_lt_one).symm
lemma inversePlus_apply (x : L1Finite (Fin 6)) :
    matrixL1 Aplus (inversePlusEquiv x) = x :=
  (certifiedEquiv (matrixL1 Aplus) (matrixL1 Wplus) defectplus_lt_one).apply_symm_apply x
lemma inverseMinus_apply (x : L1Finite (Fin 6)) :
    matrixL1 Aminus (inverseMinusEquiv x) = x :=
  (certifiedEquiv (matrixL1 Aminus) (matrixL1 Wminus) defectminus_lt_one).apply_symm_apply x
lemma inversePlus_norm : ‖inversePlusEquiv.toContinuousLinearMap‖ < 32 := by
  have hh := certified_inverse_norm_le (matrixL1 Aplus) (matrixL1 Wplus)
    (by norm_num : (1:ℝ)/1000 < 1) defectplus_norm.le
  change ‖inversePlusEquiv.toContinuousLinearMap‖ ≤ _ at hh
  apply hh.trans_lt
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 1-1/1000)).mpr
  nlinarith [Wplus_norm]
lemma inverseMinus_norm : ‖inverseMinusEquiv.toContinuousLinearMap‖ < 32 := by
  have hh := certified_inverse_norm_le (matrixL1 Aminus) (matrixL1 Wminus)
    (by norm_num : (1:ℝ)/1000 < 1) defectminus_norm.le
  change ‖inverseMinusEquiv.toContinuousLinearMap‖ ≤ _ at hh
  apply hh.trans_lt
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 1-1/1000)).mpr
  nlinarith [Wminus_norm]
end SharpPlanar.Numerical

end OAI


namespace OAI.SharpPlanar.Numerical
lemma WUplus_norm : ‖(matrixL1 Wplus).comp (matrixL1 Umat)‖ < (354 : ℝ) / 100 := by
  rw [← matrixL1_mul]; exact matrixL1_norm_lt WUplus_column
lemma inversePlus_U_norm : ‖inversePlusEquiv.toContinuousLinearMap.comp (matrixL1 Umat)‖ < (37 : ℝ) / 10 := by
  have hh := certified_inverse_comp_norm_le (matrixL1 Aplus) (matrixL1 Wplus) (matrixL1 Umat)
    (by norm_num : (1 : ℝ) / 1000 < 1) defectplus_norm.le
  change ‖inversePlusEquiv.toContinuousLinearMap.comp (matrixL1 Umat)‖ ≤ _ at hh
  apply hh.trans_lt
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 1000)).mpr
  nlinarith [WUplus_norm]
lemma WUminus_norm : ‖(matrixL1 Wminus).comp (matrixL1 Umat)‖ < (73 : ℝ) / 100 := by
  rw [← matrixL1_mul]; exact matrixL1_norm_lt WUminus_column
lemma inverseMinus_U_norm : ‖inverseMinusEquiv.toContinuousLinearMap.comp (matrixL1 Umat)‖ < (37 : ℝ) / 10 := by
  have hh := certified_inverse_comp_norm_le (matrixL1 Aminus) (matrixL1 Wminus) (matrixL1 Umat)
    (by norm_num : (1 : ℝ) / 1000 < 1) defectminus_norm.le
  change ‖inverseMinusEquiv.toContinuousLinearMap.comp (matrixL1 Umat)‖ ≤ _ at hh
  apply hh.trans_lt
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 1000)).mpr
  nlinarith [WUminus_norm]
end OAI.SharpPlanar.Numerical



namespace OAI

/-!
# Tails of the interpolation operator

Coordinate projections and shell estimates bound the tails of the interpolation operator.
-/

namespace SharpPlanar
open scoped BigOperators
noncomputable def tailScalar (x : X) (N : ℕ) : ℝ :=
  ∑' k : Node × Bool, if N<k.1.val then |x k| else 0
lemma tailScalar_summable (x : X) (N : ℕ) :
    Summable (fun k : Node × Bool => if N<k.1.val then |x k| else 0) := by
  apply Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) _ (X_summable x)
  intro k
  split_ifs <;> simp [abs_nonneg]
lemma tailScalar_eq (x : X) (N : ℕ) : tailScalar x N = rowTailNorm x N := by
  unfold tailScalar rowTailNorm
  rw [(tailScalar_summable x N).tsum_prod]
  change _ = ∑' n : {n : Node // n ∈ {n : Node | N<n.val}}, (fun n : Node => |x (n,false)|+|x (n,true)|) n.val
  rw [tsum_subtype {n : Node | N<n.val} (fun n : Node => |x (n,false)|+|x (n,true)|)]
  apply tsum_congr
  intro n
  simp only [tsum_fintype, Fintype.sum_bool, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp [add_comm]
lemma rowTailNorm_nonneg (x : X) (N : ℕ) : 0 ≤ rowTailNorm x N :=
  tsum_nonneg (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
lemma rowTailNorm_zero (x : X) : rowTailNorm x 0 = ‖x‖ := by
  rw [← tailScalar_eq,X_norm_scalar]
  apply tsum_congr
  intro k
  exact ite_eq_left k.1.prop.1
section
variable {ι : Type*} [Fintype ι]
  (e : ι → Node × Bool) (he : Function.Injective e)
lemma finiteRestriction_tail (N : ℕ) (hN : ∀ i, N<(e i).1.val) (x : X) :
    ‖finiteRestriction e he x‖ ≤ rowTailNorm x N := by
  rw [l1Finite_norm,← tailScalar_eq]
  have hh := tsum_comp_le_tsum_of_inj (tailScalar_summable x N)
    (fun k => by split_ifs <;> positivity) he
  simpa only [Function.comp_apply, hN, ite_true, tsum_fintype,finiteRestriction_apply,tailScalar] using hh
end
lemma norm_S_le : ‖S‖ ≤ 28 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [← rowTailNorm_zero (S x)]
  exact (sharp_S_tail x 0).trans (mul_le_mul_of_nonneg_right rowTable_bounds.1.le (norm_nonneg _))
end SharpPlanar
namespace SharpPlanar.Numerical
open scoped BigOperators
lemma exterior_low_tail (x : X) : ‖RE x‖ ≤ ‖RL x‖ + rowTailNorm x 16 := by
  have hh := tsum_comp_le_tsum_of_inj (tailScalar_summable x 16)
    (fun k => by split_ifs <;> positivity) exteriorIndex_injective
  have hh' : (∑ i, if 16<(exteriorIndex i).1.val then |x (exteriorIndex i)| else 0)
      ≤ rowTailNorm x 16 := by
    rw [← tailScalar_eq]
    simpa only [Function.comp_apply,tsum_fintype,tailScalar] using hh
  have hi : ‖RE (IL (RL x))‖ ≤ ‖RL x‖ := by
    exact (finiteRestriction_bound _ exteriorIndex_injective _).trans_eq (by rw [one_mul,finiteEmbedding_norm _ lowExteriorIndex_injective])
  calc
    ‖RE x‖ ≤ ‖RE (IL (RL x))‖ +
        ∑ i, if 16<(exteriorIndex i).1.val then |x (exteriorIndex i)| else 0 := by
      rw [l1Finite_norm,l1Finite_norm,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [finiteRestriction_apply]
      rw [finiteProjection_apply]
      by_cases h : 16<(exteriorIndex i).1.val
      · simp only [h,ite_true]
        exact le_add_of_nonneg_left (abs_nonneg _)
      · have hmem : ∃ j, lowExteriorIndex j=exteriorIndex i :=
          (lowExteriorIndex_range (exteriorIndex i).1 (exteriorIndex i).2).mpr
            ⟨(exteriorIndex_bound i).1, Nat.le_of_not_gt h⟩
        simp only [hmem, ite_true, h, ite_false, add_zero]; exact le_rfl
    _ ≤ ‖RL x‖ + rowTailNorm x 16 := add_le_add hi hh'
lemma compressed_low_L : RL.comp (S.comp IJ) = matrixL1 Lmat := by
  rw [compressed_S_matrix]
  rfl
lemma exterior_central_norm : ‖RE.comp (S.comp IJ)‖ ≤ (11:ℝ)/100 := by
  have hlow : ‖RL.comp (S.comp IJ)‖ ≤ (88:ℝ)/1000 := by
    rw [compressed_low_L]
    exact (matrixL1_norm_lt Lmat_column).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have h := exterior_low_tail (S (IJ x))
  have hL : ‖RL (S (IJ x))‖ ≤ (88:ℝ)/1000 * ‖x‖ :=
    ((RL.comp (S.comp IJ)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))
  have ht := sharp_S_tail (IJ x) 16
  rw [finiteEmbedding_norm _ centralIndex_injective] at ht
  have ht' := mul_le_mul_of_nonneg_right rowTable_bounds.2.2.1.le (norm_nonneg x)
  change ‖RE (S (IJ x))‖ ≤ _
  nlinarith [norm_nonneg x]
lemma exterior_exterior_norm : ‖RE.comp (S.comp IE)‖ ≤ (28:ℝ)/100 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have h := finiteRestriction_tail exteriorIndex exteriorIndex_injective 4
    (fun i => (exteriorIndex_bound i).1) (S (IE x))
  have ht := sharp_S_tail (IE x) 4
  rw [finiteEmbedding_norm _ exteriorIndex_injective] at ht
  exact h.trans (ht.trans (mul_le_mul_of_nonneg_right rowTable_bounds.2.1.le (norm_nonneg _)))
lemma finite_discard_norm (x : X) : ‖x - IF (RF x)‖ = rowTailNorm x 100 := by
  rw [X_norm_scalar,← tailScalar_eq]
  apply tsum_congr
  intro k
  change |x k - IF (RF x) k| = _
  rw [finiteProjection_apply]
  simp only [finiteIndex_range]
  by_cases h : k.1.val ≤ 100
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]
lemma finite_discard_S (x : X) : ‖S x - IF (RF (S x))‖ ≤ (1:ℝ)/2000000000 * ‖x‖ := by
  rw [finite_discard_norm]
  exact (sharp_S_tail x 100).trans (mul_le_mul_of_nonneg_right (by
    convert rowTable_bounds.2.2.2.le using 1
    norm_num) (norm_nonneg _))
end SharpPlanar.Numerical

end OAI


namespace OAI

/-!
# The finite interpolation system

Schur complements give existence, uniqueness and norm bounds for the finite system.
-/

namespace SharpPlanar.Numerical
noncomputable def signedS (neg : Bool) : X →L[ℝ] X := if neg then -S else S
noncomputable def centralV (neg : Bool) : L1Finite (Fin 6) →L[ℝ] L1Finite (Fin 6) :=
  if neg then inverseMinusEquiv.toContinuousLinearMap else inversePlusEquiv.toContinuousLinearMap
noncomputable def signedU (neg : Bool) := RJ.comp ((signedS neg).comp IE)
noncomputable def signedL (neg : Bool) := RE.comp ((signedS neg).comp IJ)
noncomputable def signedE (neg : Bool) := RE.comp ((signedS neg).comp IE)
noncomputable def finiteA (neg : Bool) : L1Finite FiniteIndex →L[ℝ] L1Finite FiniteIndex :=
  1-RF.comp ((signedS neg).comp IF)
lemma compressed_D : RJ.comp (S.comp IJ) = matrixL1 Dmat := by
  rw [compressed_S_matrix]; rfl
lemma compressed_U : RJ.comp (S.comp IE) = matrixL1 Umat := by
  rw [compressed_S_matrix]; rfl
lemma centralV_norm (neg : Bool) : ‖centralV neg‖ ≤ 32 := by
  cases neg
  · exact inversePlus_norm.le
  · exact inverseMinus_norm.le
lemma signedVU_norm (neg : Bool) : ‖(centralV neg).comp (signedU neg)‖ ≤ (37:ℝ)/10 := by
  cases neg
  · exact (by simpa only [centralV,signedU,signedS,Bool.false_eq_true,ite_false,compressed_U] using inversePlus_U_norm.le)
  · simpa only [centralV,signedU,signedS,ite_true,ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg,compressed_U,norm_neg] using inverseMinus_U_norm.le
lemma signedL_norm (neg : Bool) : ‖signedL neg‖ ≤ (11:ℝ)/100 := by
  cases neg <;> simpa only [signedL,signedS,Bool.false_eq_true,ite_false,ite_true,
    ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,norm_neg] using exterior_central_norm
lemma signedE_norm (neg : Bool) : ‖signedE neg‖ ≤ (28:ℝ)/100 := by
  cases neg <;> simpa only [signedE,signedS,Bool.false_eq_true,ite_false,ite_true,
    ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,norm_neg] using exterior_exterior_norm
lemma signedS_norm (neg : Bool) : ‖signedS neg‖ ≤ 28 := by
  cases neg <;> simpa only [signedS,Bool.false_eq_true,ite_false,ite_true,norm_neg] using norm_S_le
lemma centralV_left (neg : Bool) (x : L1Finite (Fin 6)) :
    centralV neg (x-RJ (signedS neg (IJ x))) = x := by
  have hD (y : L1Finite (Fin 6)) : RJ (S (IJ y)) = matrixL1 Dmat y :=
    congrArg (fun f => f y) compressed_D
  cases neg
  · change inversePlusEquiv (x-RJ (S (IJ x))) = x
    rw [hD]
    have hh := (certifiedEquiv (matrixL1 Aplus) (matrixL1 Wplus) defectplus_lt_one).symm_apply_apply x
    change inversePlusEquiv (matrixL1 Aplus x) = x at hh
    simpa only [Aplus,matrixL1_sub,matrixL1_one,sub_apply,one_apply_eq_self] using hh
  · change inverseMinusEquiv (x-RJ (-S (IJ x))) = x
    rw [map_neg,hD,sub_neg_eq_add]
    have hh := (certifiedEquiv (matrixL1 Aminus) (matrixL1 Wminus) defectminus_lt_one).symm_apply_apply x
    change inverseMinusEquiv (matrixL1 Aminus x) = x at hh
    have he : matrixL1 Aminus x = x+matrixL1 Dmat x := by
      ext i
      simp [Aminus,matrixL1_apply,Matrix.add_apply,Matrix.one_apply,add_mul,Finset.sum_add_distrib]
    rw [he] at hh
    exact hh
lemma finiteA_left (neg : Bool) (x : L1Finite FiniteIndex) :
    l1Left (finiteA neg x) = l1Left x - RJ (signedS neg (IJ (l1Left x))) - signedU neg (l1Right x) := by
  have hs := finiteEmbedding_split x
  change IF x = IJ (l1Left x)+IE (l1Right x) at hs
  ext i
  change x (Sum.inl i) - RF (signedS neg (IF x)) (Sum.inl i) = _
  rw [hs,map_add,map_add]
  change x (Sum.inl i) - (RJ (signedS neg (IJ (l1Left x))) i + RJ (signedS neg (IE (l1Right x))) i) = _
  change _ = x (Sum.inl i)-RJ (signedS neg (IJ (l1Left x))) i - RJ (signedS neg (IE (l1Right x))) i
  ring
lemma finiteA_right (neg : Bool) (x : L1Finite FiniteIndex) :
    l1Right (finiteA neg x) = l1Right x - signedL neg (l1Left x) - signedE neg (l1Right x) := by
  have hs := finiteEmbedding_split x
  change IF x = IJ (l1Left x)+IE (l1Right x) at hs
  ext i
  change x (Sum.inr i) - RF (signedS neg (IF x)) (Sum.inr i) = _
  rw [hs,map_add,map_add]
  change x (Sum.inr i) - (RE (signedS neg (IJ (l1Left x))) i + RE (signedS neg (IE (l1Right x))) i) = _
  change _ = x (Sum.inr i)-RE (signedS neg (IJ (l1Left x))) i - RE (signedS neg (IE (l1Right x))) i
  ring
lemma finiteA_coercive (neg : Bool) (x : L1Finite FiniteIndex) : ‖x‖ ≤ 90*‖finiteA neg x‖ := by
  rw [l1Split_norm x,l1Split_norm (finiteA neg x)]
  apply finite_schur_bound (centralV neg) (signedU neg) (signedL neg) (signedE neg)
    (centralV_norm neg) (signedE_norm neg) (signedL_norm neg) (signedVU_norm neg)
  · rw [finiteA_left,sub_add_cancel,centralV_left]
  · exact (finiteA_right neg x).symm
lemma finiteA_bijective (neg : Bool) : Function.Bijective (finiteA neg) := by
  have hi : Function.Injective (finiteA neg) := by
    intro x y hxy
    have hb := finiteA_coercive neg (x-y)
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
noncomputable def finiteEquiv (neg : Bool) : L1Finite FiniteIndex ≃L[ℝ] L1Finite FiniteIndex :=
  (LinearEquiv.ofBijective (finiteA neg).toLinearMap (finiteA_bijective neg)).toContinuousLinearEquiv
noncomputable def finiteV (neg : Bool) : L1Finite FiniteIndex →L[ℝ] L1Finite FiniteIndex :=
  (finiteEquiv neg).symm.toContinuousLinearMap
lemma finiteV_norm (neg : Bool) : ‖finiteV neg‖ ≤ 90 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hh := finiteA_coercive neg (finiteV neg x)
  have he : finiteA neg (finiteV neg x) = x := (finiteEquiv neg).apply_symm_apply x
  simpa only [he] using hh
lemma finiteV_left (neg : Bool) (x : L1Finite FiniteIndex) :
    finiteV neg (x - RF (signedS neg (IF x))) = x :=
  (finiteEquiv neg).symm_apply_apply x
lemma finiteV_right (neg : Bool) (x : L1Finite FiniteIndex) :
    finiteV neg x - RF (signedS neg (IF (finiteV neg x))) = x :=
  (finiteEquiv neg).apply_symm_apply x
lemma signed_discard (neg : Bool) (x : X) :
    ‖signedS neg x - IF (RF (signedS neg x))‖ ≤ (1:ℝ)/2000000000*‖x‖ := by
  cases neg
  · exact finite_discard_S x
  · change ‖-S x - IF (RF (-S x))‖ ≤ _
    rw [map_neg,map_neg,neg_sub_neg,norm_sub_rev]
    exact finite_discard_S x
lemma signed_discard_norm (neg : Bool) :
    ‖signedS neg - IF.comp (RF.comp (signedS neg))‖ ≤ (1:ℝ)/2000000000 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  exact signed_discard neg x

theorem interpolation_exists_unique (neg : Bool) (r : X) : ∃! x : X, x-signedS neg x=r := by
  exact finiteLift_exists_unique IF RF (signedS neg) (finiteV neg)
    (finiteV_left neg) (finiteV_right neg) (finiteEmbedding_norm_le _)
    (finiteRestriction_norm _ _) (signedS_norm neg) (finiteV_norm neg) (signed_discard_norm neg) r
theorem interpolation_norm_bound (neg : Bool) {x r : X} (hx : x-signedS neg x=r) :
    ‖x‖ ≤ 91*‖RF r‖+2540*‖r-IF (RF r)‖ := by
  apply finiteLift_estimate IF RF (signedS neg) (finiteV neg)
    (finiteV_left neg) (finiteEmbedding_norm_le _) (finiteRestriction_norm _ _)
    (signedS_norm neg) (finiteV_norm neg) (signed_discard_norm neg)
  rw [hx,add_sub_cancel]
end SharpPlanar.Numerical

end OAI


namespace OAI

/-!
# The coupled interpolation system

The finite inverse and tail estimates solve the interpolation equations in the space of absolutely summable coefficients.
-/

namespace SharpPlanar
open Numerical

noncomputable def interpolationInverse (neg : Bool) (r : X) : X :=
  Classical.choose (interpolation_exists_unique neg r)
lemma interpolationInverse_eq (neg : Bool) (r : X) :
    interpolationInverse neg r - signedS neg (interpolationInverse neg r) = r :=
  (Classical.choose_spec (interpolation_exists_unique neg r)).1
lemma interpolationInverse_unique (neg : Bool) {x : X} {r : X}
    (hx : x-signedS neg x=r) : x=interpolationInverse neg r :=
  (Classical.choose_spec (interpolation_exists_unique neg r)).2 x hx
noncomputable def coupledLeft (g₁ g₂ : X) : X :=
  (1/2:ℝ) • (interpolationInverse false (g₁+g₂)+interpolationInverse true (g₁-g₂))
noncomputable def coupledRight (g₁ g₂ : X) : X :=
  (1/2:ℝ) • (interpolationInverse false (g₁+g₂)-interpolationInverse true (g₁-g₂))
lemma coupled_equations (g₁ g₂ : X) :
    coupledLeft g₁ g₂-S (coupledRight g₁ g₂)=g₁ ∧
    coupledRight g₁ g₂-S (coupledLeft g₁ g₂)=g₂ := by
  have hp := interpolationInverse_eq false (g₁+g₂)
  have hm := interpolationInverse_eq true (g₁-g₂)
  change interpolationInverse false (g₁+g₂)-S (interpolationInverse false (g₁+g₂))=g₁+g₂ at hp
  change interpolationInverse true (g₁-g₂)- -S (interpolationInverse true (g₁-g₂))=g₁-g₂ at hm
  constructor <;> (apply lp.ext; funext ni)
  all_goals
    have hp' := congrArg (fun x : X => x ni) hp
    have hm' := congrArg (fun x : X => x ni) hm
    simp only [coupledLeft,coupledRight,map_smul,map_add,map_sub,lp.coeFn_sub,lp.coeFn_add,
      lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lp.coeFn_neg,Pi.neg_apply] at *
    linarith
lemma coupled_unique {g₁ g₂ x₁ x₂ : X} (h₁ : x₁-S x₂=g₁) (h₂ : x₂-S x₁=g₂) :
    x₁=coupledLeft g₁ g₂ ∧ x₂=coupledRight g₁ g₂ := by
  have hp : x₁+x₂=interpolationInverse false (g₁+g₂) := by
    apply interpolationInverse_unique
    change x₁+x₂-S (x₁+x₂)=g₁+g₂
    rw [map_add,← h₁,← h₂]; abel
  have hm : x₁-x₂=interpolationInverse true (g₁-g₂) := by
    apply interpolationInverse_unique
    change x₁-x₂- -S (x₁-x₂)=g₁-g₂
    rw [map_sub,← h₁,← h₂]; abel
  constructor <;> (apply lp.ext; funext ni)
  all_goals
    simp only [coupledLeft,coupledRight]
    rw [← hp,← hm]
    simp only [lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem coupled_exists_unique (g₁ g₂ : X) :
    ∃! x : X×X, x.1-S x.2=g₁ ∧ x.2-S x.1=g₂ := by
  refine ⟨(coupledLeft g₁ g₂,coupledRight g₁ g₂),coupled_equations g₁ g₂,?_⟩
  intro x hx
  exact Prod.ext (coupled_unique hx.1 hx.2).1 (coupled_unique hx.1 hx.2).2
end SharpPlanar

end OAI


namespace OAI

/-!
# The exact contact interpolation solution

The inverse interpolation operator determines the coefficient lists for the prescribed contacts.
-/

namespace SharpPlanar
noncomputable def exactList₁ : X := coupledLeft g₁ g₂
noncomputable def exactList₂ : X := coupledRight g₁ g₂
lemma exactLists_equations : exactList₁-S exactList₂=g₁ ∧ exactList₂-S exactList₁=g₂ :=
  coupled_equations g₁ g₂
lemma exactLists_unique {x₁ x₂ : X} (h₁ : x₁-S x₂=g₁) (h₂ : x₂-S x₁=g₂) :
    x₁=exactList₁ ∧ x₂=exactList₂ := coupled_unique h₁ h₂
end SharpPlanar

end OAI


namespace OAI

/-!
# Jets of the exact cardinal interpolants

The exact interpolation equations give value and derivative contacts on the triangular shell radii.
-/

namespace SharpPlanar
noncomputable def exactData₁ : CardinalData := fixed₁ exactList₁
noncomputable def exactData₂ : CardinalData := fixed₂ exactList₂
noncomputable def H₁ (s : ℝ) : ℝ := cardinal exactData₁ s+K exactData₂ 0 s
noncomputable def H₂ (s : ℝ) : ℝ := cardinal exactData₂ s+K exactData₁ 0 s
lemma H₁_hasDerivAt (s : ℝ) :
    HasDerivAt H₁ (cardinalSeries exactData₁ 1 s+K exactData₂ 1 s) s :=
  (cardinal_hasDerivAt exactData₁ s).add (K_hasDerivAt exactData₂ 0 s)
lemma H₂_hasDerivAt (s : ℝ) :
    HasDerivAt H₂ (cardinalSeries exactData₂ 1 s+K exactData₁ 1 s) s :=
  (cardinal_hasDerivAt exactData₂ s).add (K_hasDerivAt exactData₁ 0 s)
lemma exactLists_coordinate (ni : Node×Bool) :
    exactList₁ ni=transformedJets exactData₂ ni-contactList ni ∧
    exactList₂ ni=transformedJets exactData₁ ni := by
  have h1 := congrArg (fun x : X => x ni) exactLists_equations.1
  have h2 := congrArg (fun x : X => x ni) exactLists_equations.2
  simp only [g₁,g₂,lp.coeFn_sub,Pi.sub_apply] at h1 h2
  change exactList₁ ni-S exactList₂ ni=transformedJets (fixed₂ 0) ni-contactList ni at h1
  change exactList₂ ni-S exactList₁ ni=transformedJets (fixed₁ 0) ni at h2
  simp only [exactData₁,exactData₂]
  rw [transformedJets_fixed₁ exactList₁ ni,transformedJets_fixed₂ exactList₂ ni]
  constructor <;> linarith
lemma contactList_apply (n : Node) (d : Bool) :
    contactList (n,d)=if n.val=1 ∧ d=true then 1 else 0 := by
  classical
  unfold contactList columnVector
  rw [lp.single_apply]
  by_cases hn : n.val=1
  · have he : n=firstNode := Subtype.ext hn
    subst n
    cases d <;> simp [firstNode]
  · have he : n≠firstNode := by intro hh; exact hn (congrArg Subtype.val hh)
    simp [hn,he]
lemma H₁_jets (n : Node) : H₁ n.val=0 ∧ deriv H₁ n.val=if n.val=1 then -Q n.val else 0 := by
  have hq := (Q_pos n.val).ne'
  have hc := (exactLists_coordinate (n,false)).1
  have hd := (exactLists_coordinate (n,true)).1
  simp only [transformedJets,Bool.false_eq_true,ite_false,ite_true,contactList_apply,
    and_false,and_true] at hc hd
  have hv := (cardinal_jets exactData₁ n).1
  have hj := (cardinal_jets exactData₁ n).2
  change cardinal exactData₁ n.val=Q n.val*exactList₁ (n,false) at hv
  change deriv (cardinal exactData₁) n.val=
    Q n.val*(exactList₁ (n,true)+D n.val*exactList₁ (n,false)) at hj
  rw [(cardinal_hasDerivAt exactData₁ _).deriv] at hj
  constructor
  · unfold H₁; rw [hv,hc]; field_simp; ring
  · rw [(H₁_hasDerivAt _).deriv,hj,hc,hd]
    split <;> field_simp <;> ring
lemma H₂_jets (n : Node) : H₂ n.val=0 ∧ deriv H₂ n.val=0 := by
  have hq := (Q_pos n.val).ne'
  have hc := (exactLists_coordinate (n,false)).2
  have hd := (exactLists_coordinate (n,true)).2
  simp only [transformedJets,Bool.false_eq_true,ite_false,ite_true] at hc hd
  have hv := (cardinal_jets exactData₂ n).1
  have hj := (cardinal_jets exactData₂ n).2
  change cardinal exactData₂ n.val=Q n.val*exactList₂ (n,false) at hv
  change deriv (cardinal exactData₂) n.val=
    Q n.val*(exactList₂ (n,true)+D n.val*exactList₂ (n,false)) at hj
  rw [(cardinal_hasDerivAt exactData₂ _).deriv] at hj
  constructor
  · unfold H₂; rw [hv,hc]; field_simp; ring
  · rw [(H₂_hasDerivAt _).deriv,hj,hc,hd]
    field_simp; ring
end SharpPlanar

end OAI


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
open MeasureTheory Complex Real Finset OAI.SharpPlanar OAI.SharpPlanar.Numerical

lemma memℓp_of_fin_supp (f : ℕ → ℝ × ℝ) (hf : ∀ n > 100, f n = 0) :
    Memℓp (fun ni : Node × Bool => if ni.2 then (f ni.1.val).2 else (f ni.1.val).1) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hfin : {ni : Node × Bool | ni.1.val ≤ 100}.Finite := by
    have h1 : (((Subtype.val : Node → ℕ) ⁻¹' Set.Iic 100) ×ˢ (Set.univ : Set Bool)).Finite :=
      ((Set.finite_Iic 100).preimage (Subtype.val_injective (p := fun n : ℕ => 0 < n ∧ n % 12 ∈ residues)).injOn).prod Set.finite_univ
    convert h1 using 1; ext ⟨n, d⟩; simp
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun ni hni => ?_
  have hgt : 100 < ni.1.val := by
    have : ni ∉ {p : Node × Bool | p.1.val ≤ 100} := by simpa using hni
    exact Nat.lt_of_not_le this
  have hz := hf ni.1.val hgt
  cases ni.2 <;> simp [hz]

noncomputable def mkFinX (f : ℕ → ℝ × ℝ) (hf : ∀ n > 100, f n = 0) : X :=
  ⟨fun ni => if ni.2 then (f ni.1.val).2 else (f ni.1.val).1, memℓp_of_fin_supp f hf⟩

lemma mkFinX_eq (f : ℕ → ℝ × ℝ) (hf : ∀ n > 100, f n = 0) (n : Node) :
    f n.val = (mkFinX f hf (n, false), mkFinX f hf (n, true)) := rfl

lemma mkFinX_large (f : ℕ → ℝ × ℝ) (hf : ∀ n > 100, f n = 0) {n : Node} (hn : 100 < n.val) (d : Bool) :
    mkFinX f hf (n, d) = 0 := by
  cases d <;> simp [mkFinX, hf n.val hn]

lemma candRes_tail_bound (u1 u2 : X)
    (hsupp1 : ∀ n : Node, 100 < n.val → ∀ d, u1 (n, d) = 0)
    (hsupp2 : ∀ n : Node, 100 < n.val → ∀ d, u2 (n, d) = 0)
    (hm1 : ‖u1‖ < (85 : ℝ) / 100) (hm2 : ‖u2‖ < (85 : ℝ) / 100) (a : Bool) :
    ‖candRes u1 u2 a - IF (RF (candRes u1 u2 a))‖ ≤ (1689 : ℝ) / 10 ^ 12 := by
  rw [finite_discard_norm]
  have heq : rowTailNorm (candRes u1 u2 a) 100 = rowTailNorm (transformedJetList (candData u1 u2 (!a))) 100 := by
    unfold rowTailNorm; apply tsum_congr; intro n
    have hn := n.prop
    have hv (d : Bool) : candRes u1 u2 a (n.val, d) = -transformedJets (candData u1 u2 (!a)) (n.val, d) := by
      rw [candRes_apply]
      have hz : (if a then u2 else u1) (n.val, d) = 0 := by cases a; exact hsupp1 n.val hn d; exact hsupp2 n.val hn d
      have hh : ¬(a = false ∧ n.val.val = 1 ∧ d = true) := by omega
      simp [hz, hh]
    rw [hv false, hv true, abs_neg, abs_neg]; rfl
  rw [heq]
  have hb := sharp_data_tail (candData u1 u2 (!a)) 100
  have hr := rowTable_bounds.2.2.2
  have ha := atomRowTable_hundred
  have hmass : |(candData u1 u2 (!a)).c₀| + |(candData u1 u2 (!a)).d₀| + ‖(candData u1 u2 (!a)).x‖ < (229 : ℝ) / 100 := by
    cases a <;> simp only [candData, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, fixed₁, fixed₂] <;> norm_num <;> linarith
  have hC : |(candData u1 u2 (!a)).C| ≤ (17 : ℝ) / 1000 := by
    cases a <;> norm_num [candData, fixed₁, fixed₂]
  have hp : 0 ≤ |(candData u1 u2 (!a)).c₀| + |(candData u1 u2 (!a)).d₀| + ‖(candData u1 u2 (!a)).x‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hr.le hp
  have h2 := mul_le_mul_of_nonneg_left ha.le (abs_nonneg (candData u1 u2 (!a)).C)
  nlinarith

lemma cand_pair_error_bound (u1 u2 : X)
    (hr : ∀ a : Bool, ‖RF (candRes u1 u2 a)‖ < (11 : ℝ) / 10 ^ 8)
    (ht : ∀ a : Bool, ‖candRes u1 u2 a - IF (RF (candRes u1 u2 a))‖ ≤ (1689 : ℝ) / 10 ^ 12) :
    ‖u1 - exactList₁‖ < (3 : ℝ) / 10 ^ 5 ∧ ‖u2 - exactList₂‖ < (3 : ℝ) / 10 ^ 5 := by
  have heq1 : (u1 - exactList₁) - S (u2 - exactList₂) = candRes u1 u2 false := by
    simp only [candRes, Bool.false_eq_true, ite_false, map_sub]
    rw [← exactLists_equations.1]; abel
  have heq2 : (u2 - exactList₂) - S (u1 - exactList₁) = candRes u1 u2 true := by
    simp only [candRes, ite_true, map_sub]
    rw [← exactLists_equations.2]; abel
  have hp_eq : (u1 - exactList₁) + (u2 - exactList₂) -
      signedS false ((u1 - exactList₁) + (u2 - exactList₂)) =
      candRes u1 u2 false + candRes u1 u2 true := by
    change _ - S (_ + _) = _; rw [map_add, ← heq1, ← heq2]; abel
  have hm_eq : (u1 - exactList₁) - (u2 - exactList₂) -
      signedS true ((u1 - exactList₁) - (u2 - exactList₂)) =
      candRes u1 u2 false - candRes u1 u2 true := by
    change _ - -S (_ - _) = _; rw [map_sub, ← heq1, ← heq2]; abel
  have hdisc_add (p q : X) : ‖p + q - IF (RF (p + q))‖ ≤ ‖p - IF (RF p)‖ + ‖q - IF (RF q)‖ := by
    rw [map_add, map_add]; convert norm_add_le (p - IF (RF p)) (q - IF (RF q)) using 1; congr 1; abel
  have hdisc_sub (p q : X) : ‖p - q - IF (RF (p - q))‖ ≤ ‖p - IF (RF p)‖ + ‖q - IF (RF q)‖ := by
    rw [map_sub, map_sub]; convert norm_sub_le (p - IF (RF p)) (q - IF (RF q)) using 1; congr 1; abel
  have hpr : ‖RF (candRes u1 u2 false + candRes u1 u2 true)‖ ≤ 2 * ((11 : ℝ) / 10 ^ 8) := by
    rw [map_add]; exact (norm_add_le _ _).trans (by linarith [hr false, hr true])
  have hmr : ‖RF (candRes u1 u2 false - candRes u1 u2 true)‖ ≤ 2 * ((11 : ℝ) / 10 ^ 8) := by
    rw [map_sub]; exact (norm_sub_le _ _).trans (by linarith [hr false, hr true])
  have hpt := (hdisc_add (candRes u1 u2 false) (candRes u1 u2 true)).trans (add_le_add (ht false) (ht true))
  have hmt := (hdisc_sub (candRes u1 u2 false) (candRes u1 u2 true)).trans (add_le_add (ht false) (ht true))
  have hp := interpolation_norm_bound false hp_eq
  have hm := interpolation_norm_bound true hm_eq
  have h1 : 2 * ‖u1 - exactList₁‖ ≤ ‖(u1 - exactList₁) + (u2 - exactList₂)‖ + ‖(u1 - exactList₁) - (u2 - exactList₂)‖ := by
    have hh := norm_add_le ((u1 - exactList₁) + (u2 - exactList₂)) ((u1 - exactList₁) - (u2 - exactList₂))
    have he : ((u1 - exactList₁) + (u2 - exactList₂)) + ((u1 - exactList₁) - (u2 - exactList₂)) =
        (2 : ℝ) • (u1 - exactList₁) := by rw [two_smul]; abel
    rw [he, norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num] at hh; exact hh
  have h2 : 2 * ‖u2 - exactList₂‖ ≤ ‖(u1 - exactList₁) + (u2 - exactList₂)‖ + ‖(u1 - exactList₁) - (u2 - exactList₂)‖ := by
    have hh := norm_sub_le ((u1 - exactList₁) + (u2 - exactList₂)) ((u1 - exactList₁) - (u2 - exactList₂))
    have he : ((u1 - exactList₁) + (u2 - exactList₂)) - ((u1 - exactList₁) - (u2 - exactList₂)) =
        (2 : ℝ) • (u2 - exactList₂) := by rw [two_smul]; abel
    rw [he, norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num] at hh; exact hh
  exact ⟨by linarith, by linarith⟩

lemma origin_diff_cap : (3 : ℝ) / 10 ^ 5 * (directRational 0 + transformRational 0 0) < 1 := by
  norm_num [directRational, transformRational, pieceIntCap, massRational, piUpper,
    IntegerBasis.densityCap, IntegerBasis.densityNum, IntegerBasis.densityDen,
    lambdaCap, pieceBase, slopeCap, zCap, Fin.sum_univ_succ]

lemma candH_origin_diff (u1 u2 : X)
    (h1 : ‖u1 - exactList₁‖ < (3 : ℝ) / 10 ^ 5) (h2 : ‖u2 - exactList₂‖ < (3 : ℝ) / 10 ^ 5) :
    |candH u1 u2 true 0 - candH exactList₁ exactList₂ true 0| < 1 := by
  have hcard : cardinal (fixed₂ u2) 0 - cardinal (fixed₂ exactList₂) 0 =
      cardinalSeries (positiveData (u2 - exactList₂)) 0 0 := by
    rw [cardinal_eq_cardinalSeries, cardinal_eq_cardinalSeries]
    have he := (cardinalSeries_summable (fixed₂ u2) 0 0).tsum_sub (cardinalSeries_summable (fixed₂ exactList₂) 0 0)
    simp only [fixed₂] at he
    simp only [cardinalSeries, fixed₂, positiveData, zero_mul, zero_add]
    rw [add_sub_add_left_eq_sub, ← he]; apply tsum_congr; intro n
    simp only [lp.coeFn_sub, Pi.sub_apply]; ring
  have hK : K (fixed₁ u1) 0 0 - K (fixed₁ exactList₁) 0 0 = K (positiveData (u1 - exactList₁)) 0 0 := by
    rw [K_fixed₁ u1, K_fixed₁ exactList₁]
    have hneg : K (positiveData (-exactList₁)) 0 0 = -K (positiveData exactList₁) 0 0 := by
      simpa only [neg_one_smul, neg_one_mul] using K_positive_smul (-1) exactList₁ 0 0
    have hsub : K (positiveData (u1 - exactList₁)) 0 0 = K (positiveData u1) 0 0 - K (positiveData exactList₁) 0 0 := by
      rw [sub_eq_add_neg, K_positive_add, hneg, sub_eq_add_neg]
    linarith
  have hdiff : candH u1 u2 true 0 - candH exactList₁ exactList₂ true 0 =
      cardinalSeries (positiveData (u2 - exactList₂)) 0 0 + K (positiveData (u1 - exactList₁)) 0 0 := by
    unfold candH candData; simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]; linarith
  have hD := direct_positive_bound (u2 - exactList₂) 0 0
  have hKbd := sharp_moment_bound (positiveData (u1 - exactList₁)) 0 (le_rfl : (0 : ℝ) ≤ 0)
  simp only [positiveData, abs_zero, zero_add, zero_mul, add_zero] at hKbd
  have habs : |candH u1 u2 true 0 - candH exactList₁ exactList₂ true 0| ≤
      ‖u2 - exactList₂‖ * directEnvelope 0 + ‖u1 - exactList₁‖ * transformEnvelope 0 0 := by
    rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add hD hKbd)
  have hm1 := mul_le_mul h2.le (directEnvelope_le_rat 0) (directEnvelope_nonneg 0) (by positivity : (0 : ℝ) ≤ 3 / 10 ^ 5)
  have hm2 := mul_le_mul h1.le (by simpa using transformEnvelope_le_rat 0 0) (transformEnvelope_nonneg 0 le_rfl) (by positivity : (0 : ℝ) ≤ 3 / 10 ^ 5)
  linarith [origin_diff_cap]

end OAI.SharpPlanar.R1Bridge

theorem OMA.solution : OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1.H1]
  refine ⟨OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁,
          OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂,
          OAI.SharpPlanar.R1Bridge.fromX_summable _,
          OAI.SharpPlanar.R1Bridge.fromX_summable _, ?_, ?_⟩
  · have hG1 := OAI.SharpPlanar.R1Bridge.candH_false_eq_G1 OAI.SharpPlanar.exactList₁ OAI.SharpPlanar.exactList₂
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁)
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂)
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
    have hG2 := OAI.SharpPlanar.R1Bridge.candH_true_eq_G2 OAI.SharpPlanar.exactList₁ OAI.SharpPlanar.exactList₂
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁)
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂)
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
    have hE1 : OAI.SharpPlanar.H₁ = OAI.SharpPlanar.R1Bridge.candH OAI.SharpPlanar.exactList₁ OAI.SharpPlanar.exactList₂ false := rfl
    have hE2 : OAI.SharpPlanar.H₂ = OAI.SharpPlanar.R1Bridge.candH OAI.SharpPlanar.exactList₁ OAI.SharpPlanar.exactList₂ true := rfl
    intro n hn hr
    let nd : OAI.SharpPlanar.Node := ⟨n, hn, hr⟩
    have hj1 := OAI.SharpPlanar.H₁_jets nd
    have hj2 := OAI.SharpPlanar.H₂_jets nd
    rw [hE1, hG1] at hj1; rw [hE2, hG2] at hj2
    exact ⟨hj1.1, fun hne => by simpa [nd, hne] using hj1.2, hj2.1, hj2.2⟩
  · intro a b hsupp ha85 hb85 hr1 hr2
    let u1 := OAI.SharpPlanar.R1Bridge.mkFinX a (fun n hn => (hsupp n hn).1)
    let u2 := OAI.SharpPlanar.R1Bridge.mkFinX b (fun n hn => (hsupp n hn).2)
    have hm1 : ‖u1‖ < (85 : ℝ) / 100 := by
      rw [OAI.SharpPlanar.X_norm]
      change (∑' n : OAI.SharpPlanar.Node, (|(a n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(a n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|)) < 85 / 100 at ha85
      simpa only [u1, OAI.SharpPlanar.R1Bridge.mkFinX, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
        sub_zero, Bool.false_eq_true, ite_false, ite_true] using ha85
    have hm2 : ‖u2‖ < (85 : ℝ) / 100 := by
      rw [OAI.SharpPlanar.X_norm]
      change (∑' n : OAI.SharpPlanar.Node, (|(b n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(b n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|)) < 85 / 100 at hb85
      simpa only [u2, OAI.SharpPlanar.R1Bridge.mkFinX, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
        sub_zero, Bool.false_eq_true, ite_false, ite_true] using hb85
    have hH1 := OAI.SharpPlanar.R1Bridge.candH_false_eq_G1 u1 u2 a b
      (OAI.SharpPlanar.R1Bridge.mkFinX_eq a _) (OAI.SharpPlanar.R1Bridge.mkFinX_eq b _)
    have hH2 := OAI.SharpPlanar.R1Bridge.candH_true_eq_G2 u1 u2 a b
      (OAI.SharpPlanar.R1Bridge.mkFinX_eq a _) (OAI.SharpPlanar.R1Bridge.mkFinX_eq b _)
    have hRF : ∀ c : Bool, ‖OAI.SharpPlanar.Numerical.RF (OAI.SharpPlanar.R1Bridge.candRes u1 u2 c)‖ < (11 : ℝ) / 10 ^ 8 := by
      intro c; rw [OAI.SharpPlanar.R1Bridge.RF_candRes_norm_eq]
      cases c
      · simp only [Bool.not_false, hH1, OAI.SharpPlanar.R1Bridge.Q_eq_qList, OAI.SharpPlanar.R1Bridge.D_eq_dList]
        exact hr1
      · simp only [Bool.not_true, hH2, OAI.SharpPlanar.R1Bridge.Q_eq_qList, OAI.SharpPlanar.R1Bridge.D_eq_dList]
        exact hr2
    have htail : ∀ c : Bool,
        ‖OAI.SharpPlanar.R1Bridge.candRes u1 u2 c -
          OAI.SharpPlanar.Numerical.IF (OAI.SharpPlanar.Numerical.RF (OAI.SharpPlanar.R1Bridge.candRes u1 u2 c))‖ ≤ (1689 : ℝ) / 10 ^ 12 :=
      OAI.SharpPlanar.R1Bridge.candRes_tail_bound u1 u2
        (fun n hn d => OAI.SharpPlanar.R1Bridge.mkFinX_large a _ hn d)
        (fun n hn d => OAI.SharpPlanar.R1Bridge.mkFinX_large b _ hn d) hm1 hm2
    have herr := OAI.SharpPlanar.R1Bridge.cand_pair_error_bound u1 u2 hRF htail
    have hdist1 : (∑' n : OAI.SharpPlanar.Node,
        (|(OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁ n.val).1 - (a n.val).1| +
         |(OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁ n.val).2 - (a n.val).2|)) < (3 : ℝ) / 10 ^ 5 := by
      have hn := herr.1; rw [OAI.SharpPlanar.X_norm] at hn
      convert hn using 1; apply tsum_congr; intro n
      simp only [OAI.SharpPlanar.R1Bridge.fromX, dif_pos n.prop, lp.coeFn_sub, Pi.sub_apply,
        u1, OAI.SharpPlanar.R1Bridge.mkFinX, Bool.false_eq_true, ite_false, ite_true, abs_sub_comm]
    have hdist2 : (∑' n : OAI.SharpPlanar.Node,
        (|(OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂ n.val).1 - (b n.val).1| +
         |(OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂ n.val).2 - (b n.val).2|)) < (3 : ℝ) / 10 ^ 5 := by
      have hn := herr.2; rw [OAI.SharpPlanar.X_norm] at hn
      convert hn using 1; apply tsum_congr; intro n
      simp only [OAI.SharpPlanar.R1Bridge.fromX, dif_pos n.prop, lp.coeFn_sub, Pi.sub_apply,
        u2, OAI.SharpPlanar.R1Bridge.mkFinX, Bool.false_eq_true, ite_false, ite_true, abs_sub_comm]
    have horg := OAI.SharpPlanar.R1Bridge.candH_origin_diff u1 u2 herr.1 herr.2
    have hH2_ex := congrFun (OAI.SharpPlanar.R1Bridge.candH_true_eq_G2 OAI.SharpPlanar.exactList₁ OAI.SharpPlanar.exactList₂
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₁)
      (OAI.SharpPlanar.R1Bridge.fromX OAI.SharpPlanar.exactList₂)
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])
      (fun n => by simp [OAI.SharpPlanar.R1Bridge.fromX, n.prop])) 0
    have hH2_ab := congrFun hH2 0
    rw [hH2_ab, hH2_ex] at horg
    exact ⟨hdist1, hdist2, horg⟩

