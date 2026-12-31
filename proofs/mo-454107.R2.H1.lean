import OMAReductions.R_mo_454107_R2
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

namespace OAI.TriangularUniversal.Theta
open Filter Asymptotics
lemma intGaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ)^2)) := by
  have h := (isLittleO_exp_neg_mul_sq_cocompact
    (show 0 < (a : ℂ).re from ha) (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite
  have H : Summable (fun n : ℤ => Complex.exp (-(a : ℂ) * (n : ℂ)^2)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (by simpa only [Function.comp_def, Complex.ofReal_intCast] using h)
  simpa [Complex.norm_exp, pow_two, Complex.mul_re, Complex.mul_im] using H.norm
end OAI.TriangularUniversal.Theta


-- ===== Cardinal =====
section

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
end


-- ===== Nodes =====
section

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
end


-- ===== Entire =====
section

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
open scoped Topology FourierTransform ContDiff

namespace SharpPlanar

lemma fourierIntegral_temperate {μ : Measure ℝ} (L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    {f : ℝ → ℂ} (hf : Integrable f μ)
    (hm : ∀ n : ℕ, Integrable (fun t => ‖t‖^n * ‖f t‖) μ) :
    Function.HasTemperateGrowth (VectorFourier.fourierIntegral 𝐞 μ L.toLinearMap₁₂ f) := by
  refine ⟨VectorFourier.contDiff_fourierIntegral L (fun n _ => hm n), fun n => ?_⟩
  refine ⟨0, ∫ t, ‖VectorFourier.fourierPowSMulRight L f t n‖ ∂μ, fun s => ?_⟩
  rw [VectorFourier.iteratedFDeriv_fourierIntegral L
    (N := (⊤ : ℕ∞)) (fun n _ => hm n) hf.aestronglyMeasurable (by simp)]
  simpa only [pow_zero, mul_one] using
    VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 μ L.toLinearMap₁₂
      (fun t => VectorFourier.fourierPowSMulRight L f t n) s

noncomputable def spectral (μ : Measure ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t, Complex.exp (((Real.pi*t*s : ℝ) : ℂ)*Complex.I) * f t ∂μ

noncomputable def spectralForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (-1/2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ

lemma spectral_eq (μ : Measure ℝ) (f : ℝ → ℂ) : spectral μ f =
    VectorFourier.fourierIntegral 𝐞 μ spectralForm.toLinearMap₁₂ f := by
  funext s
  unfold spectral VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards with t
  have hL : spectralForm.toLinearMap₁₂ t s = (-1/2 : ℝ)*t*s := by
    change (-1/2 : ℝ)*(t*s) = _
    ring
  rw [hL]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

lemma spectral_temperate {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ)
    (hm : ∀ n : ℕ, Integrable (fun t => ‖t‖^n * ‖f t‖) μ) :
    Function.HasTemperateGrowth (spectral μ f) := by
  rw [spectral_eq]
  exact fourierIntegral_temperate spectralForm hf hm

lemma integrable_moment_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc a b)) (n : ℕ) :
    Integrable (fun t => ‖t‖^n * ‖f t‖) (volume.restrict (Icc a b)) := by
  have hc : ContinuousOn (fun t : ℝ => ‖t‖^n) (Icc a b) := by fun_prop
  exact IntegrableOn.continuousOn_mul hc hf.norm isCompact_Icc

lemma spectral_Icc_temperate {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc a b)) :
    Function.HasTemperateGrowth (spectral (volume.restrict (Icc a b)) f) :=
  spectral_temperate hf (integrable_moment_Icc hf)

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


open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff SchwartzMap

namespace SharpPlanar

noncomputable def expCut (c x : ℝ) : ℝ :=
  Real.smoothTransition (x+1) * Real.exp (-c*x)

lemma expCut_smooth (c : ℝ) : ContDiff ℝ ∞ (expCut c) := by
  unfold expCut
  fun_prop

lemma expCut_eq (c x : ℝ) (hx : 0 ≤ x) : expCut c x = Real.exp (-c*x) := by
  simp [expCut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1)]

lemma expCut_zero (c x : ℝ) (hx : x ≤ -1) : expCut c x = 0 := by
  simp [expCut, Real.smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0)]

lemma iteratedDeriv_expCut_pos (c : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (expCut c) x = (-c)^n * Real.exp (-c*x) := by
  have he : expCut c =ᶠ[𝓝 x] (fun y => Real.exp (-c*y)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact expCut_eq c y hy.le
  rw [he.iteratedDeriv_eq n, iteratedDeriv_exp_const_mul]

lemma iteratedDeriv_expCut_neg (c : ℝ) (n : ℕ) {x : ℝ} (hx : x < -1) :
    iteratedDeriv n (expCut c) x = 0 := by
  have he : expCut c =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact expCut_zero c y hy.le
  rw [he.iteratedDeriv_eq n]
  simp

lemma expCut_decay (c : ℝ) (hc : 0 < c) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ n (expCut c) x‖ ≤ C := by
  let g : ℝ → ℝ := fun x => ‖x‖^k * ‖iteratedDeriv n (expCut c) x‖
  have hg : Continuous g := by
    exact (continuous_norm.pow k).mul
      (((expCut_smooth c).continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm)
  have ht : Tendsto g atTop (𝓝 0) := by
    have he : g =ᶠ[atTop] (fun x : ℝ => (x^(k : ℝ) * Real.exp (-c*x)) * ‖(-c)^n‖) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      change ‖x‖^k * ‖iteratedDeriv n (expCut c) x‖ = _
      rw [iteratedDeriv_expCut_pos c n hx, norm_mul]
      simp only [Real.norm_eq_abs, abs_of_pos hx, Real.rpow_natCast, Real.abs_exp]
      ring
    apply Tendsto.congr' he.symm
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc).mul_const ‖(-c)^n‖
  have hb : Tendsto g atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
    simp [g, iteratedDeriv_expCut_neg c n hx]
  have hbd := hg.isBounded_range_iff_isBigO_atTop_atBot.mpr
    ⟨ht.isBigO_one ℝ, hb.isBigO_one ℝ⟩
  obtain ⟨C, hC⟩ := hbd.exists_norm_le
  refine ⟨C, fun x => ?_⟩
  have hx := hC (g x) (mem_range_self x)
  simpa only [g, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, norm_norm] using hx

noncomputable def expCutSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap ℝ ℝ where
  toFun := expCut c
  smooth' := expCut_smooth c
  decay' := expCut_decay c hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


noncomputable def gaussianSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap E ℝ :=
  SchwartzMap.compCLM ℝ (g := fun x : E => ‖x‖^2) (Function.hasTemperateGrowth_norm_sq E)
    ⟨1, 1, fun x => by
      simp only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith [sq_nonneg (‖x‖-1)]⟩ (expCutSchwartz c hc)

lemma gaussianSchwartz_apply (c : ℝ) (hc : 0 < c) (x : E) :
    gaussianSchwartz c hc x = Real.exp (-c*‖x‖^2) := by
  change expCut c (‖x‖^2) = _
  exact expCut_eq c _ (sq_nonneg _)

end SharpPlanar


open scoped SchwartzMap

namespace SharpPlanar

lemma spectral_dirac_eq (t : ℝ) (c : ℂ) (s : ℝ) :
    spectral (Measure.dirac t) (fun _ => c) s =
      Complex.exp (((Real.pi*t*s : ℝ) : ℂ)*Complex.I) * c := by
  simp [spectral]

lemma spectral_dirac_temperate (t : ℝ) (c : ℂ) :
    Function.HasTemperateGrowth (spectral (Measure.dirac t) (fun _ => c)) := by
  apply spectral_temperate
  · exact integrable_dirac (by finiteness)
  · intro n
    exact integrable_dirac (by finiteness)


noncomputable def cardinal (p : CardinalData) (s : ℝ) : ℝ :=
  ((spectral (Measure.dirac 0) (fun _ => (p.C : ℂ) * Pcoeff 0) s) +
    (∑ j ∈ Finset.Icc (1 : ℕ) 6,
      spectral (Measure.dirac ((j : ℝ)/6)) (fun _ => 2*(p.C : ℂ)*Pcoeff j) s) +
    (∑ j ∈ Finset.range 6,
      spectral (volume.restrict (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)))
        (density p j) s)).re

lemma cardinal_temperate (p : CardinalData) :
    Function.HasTemperateGrowth (cardinal p) := by
  have h₀ := spectral_dirac_temperate 0 ((p.C : ℂ)*Pcoeff 0)
  have h₁ : Function.HasTemperateGrowth (fun s => ∑ j ∈ Finset.Icc (1 : ℕ) 6,
      spectral (Measure.dirac ((j : ℝ)/6)) (fun _ => 2*(p.C : ℂ)*Pcoeff j) s) := by
    exact Function.HasTemperateGrowth.sum fun j _ => spectral_dirac_temperate _ _
  have h₂ : Function.HasTemperateGrowth (fun s => ∑ j ∈ Finset.range 6,
      spectral (volume.restrict (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)))
        (density p j) s) := by
    apply Function.HasTemperateGrowth.sum
    intro j hj
    apply spectral_Icc_temperate
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply (continuousOn_density p j).mono
    intro t ht
    have hj' : (j : ℝ) ≤ 5 := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hj0 : (0 : ℝ) ≤ j := by positivity
    constructor <;> linarith [ht.1, ht.2]
  exact Complex.reCLM.hasTemperateGrowth.comp ((h₀.add h₁).add h₂)


lemma radiusCoord_temperate :
    Function.HasTemperateGrowth (fun x : Plane => b*‖x‖^2) := by
  fun_prop

noncomputable def qSchwartz (p : CardinalData) : SchwartzMap Plane ℝ :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Plane => cardinal p (b*‖x‖^2))
    (gaussianSchwartz (Real.pi*h*b) (mul_pos (mul_pos Real.pi_pos h_pos) b_pos))

lemma qSchwartz_apply (p : CardinalData) (x : Plane) :
    qSchwartz p x = Real.exp (-Real.pi*h*(b*‖x‖^2)) * cardinal p (b*‖x‖^2) := by
  have hq : Function.HasTemperateGrowth (fun x : Plane => cardinal p (b*‖x‖^2)) :=
    (cardinal_temperate p).comp radiusCoord_temperate
  rw [qSchwartz, SchwartzMap.smulLeftCLM_apply_apply hq, gaussianSchwartz_apply]
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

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
end


-- ===== Basic =====
section

namespace OAI

/-!
# Sharp Fourier certificates in the plane

The radial Schwartz certificate uses the Fourier kernel `exp (-2πi⟪x, ξ⟫)`
and the sharp triangular packing normalization.
-/

open MeasureTheory

namespace SharpPlanar




def Radial (f : Plane → ℝ) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y


noncomputable def fourier (f : Plane → ℝ) (ξ : Plane) : ℂ :=
  ∫ x : Plane, (f x : ℂ) *
    Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)


def SharpCertificate (f : SchwartzMap Plane ℝ) : Prop :=
  Radial f ∧ fourier f 0 = 1 ∧ f 0 = 2 / Real.sqrt 3 ∧
    (∀ ξ, (fourier f ξ).im = 0 ∧ 0 ≤ (fourier f ξ).re) ∧
    (∀ x, 1 ≤ ‖x‖ → f x ≤ 0)

end SharpPlanar

end OAI
end


-- ===== Dilation =====
section

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
noncomputable def scaleEquiv (a : ℝ) (ha : a≠0) : Plane ≃L[ℝ] Plane where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ Plane a ha
  continuous_toFun := continuous_const_smul a
  continuous_invFun := continuous_const_smul a⁻¹
noncomputable def dilateSchwartz (f : SchwartzMap Plane ℝ) (a : ℝ) (ha : a≠0) : SchwartzMap Plane ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv a ha) f
lemma dilateSchwartz_apply (f : SchwartzMap Plane ℝ) (a : ℝ) (ha : a≠0) (x : Plane) :
    dilateSchwartz f a ha x=f (a • x) := rfl
lemma plane_fourier_dilation (f : Plane→ℂ) {a : ℝ} (ha : a≠0) (ξ : Plane) :
    𝓕 (fun x : Plane => f (a • x)) ξ=(a^2)⁻¹ • 𝓕 f (a⁻¹ • ξ) := by
  let G : Plane→ℂ := fun x => Complex.exp (((-2*Real.pi*inner ℝ x (a⁻¹ • ξ):ℝ):ℂ)*Complex.I)*f x
  have he : (fun x : Plane => Complex.exp (((-2*Real.pi*inner ℝ x ξ:ℝ):ℂ)*Complex.I)*f (a • x))=
      fun x => G (a • x) := by
    funext x
    dsimp [G]
    rw [real_inner_smul_left,real_inner_smul_right]
    have hh : a*(a⁻¹*inner ℝ x ξ)=inner ℝ x ξ := by field_simp
    rw [hh]
  rw [Real.fourier_eq',Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [he,Measure.integral_comp_smul]
  have hd : Module.finrank ℝ Plane=2 := by simp [Plane]
  rw [hd,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
lemma plane_fourier_real_const (f : Plane→ℝ) (c : ℝ) (ξ : Plane) :
    𝓕 (fun x : Plane => ((c*f x:ℝ):ℂ)) ξ=(c:ℂ)*𝓕 (fun x : Plane => (f x:ℂ)) ξ := by
  simp only [Real.fourier_eq',Complex.ofReal_mul,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring
noncomputable def scaleFactor : ℝ := (Real.sqrt b)⁻¹
lemma scaleFactor_pos : 0<scaleFactor := inv_pos.mpr (Real.sqrt_pos.mpr b_pos)
lemma scaleFactor_sq : scaleFactor^2=b⁻¹ := by rw [scaleFactor,inv_pow,Real.sq_sqrt b_pos.le]
lemma scaled_radius (x : Plane) : b*‖scaleFactor • x‖^2=‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos scaleFactor_pos,mul_pow,scaleFactor_sq]
  field_simp [b_pos.ne']
lemma scaleFactor_inv_sq : (scaleFactor^2)⁻¹=b := by rw [scaleFactor_sq,inv_inv]
end SharpPlanar

end OAI
end


-- ===== FourierPairSupport =====
section

namespace OAI

open MeasureTheory ComplexConjugate
open scoped FourierTransform RealInnerProductSpace

open scoped FourierTransform RealInnerProductSpace

namespace SharpPlanar


noncomputable def gaussianCoeff (t : ℝ) : ℂ :=
  (Real.pi : ℂ) * b * ((h : ℂ) - Complex.I*t)

noncomputable def spectralGaussian (t : ℝ) (x : Plane) : ℂ :=
  Complex.exp (-gaussianCoeff t * (‖x‖ : ℂ)^2)

lemma gaussianCoeff_re (t : ℝ) : (gaussianCoeff t).re = Real.pi*b*h := by
  simp [gaussianCoeff]

lemma gaussianCoeff_re_pos (t : ℝ) : 0 < (gaussianCoeff t).re := by
  rw [gaussianCoeff_re]
  exact mul_pos (mul_pos Real.pi_pos b_pos) h_pos

lemma spectralGaussian_norm (t : ℝ) (x : Plane) :
    ‖spectralGaussian t x‖ = Real.exp (-Real.pi*b*h*‖x‖^2) := by
  rw [spectralGaussian, Complex.norm_exp]
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, gaussianCoeff_re]
  congr 1
  ring

lemma spectralGaussian_continuous : Continuous (fun q : Plane × ℝ => spectralGaussian q.2 q.1) := by
  unfold spectralGaussian gaussianCoeff
  fun_prop

lemma poisson_gaussian_plane {a : ℂ} (ha : 0 < a.re) (ξ : Plane) :
    𝓕 (fun x : Plane => Complex.exp (-a * (‖x‖ : ℂ)^2)) ξ =
      (Real.pi : ℂ)/a * Complex.exp (-(Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2/a) := by
  simpa [Plane, finrank_euclideanSpace_fin] using fourier_gaussian_innerProductSpace ha ξ

lemma gaussianCoeff_ne (t : ℝ) : gaussianCoeff t ≠ 0 := by
  intro he
  have := gaussianCoeff_re_pos t
  simp [he] at this

lemma gaussianCoeff_lambda (t : ℝ) : (Real.pi : ℂ)/gaussianCoeff t = lambda t := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast b_pos.ne'
  have ht := denominator_ne t
  apply (div_eq_iff (gaussianCoeff_ne t)).mpr
  unfold gaussianCoeff lambda
  field_simp [mul_ne_zero hb ht, ht, hb]
  ring_nf
  simp [Complex.I_sq]

lemma z_lambda_relation (t : ℝ) : Complex.I*z t - h = -lambda t/b := by
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast b_pos.ne'
  have ht := denominator_ne t
  have hbB : (b : ℂ)^2*(B : ℂ) = 1 := by
    rw [B_eq_inv_b_sq]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero 2 hb)
  unfold z lambda
  field_simp [ht, hb, mul_ne_zero hb ht]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (norm := skip) -Complex.I * hbB
  ring_nf
  simp

lemma gaussianCoeff_exponent (t r : ℝ) :
    -(Real.pi : ℂ)^2 * (r : ℂ)^2 / gaussianCoeff t =
      -(Real.pi : ℂ)*h*(b*r^2) + Complex.I*Real.pi*z t*(b*r^2) := by
  have hlam := gaussianCoeff_lambda t
  have hz := z_lambda_relation t
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast b_pos.ne'
  calc
    _ = -(Real.pi : ℂ) * (r : ℂ)^2 * lambda t := by rw [← hlam]; ring
    _ = ((Complex.I*z t - h)*b)*Real.pi*r^2 := by rw [hz]; field_simp
    _ = _ := by ring

lemma spectralGaussian_fourier (t : ℝ) (ξ : Plane) :
    𝓕 (spectralGaussian t) ξ =
      (Real.exp (-Real.pi*h*(b*‖ξ‖^2)) : ℂ) *
        kernelMoment 0 (b*‖ξ‖^2) t := by
  change 𝓕 (fun x : Plane => Complex.exp (-gaussianCoeff t * (‖x‖ : ℂ)^2)) ξ = _
  rw [poisson_gaussian_plane (gaussianCoeff_re_pos t), gaussianCoeff_lambda,
    gaussianCoeff_exponent]
  unfold kernelMoment
  simp only [pow_zero, mul_one]
  rw [Complex.ofReal_exp, Complex.exp_add]
  push_cast
  ring

lemma spectralGaussian_integrable (t : ℝ) : Integrable (spectralGaussian t) := by
  convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (gaussianCoeff_re_pos t) 0 (0 : Plane) using 1
  ext x
  simp [spectralGaussian, neg_mul]

lemma gaussian_damping_integrable :
    Integrable (fun x : Plane => Real.exp (-Real.pi*b*h*‖x‖^2)) := by
  simpa only [spectralGaussian_norm] using (spectralGaussian_integrable 0).norm

lemma spectralGaussian_joint_integrable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℂ}
    (hf : Integrable f μ) (ξ : Plane) :
    Integrable (fun q : Plane × ℝ =>
      (Real.fourierChar (-inner ℝ q.1 ξ) : ℂ) * spectralGaussian q.2 q.1 * f q.2)
      (volume.prod μ) := by
  have hc : Continuous (fun q : Plane × ℝ =>
      (Real.fourierChar (-inner ℝ q.1 ξ) : ℂ) * spectralGaussian q.2 q.1) := by
    apply Continuous.mul
    · fun_prop
    · exact spectralGaussian_continuous
  apply (gaussian_damping_integrable.mul_prod hf.norm).mono'
    (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
  apply Filter.Eventually.of_forall
  intro q
  change ‖(Real.fourierChar (-inner ℝ q.1 ξ) : ℂ) * spectralGaussian q.2 q.1 * f q.2‖ ≤ _
  rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, spectralGaussian_norm]


lemma spectralGaussian_fourier_integral {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℂ}
    (hf : Integrable f μ) (ξ : Plane) :
    𝓕 (fun x : Plane => ∫ t, spectralGaussian t x * f t ∂μ) ξ =
      ∫ t, 𝓕 (spectralGaussian t) ξ * f t ∂μ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  simp_rw [← integral_const_mul]
  have hj : Integrable (Function.uncurry (fun x : Plane => fun t : ℝ =>
      (Real.fourierChar (-inner ℝ x ξ) : ℂ) * (spectralGaussian t x * f t)))
      (volume.prod μ) := by
    convert spectralGaussian_joint_integrable hf ξ using 1
    ext q
    rcases q with ⟨x, t⟩
    change _ * (_ * _) = _ * _ * _
    ring
  rw [integral_integral_swap hj]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  ring

end SharpPlanar

namespace SharpPlanar



lemma fourier_integrable {g : Plane → ℂ} (hg : Integrable g) (ξ : Plane) :
    Integrable (fun x : Plane => (Real.fourierChar (-inner ℝ x ξ) : ℂ) * g x) := by
  simpa only [Circle.smul_def, smul_eq_mul] using
    (Real.fourierIntegral_convergent_iff ξ).mpr hg

lemma fourier_conj_even {g : Plane → ℂ} (he : ∀ x, g (-x) = g x) (ξ : Plane) :
    𝓕 (fun x => conj (g x)) ξ = conj (𝓕 g ξ) := by
  simp only [Real.fourier_eq', smul_eq_mul]
  rw [← integral_conj]
  rw [← integral_neg_eq_self (fun x : Plane =>
    conj (Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) * g x))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_neg_left, he, map_mul]
  congr 1
  simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma complex_re_as_sum (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
  apply Complex.ext <;> simp

lemma fourier_integrable_exp {g : Plane → ℂ} (hg : Integrable g) (ξ : Plane) :
    Integrable (fun x : Plane =>
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) * g x) := by
  convert fourier_integrable hg ξ using 1
  funext x
  congr 1
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring


lemma fourier_re_even {g : Plane → ℂ} (hg : Integrable g)
    (he : ∀ x, g (-x) = g x) (ξ : Plane) :
    𝓕 (fun x => ((g x).re : ℂ)) ξ = ((𝓕 g ξ).re : ℂ) := by
  have hgc : Integrable (fun x => conj (g x)) := by
    exact RCLike.conjCLE.toContinuousLinearMap.integrable_comp hg
  calc
    _ = (𝓕 g ξ + 𝓕 (fun x => conj (g x)) ξ) / 2 := by
      simp only [Real.fourier_eq', smul_eq_mul]
      rw [← integral_add (fourier_integrable_exp hg ξ)
        (fourier_integrable_exp hgc ξ), ← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      rw [complex_re_as_sum]
      ring
    _ = _ := by rw [fourier_conj_even he, ← complex_re_as_sum]

end SharpPlanar

namespace SharpPlanar

noncomputable def gaussianSpectral (μ : Measure ℝ) (f : ℝ → ℂ) (x : Plane) : ℂ :=
  ∫ t, spectralGaussian t x * f t ∂μ

lemma gaussianSpectral_integrable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℂ}
    (hf : Integrable f μ) : Integrable (gaussianSpectral μ f) := by
  have hi := (spectralGaussian_joint_integrable hf (0 : Plane)).integral_prod_left
  unfold gaussianSpectral
  simpa [Real.fourierChar_apply] using hi

lemma gaussianSpectral_even (μ : Measure ℝ) (f : ℝ → ℂ) (x : Plane) :
    gaussianSpectral μ f (-x) = gaussianSpectral μ f x := by
  simp [gaussianSpectral, spectralGaussian]

lemma gaussianSpectral_eq (μ : Measure ℝ) (f : ℝ → ℂ) (x : Plane) :
    gaussianSpectral μ f x =
      (Real.exp (-Real.pi*h*(b*‖x‖^2)) : ℂ) * spectral μ f (b*‖x‖^2) := by
  rw [gaussianSpectral, spectral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  unfold spectralGaussian gaussianCoeff
  congr 1
  push_cast
  ring

lemma gaussianSpectral_fourier {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℂ}
    (hf : Integrable f μ) (ξ : Plane) :
    𝓕 (gaussianSpectral μ f) ξ =
      (Real.exp (-Real.pi*h*(b*‖ξ‖^2)) : ℂ) *
        ∫ t, kernelMoment 0 (b*‖ξ‖^2) t * f t ∂μ := by
  unfold gaussianSpectral
  rw [spectralGaussian_fourier_integral hf]
  simp_rw [spectralGaussian_fourier, mul_assoc]
  rw [integral_const_mul]

lemma gaussianSpectral_dirac_fourier (t : ℝ) (c : ℂ) (ξ : Plane) :
    𝓕 (gaussianSpectral (Measure.dirac t) (fun _ => c)) ξ =
      (Real.exp (-Real.pi*h*(b*‖ξ‖^2)) : ℂ) * kernelMoment 0 (b*‖ξ‖^2) t * c := by
  rw [gaussianSpectral_fourier (integrable_dirac (by finiteness)), integral_dirac]
  ring

lemma density_piece_integrable (p : CardinalData) {j : ℕ} (hj : j < 6) :
    IntegrableOn (density p j) (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply (continuousOn_density p j).mono
  intro t ht
  have hj' : (j : ℝ) ≤ 5 := by exact_mod_cast (Nat.le_of_lt_succ hj)
  have hj0 : (0 : ℝ) ≤ j := by positivity
  constructor <;> linarith [ht.1, ht.2]

lemma fourier_add_integrable {f g : Plane → ℂ} (hf : Integrable f)
    (hg : Integrable g) (ξ : Plane) :
    𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq', smul_eq_mul, mul_add]
  rw [integral_add (fourier_integrable_exp hf ξ) (fourier_integrable_exp hg ξ)]

lemma fourier_sum_integrable {ι : Type*} (s : Finset ι) (f : ι → Plane → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : Plane) :
    𝓕 (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, 𝓕 (f i) ξ := by
  classical
  simp only [Real.fourier_eq', smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum s (fun i hi => fourier_integrable_exp (hf i hi) ξ)]

noncomputable def qComplex (p : CardinalData) (x : Plane) : ℂ :=
  gaussianSpectral (Measure.dirac 0) (fun _ => (p.C : ℂ)*Pcoeff 0) x +
    (∑ j ∈ Finset.Icc (1 : ℕ) 6,
      gaussianSpectral (Measure.dirac ((j : ℝ)/6))
        (fun _ => 2*(p.C : ℂ)*Pcoeff j) x) +
    (∑ j ∈ Finset.range 6,
      gaussianSpectral (volume.restrict (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)))
        (density p j) x)

lemma qComplex_integrable (p : CardinalData) : Integrable (qComplex p) := by
  apply Integrable.add
  · apply Integrable.add
    · exact gaussianSpectral_integrable (integrable_dirac (by finiteness))
    · exact integrable_finsetSum _ fun j _ =>
        gaussianSpectral_integrable (integrable_dirac (by finiteness))
  · exact integrable_finsetSum _ fun j hj =>
      gaussianSpectral_integrable (density_piece_integrable p (Finset.mem_range.mp hj))

lemma qComplex_even (p : CardinalData) (x : Plane) : qComplex p (-x) = qComplex p x := by
  simp only [qComplex, gaussianSpectral_even]

lemma qComplex_re (p : CardinalData) (x : Plane) : (qComplex p x).re = qSchwartz p x := by
  rw [qSchwartz_apply]
  simp only [qComplex, gaussianSpectral_eq, ← Finset.mul_sum, ← mul_add]
  simp only [cardinal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma qComplex_fourier (p : CardinalData) (ξ : Plane) :
    (𝓕 (qComplex p) ξ).re =
      Real.exp (-Real.pi*h*(b*‖ξ‖^2)) * K p 0 (b*‖ξ‖^2) := by
  have h₀ : Integrable (gaussianSpectral (Measure.dirac 0)
      (fun _ => (p.C : ℂ)*Pcoeff 0)) :=
    gaussianSpectral_integrable (integrable_dirac (by finiteness))
  have h₁ : ∀ j ∈ Finset.Icc (1 : ℕ) 6,
      Integrable (gaussianSpectral (Measure.dirac ((j : ℝ)/6))
        (fun _ => 2*(p.C : ℂ)*Pcoeff j)) := fun _ _ =>
    gaussianSpectral_integrable (integrable_dirac (by finiteness))
  have h₂ : ∀ j ∈ Finset.range 6,
      Integrable (gaussianSpectral (volume.restrict
        (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6))) (density p j)) := fun j hj =>
    gaussianSpectral_integrable (density_piece_integrable p (Finset.mem_range.mp hj))
  unfold qComplex
  have h01 : Integrable (fun x =>
      gaussianSpectral (Measure.dirac 0) (fun _ => (p.C : ℂ)*Pcoeff 0) x +
      ∑ j ∈ Finset.Icc (1 : ℕ) 6, gaussianSpectral (Measure.dirac ((j : ℝ)/6))
        (fun _ => 2*(p.C : ℂ)*Pcoeff j) x) := h₀.add (integrable_finsetSum _ h₁)
  rw [fourier_add_integrable h01
      (integrable_finsetSum _ h₂),
    fourier_add_integrable h₀ (integrable_finsetSum _ h₁),
    fourier_sum_integrable _ _ h₁, fourier_sum_integrable _ _ h₂]
  simp_rw [gaussianSpectral_dirac_fourier]
  have hd : ∀ j ∈ Finset.range 6,
      𝓕 (gaussianSpectral (volume.restrict
        (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6))) (density p j)) ξ =
      (Real.exp (-Real.pi*h*(b*‖ξ‖^2)) : ℂ) *
        ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
          density p j t * kernelMoment 0 (b*‖ξ‖^2) t := by
    intro j hj
    rw [gaussianSpectral_fourier (density_piece_integrable p (Finset.mem_range.mp hj)),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    exact mul_comm _ _
  rw [Finset.sum_congr rfl hd]
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_add]
  have ha : kernelMoment 0 (b*‖ξ‖^2) 0 * ((p.C : ℂ)*Pcoeff 0) +
      (∑ j ∈ Finset.Icc (1 : ℕ) 6,
        kernelMoment 0 (b*‖ξ‖^2) ((j : ℝ)/6) * (2*((p.C : ℂ)*Pcoeff j))) =
      (p.C : ℂ) * (Pcoeff 0 * kernelMoment 0 (b*‖ξ‖^2) 0 +
        ∑ j ∈ Finset.Icc (1 : ℕ) 6,
          2 * Pcoeff j * kernelMoment 0 (b*‖ξ‖^2) ((j : ℝ)/6)) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      ring
  rw [ha]
  simp only [K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma qSchwartz_fourier (p : CardinalData) (ξ : Plane) :
    𝓕 (fun x : Plane => (qSchwartz p x : ℂ)) ξ =
      (Real.exp (-Real.pi*h*(b*‖ξ‖^2)) * K p 0 (b*‖ξ‖^2) : ℝ) := by
  simp_rw [← qComplex_re]
  rw [fourier_re_even (qComplex_integrable p) (qComplex_even p), qComplex_fourier]

end SharpPlanar

end OAI
end


-- ===== ExactPair =====
section

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
noncomputable def qComplexSchwartz (p : CardinalData) : SchwartzMap Plane ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (qSchwartz p)
lemma qComplexSchwartz_apply (p : CardinalData) (x : Plane) :
    qComplexSchwartz p x=(qSchwartz p x:ℂ) := rfl
noncomputable def kSchwartz (p : CardinalData) : SchwartzMap Plane ℝ :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕 (qComplexSchwartz p))
lemma kSchwartz_apply (p : CardinalData) (x : Plane) :
    kSchwartz p x=Real.exp (-Real.pi*h*(b*‖x‖^2))*K p 0 (b*‖x‖^2) := by
  change (𝓕 (qComplexSchwartz p) x).re=_
  rw [SchwartzMap.fourier_coe]
  change (𝓕 (fun x : Plane => (qSchwartz p x:ℂ)) x).re=_
  rw [qSchwartz_fourier]
  rfl
lemma qComplexSchwartz_even (p : CardinalData) (x : Plane) :
    qComplexSchwartz p (-x)=qComplexSchwartz p x := by
  simp only [qComplexSchwartz_apply,qSchwartz_apply,norm_neg]
lemma qComplexSchwartz_fourier_even (p : CardinalData) (x : Plane) :
    𝓕 (qComplexSchwartz p) (-x)=𝓕 (qComplexSchwartz p) x := by
  simp only [SchwartzMap.fourier_coe]
  change 𝓕 (fun x : Plane => (qSchwartz p x:ℂ)) (-x)=_
  rw [qSchwartz_fourier]
  change _=𝓕 (fun x : Plane => (qSchwartz p x:ℂ)) x
  rw [qSchwartz_fourier,norm_neg]
lemma fourier_twice_q (p : CardinalData) (x : Plane) :
    𝓕 (𝓕 (qComplexSchwartz p)) x=qComplexSchwartz p x := by
  have he := congrArg (fun f : SchwartzMap Plane ℂ => f (-x))
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) (qComplexSchwartz p))
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg] at he
  rw [SchwartzMap.fourier_coe]
  exact he.trans (qComplexSchwartz_even p x)
lemma kSchwartz_fourier (p : CardinalData) (x : Plane) :
    𝓕 (fun x : Plane => (kSchwartz p x:ℂ)) x=(qSchwartz p x:ℂ) := by
  change 𝓕 (fun x => ((𝓕 (qComplexSchwartz p) x).re:ℂ)) x=_
  rw [fourier_re_even (𝓕 (qComplexSchwartz p)).integrable
    (qComplexSchwartz_fourier_even p)]
  rw [← SchwartzMap.fourier_coe,fourier_twice_q,qComplexSchwartz_apply]
  rfl
noncomputable def pairLeft (p q : CardinalData) : SchwartzMap Plane ℝ := qSchwartz p+kSchwartz q
noncomputable def pairRight (p q : CardinalData) : SchwartzMap Plane ℝ := qSchwartz q+kSchwartz p
lemma pairLeft_apply (p q : CardinalData) (x : Plane) :
    pairLeft p q x=Real.exp (-Real.pi*h*(b*‖x‖^2))*(cardinal p (b*‖x‖^2)+K q 0 (b*‖x‖^2)) := by
  change qSchwartz p x+kSchwartz q x=_
  rw [qSchwartz_apply,kSchwartz_apply,mul_add]
lemma pairRight_apply (p q : CardinalData) (x : Plane) :
    pairRight p q x=Real.exp (-Real.pi*h*(b*‖x‖^2))*(cardinal q (b*‖x‖^2)+K p 0 (b*‖x‖^2)) :=
  pairLeft_apply q p x
lemma pair_fourier (p q : CardinalData) (x : Plane) :
    𝓕 (fun x : Plane => (pairLeft p q x:ℂ)) x=(pairRight p q x:ℂ) := by
  have hi1 : Integrable (fun x : Plane => (qSchwartz p x:ℂ)) :=  Complex.ofRealCLM.integrable_comp ((qSchwartz p).integrable (μ := volume))
  have hi2 : Integrable (fun x : Plane => (kSchwartz q x:ℂ)) :=  Complex.ofRealCLM.integrable_comp ((kSchwartz q).integrable (μ := volume))
  change 𝓕 (fun x : Plane => ((qSchwartz p x+kSchwartz q x:ℝ):ℂ)) x=_
  simp only [Complex.ofReal_add]
  rw [fourier_add_integrable hi1 hi2,qSchwartz_fourier,kSchwartz_fourier]
  change _=((qSchwartz q x+kSchwartz p x:ℝ):ℂ)
  rw [kSchwartz_apply,Complex.ofReal_add,add_comm]
lemma pairLeft_radial (p q : CardinalData) {x y : Plane} (hxy : ‖x‖=‖y‖) :
    pairLeft p q x=pairLeft p q y := by rw [pairLeft_apply,pairLeft_apply,hxy]
lemma pairRight_radial (p q : CardinalData) {x y : Plane} (hxy : ‖x‖=‖y‖) :
    pairRight p q x=pairRight p q y := pairLeft_radial q p hxy
end SharpPlanar

end OAI
end


-- ===== GaussianSeries =====
section

namespace OAI

namespace SharpPlanar
open scoped BigOperators
open Complex

lemma gaussian_shift_poisson {a : ℂ} (ha : 0 < a.re) (d : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi:ℂ)*a*((n:ℂ)+d)^2)) =
      1/a^(1/2:ℂ) * ∑' n : ℤ,
        Complex.exp (-(Real.pi:ℂ)/a*(n:ℂ)^2+2*(Real.pi:ℂ)*Complex.I*n*d) := by
  have hane : a≠0 := by intro h; simp [h] at ha
  have hh := Complex.tsum_exp_neg_quadratic ha (-a*d)
  have hleft (n : ℤ) :
      Complex.exp (-(Real.pi:ℂ)*a*((n:ℂ)+d)^2) =
        Complex.exp (-(Real.pi:ℂ)*a*d^2) *
          Complex.exp (-(Real.pi:ℂ)*a*(n:ℂ)^2+2*(Real.pi:ℂ)*(-a*d)*n) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hleft]
  rw [tsum_mul_left,hh]
  calc
    _ = 1/a^(1/2:ℂ) * (Complex.exp (-(Real.pi:ℂ)*a*d^2) *
        ∑' n : ℤ, Complex.exp (-(Real.pi:ℂ)/a*((n:ℂ)+Complex.I*(-a*d))^2)) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring_nf
      simp [Complex.I_sq]

lemma integer_gaussian_summable {a : ℂ} (ha : 0<a.re) :
    Summable (fun n : ℤ => Complex.exp (-a*(n:ℂ)^2)) := by
  have hh := (isLittleO_exp_neg_mul_sq_cocompact ha (-2)).isBigO.comp_tendsto
    Int.tendsto_coe_cofinite
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) hh

lemma real_integer_gaussian_summable {a : ℝ} (ha : 0<a) :
    Summable (fun n : ℤ => Real.exp (-a*(n:ℝ)^2)) :=
  TriangularUniversal.Theta.intGaussian_summable ha

lemma gaussian_scale_half_product {a : ℂ} (ha : a≠0) {r : ℝ} (hr : 0<r) :
    (a/(r:ℂ))^(1/2:ℂ)*(a*r)^(1/2:ℂ)=a := by
  have hrn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero ha hrn),
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha hrn)]
  rw [← Complex.exp_add]
  have hh : Complex.log (a/(r:ℂ))=(Complex.log a)-(Real.log r:ℂ) := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.log_mul_ofReal r⁻¹ (inv_pos.mpr hr) a ha,
      Real.log_inv,Complex.ofReal_neg]
    ring
  rw [hh,Complex.log_mul_ofReal r hr a ha]
  convert Complex.exp_log ha using 2; ring

lemma phase_gaussian_summable {A B : ℂ} (hA : 0<A.re) (hB : 0<B.re) (c : ℝ) :
    Summable (fun p : ℤ×ℤ => Complex.exp (-A*(p.1:ℂ)^2-B*(p.2:ℂ)^2+
      (c:ℂ)*Complex.I*p.1*p.2)) := by
  apply Summable.of_norm
  have hh := (real_integer_gaussian_summable hA).mul_of_nonneg
    (real_integer_gaussian_summable hB) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
  convert hh using 1
  funext p
  rw [Complex.norm_exp,← Real.exp_add]
  congr 1
  simp only [← Complex.ofReal_intCast,← Complex.ofReal_pow,
    Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end SharpPlanar

end OAI
end


-- ===== HexLattice =====
section

namespace OAI

namespace SharpPlanar
open scoped BigOperators
noncomputable def hexPoint (v : ℤ×ℤ) : Plane :=
  WithLp.toLp 2 ![((v.1:ℝ)+(v.2:ℝ)/2)/Real.sqrt b, Real.sqrt b*(v.2:ℝ)]
def hexForm (v : ℤ×ℤ) : ℤ := v.1^2+v.1*v.2+v.2^2
def hexNat (v : ℤ×ℤ) : ℕ := (hexForm v).toNat
lemma hexForm_nonneg (v : ℤ×ℤ) : 0 ≤ hexForm v := by
  unfold hexForm
  nlinarith [sq_nonneg (2*v.1+v.2),sq_nonneg v.2]
lemma hexForm_zero_iff (v : ℤ×ℤ) : hexForm v=0 ↔ v=0 := by
  constructor
  · intro hv
    have h1 : v.1=0 := by
      have h := sq_nonneg (v.1+2*v.2)
      unfold hexForm at hv
      nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : v.2=0 := by simpa [hexForm,h1] using hv
    exact Prod.ext h1 h2
  · rintro rfl; norm_num [hexForm]
lemma hexNat_coe (v : ℤ×ℤ) : (hexNat v:ℤ)=hexForm v := Int.toNat_of_nonneg (hexForm_nonneg v)
lemma hexNat_zero_iff (v : ℤ×ℤ) : hexNat v=0 ↔ v=0 := by
  rw [← hexForm_zero_iff]
  have hh := hexNat_coe v
  omega
lemma hexNat_pos {v : ℤ×ℤ} (hv : v≠0) : 0<hexNat v := Nat.pos_of_ne_zero ((hexNat_zero_iff v).not.mpr hv)
lemma hexResidue_table : ∀ a c : Fin 12,
    (a.val^2+a.val*c.val+c.val^2)%12 ∈ residues := by decide +kernel
lemma hexNat_residue (v : ℤ×ℤ) : hexNat v%12∈residues := by
  have ha : 0 ≤ v.1%12 := Int.emod_nonneg _ (by norm_num)
  have hc : 0 ≤ v.2%12 := Int.emod_nonneg _ (by norm_num)
  have ha' : (v.1%12).toNat<12 := by omega
  have hc' : (v.2%12).toNat<12 := by omega
  have hh := hexResidue_table ⟨(v.1%12).toNat,ha'⟩ ⟨(v.2%12).toNat,hc'⟩
  have he : (hexNat v:ℤ)%12=((v.1%12).toNat^2+(v.1%12).toNat*(v.2%12).toNat+(v.2%12).toNat^2:ℕ)%12 := by
    rw [hexNat_coe]
    push_cast
    rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hc]
    simp only [hexForm,pow_two,Int.add_emod,Int.mul_emod,Int.emod_emod]
  have he' : hexNat v%12=((v.1%12).toNat^2+(v.1%12).toNat*(v.2%12).toNat+(v.2%12).toNat^2)%12 := by exact_mod_cast he
  rw [he']; exact hh
noncomputable def hexNode (v : ℤ×ℤ) (hv : v≠0) : Node := ⟨hexNat v,hexNat_pos hv,hexNat_residue v⟩
lemma hexPoint_radius (v : ℤ×ℤ) : b*‖hexPoint v‖^2=(hexNat v:ℝ) := by
  have hb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr b_pos).ne'
  have hs := Real.sq_sqrt b_pos.le
  have hn : (hexNat v:ℝ)=(v.1:ℝ)^2+(v.1:ℝ)*(v.2:ℝ)+(v.2:ℝ)^2 := by
    exact_mod_cast hexNat_coe v
  rw [hn,EuclideanSpace.norm_sq_eq]
  simp only [hexPoint,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [div_pow,mul_pow,hs]
  field_simp [b_pos.ne']
  nlinarith [b_sq]
def firstShell : Finset (ℤ×ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}
lemma firstShell_card : firstShell.card=6 := by decide +kernel
lemma firstShell_iff (v : ℤ×ℤ) : hexNat v=1 ↔ v∈firstShell := by
  have he : hexNat v=1 ↔ hexForm v=1 := by
    constructor <;> intro hh
    · simpa [hh] using (hexNat_coe v).symm
    · rw [hexNat,hh]; rfl
  rw [he]
  constructor
  · intro hv
    have h1 : -1 ≤ v.1 ∧ v.1 ≤ 1 := by
      have hh:=sq_nonneg (v.1+2*v.2)
      unfold hexForm at hv
      constructor <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : -1 ≤ v.2 ∧ v.2 ≤ 1 := by
      have hh:=sq_nonneg (2*v.1+v.2)
      unfold hexForm at hv
      constructor <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    rcases v with ⟨j,k⟩
    rcases h1 with ⟨h11,h12⟩
    rcases h2 with ⟨h21,h22⟩
    interval_cases j <;> interval_cases k <;> norm_num [firstShell,hexForm] at *
  · intro hv
    simp only [firstShell,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h|h|h|h|h|h <;> rw [h] <;> norm_num [hexForm]
end SharpPlanar

end OAI
end


-- ===== Theta =====
section

namespace OAI

namespace SharpPlanar
open Complex
noncomputable def thetaKernel (a : ℂ) (r : ℝ) (k j : ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*a*(((j:ℂ)+(k:ℂ)/2)^2/(r:ℂ)+(r:ℂ)*(k:ℂ)^2))
lemma theta_first {a : ℂ} (ha : 0<a.re) {r : ℝ} (hr : 0<r) (k : ℤ) :
    (∑' j : ℤ, thetaKernel a r k j) =
      1/(a/(r:ℂ))^(1/2:ℂ) * ∑' m : ℤ,
        Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-
          (Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k) := by
  have hA : 0<(a/(r:ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_pos ha hr
  have hh := gaussian_shift_poisson hA ((k:ℝ)/2)
  have he (j : ℤ) : thetaKernel a r k j =
      Complex.exp (-(Real.pi:ℂ)*(a*r)*(k:ℂ)^2)*
        Complex.exp (-(Real.pi:ℂ)*(a/(r:ℂ))*((j:ℂ)+(k:ℂ)/2)^2) := by
    rw [thetaKernel,← Complex.exp_add]; congr 1; ring
  simp_rw [he]
  rw [tsum_mul_left]
  push_cast at hh
  rw [hh]
  calc
    _ = 1/(a/(r:ℂ))^(1/2:ℂ) * (Complex.exp (-(Real.pi:ℂ)*(a*r)*(k:ℂ)^2)*
        ∑' m : ℤ, Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2+
          2*(Real.pi:ℂ)*Complex.I*m*((k:ℂ)/2))) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr; intro m
      rw [← Complex.exp_add]; congr 1; ring
lemma theta_second {a : ℂ} (ha : 0<a.re) {r : ℝ} (hr : 0<r) (m : ℤ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-
          (Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k)) =
      1/(a*r)^(1/2:ℂ) * ∑' n : ℤ, thetaKernel (1/a) r (-m) n := by
  have hB : 0<(a*(r:ℂ)).re := by
    rw [Complex.mul_re]; simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos ha hr
  have an : a≠0 := by intro h; simp [h] at ha
  have rn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hh := Complex.tsum_exp_neg_quadratic hB (Complex.I*(m:ℂ)/2)
  have he (k : ℤ) :
      Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-
          (Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k) =
      Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2)*
        Complex.exp (-(Real.pi:ℂ)*(a*r)*(k:ℂ)^2+
          2*(Real.pi:ℂ)*(Complex.I*(m:ℂ)/2)*k) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [he]
  rw [tsum_mul_left,hh]
  calc
    _ = 1/(a*r)^(1/2:ℂ) * (Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2)*
        ∑' n : ℤ, Complex.exp (-(Real.pi:ℂ)/(a*r)*((n:ℂ)+Complex.I*(Complex.I*(m:ℂ)/2))^2)) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr; intro n
      rw [thetaKernel,← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
lemma thetaKernel_norm (a : ℂ) (r : ℝ) (k j : ℤ) :
    ‖thetaKernel a r k j‖ = Real.exp (-Real.pi*a.re*((j+(k:ℝ)/2)^2/r+r*(k:ℝ)^2)) := by
  rw [thetaKernel,Complex.norm_exp]
  congr 1
  simp only [← Complex.ofReal_intCast,← Complex.ofReal_pow,← Complex.ofReal_add,
    ← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_ofNat,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,mul_zero,zero_mul,sub_zero,neg_zero]

lemma theta_quadratic_bound {r : ℝ} (hr : 0<r) (x y : ℝ) :
    min (1/r) r/2*(x^2+y^2) ≤ (x+y/2)^2/r+r*y^2 := by
  have hm : 0 ≤ min (1/r) r := (lt_min (one_div_pos.mpr hr) hr).le
  calc
    _ ≤ min (1/r) r*((x+y/2)^2+y^2) := by
      have hh : (x^2+y^2)/2 ≤ (x+y/2)^2+y^2 := by
        nlinarith [sq_nonneg (x+y),sq_nonneg y]
      nlinarith [mul_le_mul_of_nonneg_left hh hm]
    _ ≤ _ := by
      simp only [mul_add,div_eq_mul_inv,one_mul]
      exact add_le_add
        (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left r⁻¹ r) (sq_nonneg (x+y/2))])
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg y))

lemma thetaKernel_summable {a : ℂ} (ha : 0<a.re) {r : ℝ} (hr : 0<r) :
    Summable (fun p : ℤ×ℤ => thetaKernel a r p.1 p.2) := by
  let c : ℝ := Real.pi*a.re*(min (1/r) r/2)
  have hc : 0<c := by dsimp [c]; exact mul_pos (mul_pos Real.pi_pos ha) (div_pos (lt_min (one_div_pos.mpr hr) hr) (by norm_num))
  have hh := (real_integer_gaussian_summable hc).mul_of_nonneg
    (real_integer_gaussian_summable hc) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
  apply Summable.of_norm_bounded hh
  intro p
  rw [thetaKernel_norm,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := theta_quadratic_bound hr (p.2:ℝ) (p.1:ℝ)
  dsimp [c]
  nlinarith [mul_le_mul_of_nonneg_left ht (mul_pos Real.pi_pos ha).le]

lemma theta_poisson {a : ℂ} (ha : 0<a.re) {r : ℝ} (hr : 0<r) :
    (∑' p : ℤ×ℤ, thetaKernel a r p.1 p.2) =
      1/a * ∑' p : ℤ×ℤ, thetaKernel (1/a) r p.1 p.2 := by
  have an : a≠0 := by intro h; simp [h] at ha
  have hA : 0<(a/(r:ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos ha hr
  have hAn : a/(r:ℂ)≠0 := by intro h; simp [h] at hA
  have hAi : 0<((Real.pi:ℂ)/(a/(r:ℂ))).re := by
    rw [div_eq_mul_inv,Complex.mul_re,Complex.inv_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos Real.pi_pos (div_pos hA (Complex.normSq_pos.mpr hAn))
  have hB : 0<((Real.pi:ℂ)*(a*r)).re := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero]
    exact mul_pos Real.pi_pos (mul_pos ha hr)
  have hmid := phase_gaussian_summable hAi hB Real.pi
  have hi : 0<(1/a).re := by
    rw [one_div,Complex.inv_re]; exact div_pos ha (Complex.normSq_pos.mpr an)
  rw [(thetaKernel_summable ha hr).tsum_prod,(thetaKernel_summable hi hr).tsum_prod]
  simp_rw [theta_first ha hr]
  rw [tsum_mul_left]
  have hswap :
      (∑' k : ℤ, ∑' m : ℤ, Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-
          (Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k)) =
      ∑' m : ℤ, ∑' k : ℤ, Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-
          (Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k) := by
    exact (show Summable (Function.uncurry fun (m k : ℤ) => Complex.exp (-(Real.pi:ℂ)/(a/(r:ℂ))*(m:ℂ)^2-(Real.pi:ℂ)*(a*r)*(k:ℂ)^2+(Real.pi:ℂ)*Complex.I*m*k)) by
      convert hmid using 1
      funext p
      simp only [Function.uncurry]
      ring_nf).tsum_comm
  rw [hswap]
  simp_rw [theta_second ha hr]
  rw [tsum_mul_left,← mul_assoc,one_div_mul_one_div,
    gaussian_scale_half_product an hr]
  congr 1
  exact (Equiv.neg ℤ).tsum_eq (fun k : ℤ => ∑' j : ℤ, thetaKernel (1/a) r k j)

end SharpPlanar

end OAI
end


-- ===== LatticeGaussian =====
section

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
noncomputable def latticePoint (p : ℤ×ℤ) : Plane := hexPoint (p.2,p.1)
lemma latticePoint_zero : latticePoint 0=0 := by
  ext i
  fin_cases i <;> simp [latticePoint,hexPoint]
lemma latticePoint_norm (p : ℤ×ℤ) :
    ‖latticePoint p‖^2=((p.2:ℝ)+(p.1:ℝ)/2)^2/b+b*(p.1:ℝ)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [latticePoint,hexPoint,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [div_pow,mul_pow,Real.sq_sqrt b_pos.le]
lemma thetaKernel_lattice (a : ℂ) (p : ℤ×ℤ) :
    thetaKernel a b p.1 p.2=Complex.exp (-(Real.pi:ℂ)*a*(‖latticePoint p‖:ℂ)^2) := by
  rw [thetaKernel]
  congr 1
  have hh : ((p.2:ℂ)+(p.1:ℂ)/2)^2/(b:ℂ)+(b:ℂ)*(p.1:ℂ)^2=(‖latticePoint p‖:ℂ)^2 := by
    exact_mod_cast (latticePoint_norm p).symm
  rw [hh]
noncomputable def spectralParameter (t : ℝ) : ℂ := (b:ℂ)*((h:ℂ)-Complex.I*t)
lemma spectralParameter_re (t : ℝ) : (spectralParameter t).re=b*h := by
  simp [spectralParameter]
lemma spectralParameter_pos (t : ℝ) : 0<(spectralParameter t).re := by
  rw [spectralParameter_re]; exact mul_pos b_pos h_pos
lemma spectralParameter_ne (t : ℝ) : spectralParameter t≠0 := by
  intro hh
  have hpos:=spectralParameter_pos t
  simp [hh] at hpos
lemma gaussianCoeff_parameter (t : ℝ) : gaussianCoeff t=(Real.pi:ℂ)*spectralParameter t := by
  unfold gaussianCoeff spectralParameter
  ring
lemma spectralGaussian_lattice (t : ℝ) (p : ℤ×ℤ) :
    spectralGaussian t (latticePoint p)=thetaKernel (spectralParameter t) b p.1 p.2 := by
  rw [thetaKernel_lattice,spectralGaussian,gaussianCoeff_parameter]
  congr 1; ring
lemma spectralGaussian_fourier_lattice (t : ℝ) (p : ℤ×ℤ) :
    𝓕 (spectralGaussian t) (latticePoint p)=
    1/spectralParameter t*thetaKernel (1/spectralParameter t) b p.1 p.2 := by
  rw [thetaKernel_lattice]
  change 𝓕 (fun x : Plane => Complex.exp (-gaussianCoeff t*(‖x‖:ℂ)^2)) (latticePoint p)=_
  rw [poisson_gaussian_plane (gaussianCoeff_re_pos t),gaussianCoeff_parameter]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have he : (Real.pi:ℂ)/((Real.pi:ℂ)*spectralParameter t)=1/spectralParameter t := by field_simp
  rw [he]
  congr 2
  field_simp
lemma spectralGaussian_hex_poisson (t : ℝ) :
    (∑' p : ℤ×ℤ, spectralGaussian t (latticePoint p)) =
      ∑' p : ℤ×ℤ, 𝓕 (spectralGaussian t) (latticePoint p) := by
  simp_rw [spectralGaussian_lattice,spectralGaussian_fourier_lattice]
  rw [tsum_mul_left,theta_poisson (spectralParameter_pos t) b_pos]
noncomputable def latticeDamping (p : ℤ×ℤ) : ℝ :=
  Real.exp (-Real.pi*b*h*‖latticePoint p‖^2)
lemma latticeDamping_nonneg (p : ℤ×ℤ) : 0≤latticeDamping p := (Real.exp_pos _).le
lemma latticeDamping_summable : Summable latticeDamping := by
  change Summable (fun p : ℤ×ℤ => Real.exp (-Real.pi*b*h*‖latticePoint p‖^2))
  have hh: Summable (fun p : ℤ×ℤ => thetaKernel (spectralParameter 0) b p.1 p.2) :=
    thetaKernel_summable (spectralParameter_pos 0) b_pos
  have hn:=hh.norm
  simpa only [← spectralGaussian_lattice,spectralGaussian_norm,latticeDamping] using hn
lemma lattice_spectral_bound (t : ℝ) (p : ℤ×ℤ) :
    ‖spectralGaussian t (latticePoint p)‖=latticeDamping p := spectralGaussian_norm t _
lemma lattice_fourier_spectral_bound {t : ℝ} (ht : |t|≤1) (p : ℤ×ℤ) :
    ‖𝓕 (spectralGaussian t) (latticePoint p)‖≤1/(b*h)*latticeDamping p := by
  rw [spectralGaussian_fourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hs : 0≤b*‖latticePoint p‖^2 := mul_nonneg b_pos.le (sq_nonneg _)
  have hh:=kernelMoment_bound 0 hs ht
  norm_num only [pow_zero,mul_one] at hh
  have he : Real.exp (-kappa*(b*‖latticePoint p‖^2))≤1 := by
    rw [Real.exp_le_one_iff]; simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg kappa_pos.le hs)
  have hu: ‖kernelMoment 0 (b*‖latticePoint p‖^2) t‖≤1/(b*h) :=
    hh.trans (by nlinarith [mul_nonneg (one_div_pos.mpr (mul_pos b_pos h_pos)).le (sub_nonneg.mpr he)])
  have heq : Real.exp (-Real.pi*h*(b*‖latticePoint p‖^2))=latticeDamping p := by
    unfold latticeDamping; congr 1; ring
  rw [heq,mul_comm]
  exact mul_le_mul_of_nonneg_right hu (latticeDamping_nonneg p)
end SharpPlanar

end OAI
end


-- ===== LatticeIntegration =====
section

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
lemma lattice_integral_hasSum {μ : Measure ℝ} {f : ℝ→ℂ} (hf : Integrable f μ)
    {K : (ℤ×ℤ)→ℝ→ℂ} (hK : ∀ p, AEStronglyMeasurable (K p) μ)
    {C : (ℤ×ℤ)→ℝ} (hC : Summable C)
    (hb : ∀ᵐ t ∂μ, ∀ p, ‖K p t‖≤C p) :
    HasSum (fun p => ∫ t, K p t*f t ∂μ)
      (∫ t, (∑' p, K p t)*f t ∂μ) := by
  apply hasSum_integral_of_dominated_convergence (fun p t => C p*‖f t‖)
  · intro p; exact (hK p).mul hf.aestronglyMeasurable
  · intro p
    filter_upwards [hb] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht p) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t => hC.mul_right ‖f t‖
  · simpa only [tsum_mul_right] using hf.norm.const_mul (∑' p, C p)
  · filter_upwards [hb] with t ht
    have hs : Summable (fun p => K p t) := Summable.of_norm_bounded hC (ht)
    exact hs.hasSum.mul_right (f t)
lemma lattice_direct_hasSum {μ : Measure ℝ} {f : ℝ→ℂ} (hf : Integrable f μ) :
    HasSum (fun p : ℤ×ℤ => gaussianSpectral μ f (latticePoint p))
      (∫ t, (∑' p : ℤ×ℤ, spectralGaussian t (latticePoint p))*f t ∂μ) := by
  apply lattice_integral_hasSum hf
    (fun p => ((spectralGaussian_continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    latticeDamping_summable
  exact Filter.Eventually.of_forall fun t p => (lattice_spectral_bound t p).le
lemma lattice_transform_hasSum {μ : Measure ℝ} [SFinite μ] {f : ℝ→ℂ}
    (hf : Integrable f μ) (ht : ∀ᵐ t ∂μ, |t|≤1) :
    HasSum (fun p : ℤ×ℤ => 𝓕 (gaussianSpectral μ f) (latticePoint p))
      (∫ t, (∑' p : ℤ×ℤ, 𝓕 (spectralGaussian t) (latticePoint p))*f t ∂μ) := by
  have hm (p : ℤ×ℤ) : AEStronglyMeasurable (fun t : ℝ => 𝓕 (spectralGaussian t) (latticePoint p)) μ := by
    simp_rw [spectralGaussian_fourier]
    exact (continuous_const.mul (continuous_kernelMoment 0 _)).aestronglyMeasurable
  have hh := lattice_integral_hasSum hf hm
    (latticeDamping_summable.mul_left (1/(b*h)))
    (ht.mono fun t ht p => lattice_fourier_spectral_bound ht p)
  convert hh using 1
  funext p
  exact spectralGaussian_fourier_integral hf (latticePoint p)
lemma gaussianSpectral_hex_poisson {μ : Measure ℝ} [SFinite μ] {f : ℝ→ℂ}
    (hf : Integrable f μ) (ht : ∀ᵐ t ∂μ, |t|≤1) :
    (∑' p : ℤ×ℤ, gaussianSpectral μ f (latticePoint p)) =
      ∑' p : ℤ×ℤ, 𝓕 (gaussianSpectral μ f) (latticePoint p) := by
  rw [(lattice_direct_hasSum hf).tsum_eq,(lattice_transform_hasSum hf ht).tsum_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => congrArg (fun z : ℂ => z*f t) (spectralGaussian_hex_poisson t)
end SharpPlanar

end OAI
end


-- ===== LatticePoisson =====
section

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
structure HasLatticePoisson (f : Plane→ℂ) : Prop where
  integrable : Integrable f
  summable : Summable (fun p : ℤ×ℤ => f (latticePoint p))
  fourier_summable : Summable (fun p : ℤ×ℤ => 𝓕 f (latticePoint p))
  eq : (∑' p : ℤ×ℤ, f (latticePoint p))=∑' p : ℤ×ℤ, 𝓕 f (latticePoint p)
lemma HasLatticePoisson.add {f g : Plane→ℂ} (hf : HasLatticePoisson f)
    (hg : HasLatticePoisson g) : HasLatticePoisson (fun x => f x+g x) where
  integrable := hf.integrable.add hg.integrable
  summable := hf.summable.add hg.summable
  fourier_summable := by
    simp_rw [fourier_add_integrable hf.integrable hg.integrable]
    exact hf.fourier_summable.add hg.fourier_summable
  eq := by
    simp_rw [fourier_add_integrable hf.integrable hg.integrable]
    rw [hf.summable.tsum_add hg.summable,hf.fourier_summable.tsum_add hg.fourier_summable,
      hf.eq,hg.eq]
lemma HasLatticePoisson.zero : HasLatticePoisson (fun _ : Plane => (0 : ℂ)) where
  integrable := integrable_zero _ _ _
  summable := summable_zero
  fourier_summable := by
    simp only [Real.fourier_eq',smul_zero,integral_zero]
    exact summable_zero
  eq := by simp [Real.fourier_eq']
lemma HasLatticePoisson.finset_sum {ι : Type*} (s : Finset ι) (f : ι→Plane→ℂ)
    (hf : ∀ j∈s, HasLatticePoisson (f j)) :
    HasLatticePoisson (fun x => ∑ j∈s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasLatticePoisson.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
lemma gaussianSpectral_hasPoisson {μ : Measure ℝ} [SFinite μ] {f : ℝ→ℂ}
    (hf : Integrable f μ) (ht : ∀ᵐ t ∂μ, |t|≤1) : HasLatticePoisson (gaussianSpectral μ f) where
  integrable := gaussianSpectral_integrable hf
  summable := (lattice_direct_hasSum hf).summable
  fourier_summable := (lattice_transform_hasSum hf ht).summable
  eq := gaussianSpectral_hex_poisson hf ht
lemma gaussianSpectral_dirac_hasPoisson {t : ℝ} (ht : |t|≤1) (c : ℂ) :
    HasLatticePoisson (gaussianSpectral (Measure.dirac t) (fun _ => c)) := by
  apply gaussianSpectral_hasPoisson (integrable_dirac (by finiteness))
  simpa only [ae_dirac_eq,Filter.eventually_pure] using ht
lemma density_piece_hasPoisson (p : CardinalData) {j : ℕ} (hj : j<6) :
    HasLatticePoisson (gaussianSpectral
      (volume.restrict (Set.Icc ((j:ℝ)/6) (((j:ℝ)+1)/6))) (density p j)) := by
  apply gaussianSpectral_hasPoisson (density_piece_integrable p hj)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hj' : (j:ℝ)≤5 := by exact_mod_cast Nat.le_of_lt_succ hj
  have h0 : 0≤(j:ℝ) := Nat.cast_nonneg _
  have ht0 : 0≤t := by linarith [ht.1]
  rw [abs_of_nonneg ht0]
  linarith [ht.2]
lemma qComplex_hasPoisson (p : CardinalData) : HasLatticePoisson (qComplex p) := by
  apply HasLatticePoisson.add
  · apply HasLatticePoisson.add
    · apply gaussianSpectral_dirac_hasPoisson
      norm_num
    · apply HasLatticePoisson.finset_sum
      intro j hj
      apply gaussianSpectral_dirac_hasPoisson
      rw [abs_of_nonneg (by positivity)]
      have hj' : (j:ℝ)≤6 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      linarith
  · apply HasLatticePoisson.finset_sum
    intro j hj
    exact density_piece_hasPoisson p (Finset.mem_range.mp hj)
lemma qk_lattice_summable (p : CardinalData) :
    Summable (fun n : ℤ×ℤ => qSchwartz p (latticePoint n)) ∧
    Summable (fun n : ℤ×ℤ => kSchwartz p (latticePoint n)) := by
  constructor
  · simpa only [Function.comp_def,Complex.reCLM_apply,qComplex_re] using
      (qComplex_hasPoisson p).summable.mapL Complex.reCLM
  · have hh := (qComplex_hasPoisson p).fourier_summable.mapL Complex.reCLM
    simpa only [Function.comp_def,Complex.reCLM_apply,qComplex_fourier,← kSchwartz_apply] using hh
lemma qk_lattice_poisson (p : CardinalData) :
    (∑' n : ℤ×ℤ, qSchwartz p (latticePoint n))=
      ∑' n : ℤ×ℤ, kSchwartz p (latticePoint n) := by
  have hh := congrArg Complex.re (qComplex_hasPoisson p).eq
  rw [Complex.re_tsum (qComplex_hasPoisson p).summable,
    Complex.re_tsum (qComplex_hasPoisson p).fourier_summable] at hh
  simpa only [qComplex_re,qComplex_fourier,← kSchwartz_apply] using hh
lemma pair_lattice_poisson (p q : CardinalData) :
    (∑' n : ℤ×ℤ, pairLeft p q (latticePoint n))=
      ∑' n : ℤ×ℤ, pairRight p q (latticePoint n) := by
  change (∑' n : ℤ×ℤ, (qSchwartz p (latticePoint n)+kSchwartz q (latticePoint n)))=
    ∑' n : ℤ×ℤ, (qSchwartz q (latticePoint n)+kSchwartz p (latticePoint n))
  rw [(qk_lattice_summable p).1.tsum_add (qk_lattice_summable q).2,
    (qk_lattice_summable q).1.tsum_add (qk_lattice_summable p).2,
    qk_lattice_poisson p,qk_lattice_poisson q,add_comm]
end SharpPlanar

end OAI
end


namespace OAI.SharpPlanar
open MeasureTheory
open scoped FourierTransform BigOperators

private lemma memℓp_of_summable_pair (x : ℕ → ℝ × ℝ)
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

private noncomputable def mkX (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) : X :=
  ⟨fun ni => if ni.2 then (x ni.1.val).2 else (x ni.1.val).1, memℓp_of_summable_pair x hx⟩

private lemma cardinal_eq_F (C c₀ d₀ : ℝ) (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (s : ℝ) :
    cardinal ⟨C, c₀, d₀, mkX x hx⟩ s =
      ((C : ℂ) * (Pcoeff 0 * Complex.exp (Complex.I * Real.pi * ((0 : ℝ) : ℂ) * s) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * Complex.exp (Complex.I * Real.pi * (((j : ℝ) / 6 : ℝ) : ℂ) * s)) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, mkX x hx⟩ j t * Complex.exp (Complex.I * Real.pi * t * s)).re := by
  unfold cardinal
  simp_rw [spectral_dirac_eq, spectral_interval_direct]
  congr 1
  congr 1
  · simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have he : (((Real.pi * ((j : ℝ) / 6) * s : ℝ) : ℂ) * Complex.I) =
        Complex.I * Real.pi * (((j : ℝ) / 6 : ℝ) : ℂ) * s := by push_cast; ring
    rw [he]; ring
  · apply Finset.sum_congr rfl
    intro j _
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [directKernel]
    simp only [pow_zero, one_mul]

private lemma K_zero_eq_F (C c₀ d₀ : ℝ) (x : ℕ → ℝ × ℝ)
    (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|)) (s : ℝ) :
    K ⟨C, c₀, d₀, mkX x hx⟩ 0 s =
      ((C : ℂ) * (Pcoeff 0 * (lambda 0 * Complex.exp (Complex.I * Real.pi * z 0 * s)) +
        ∑ j ∈ Finset.Icc 1 6, 2 * Pcoeff j * (lambda ((j : ℝ) / 6) * Complex.exp (Complex.I * Real.pi * z ((j : ℝ) / 6) * s))) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density ⟨C, c₀, d₀, mkX x hx⟩ j t * (lambda t * Complex.exp (Complex.I * Real.pi * z t * s))).re := by
  unfold K kernelMoment
  simp only [pow_zero, mul_one]

private lemma fourier_eq_fourierIntegral_H1 (f : Plane → ℝ) (ξ : Plane) :
    fourier f ξ = 𝓕 (fun x : Plane => (f x : ℂ)) ξ := by
  rw [fourier, Real.fourier_eq']
  simp only [smul_eq_mul]
  congr 1; funext x; ring

private lemma nonzero_swap_H1 {p : ℤ × ℤ} (hp : p ≠ 0) : (p.2, p.1) ≠ 0 := fun hh =>
  hp (Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh))

private lemma mkX_false (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|))
    (n : Node) : (mkX x hx) (n, false) = (x n.1).1 := rfl

private lemma mkX_true (x : ℕ → ℝ × ℝ) (hx : Summable (fun n : ℕ => |(x n).1| + |(x n).2|))
    (n : Node) : (mkX x hx) (n, true) = (x n.1).2 := rfl

private lemma Pcoeff_eq_Pc :
    Pcoeff = (fun | 0 => (5 : ℂ) | 1 => -1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 2 => 1 + 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 3 => -2 | 4 => -1 / 2 + Complex.I * ↑(Real.sqrt 3 / 2) | 5 => -1 - 2 * Complex.I * ↑(Real.sqrt 3 / 2) | 6 => 1 | _ => 0) := by
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> (simp [Pcoeff, b]; try ring)

end OAI.SharpPlanar

open scoped FourierTransform in
theorem OMA.solution : OMA.R_mo_454107_R2.H1 := by
  dsimp only [OMA.R_mo_454107_R2.H1]
  intro p q hs1 hs2 hzero hpos hneg hnonneg
  let p1 : OAI.SharpPlanar.CardinalData := ⟨p.1, p.2.1, p.2.2.1, OAI.SharpPlanar.mkX p.2.2.2 hs1⟩
  let p2 : OAI.SharpPlanar.CardinalData := ⟨q.1, q.2.1, q.2.2.1, OAI.SharpPlanar.mkX q.2.2.2 hs2⟩
  have hkm : ∀ s t : ℝ,
      (Complex.I / ((↑(Real.sqrt 3 / 2) : ℂ) * ((t : ℂ) + Complex.I * (2 / 5 : ℂ)))) *
        Complex.exp (Complex.I * ↑Real.pi * (-(4 / 3 : ℂ) / ((t : ℂ) + Complex.I * (2 / 5 : ℂ)) - Complex.I * (2 / 5 : ℂ)) * ↑s) =
      OAI.SharpPlanar.lambda t * Complex.exp (Complex.I * ↑Real.pi * OAI.SharpPlanar.z t * ↑s) := by
    intro s t
    simp only [OAI.SharpPlanar.lambda, OAI.SharpPlanar.z, OAI.SharpPlanar.b, OAI.SharpPlanar.h, OAI.SharpPlanar.B]
    push_cast; rfl
  have hcard1 : ∀ s : ℝ,
      OAI.SharpPlanar.cardinal p1 s + OAI.SharpPlanar.K p2 0 s =
      (let b : ℝ := √3 / 2
       let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
       let Pc : ℕ → ℂ := fun | 0 => 5 | 1 => -1+2*Complex.I*b | 2 => 1+2*Complex.I*b | 3 => -2 | 4 => -1/2+Complex.I*b | 5 => -1-2*Complex.I*b | 6 => 1 | _ => 0
       let u (n j : ℕ) (t : ℝ) : ℂ := -2*(Real.pi:ℂ)^2*Complex.exp (-Complex.I*Real.pi*t*n)*∑ l ∈ Finset.Icc (j+1) 6, ((l:ℂ)/6-t)*Pc l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)
       let v (n j : ℕ) (t : ℝ) : ℂ := 2*Complex.I*Real.pi*Complex.exp (-Complex.I*Real.pi*t*n)*∑ l ∈ Finset.Icc (j+1) 6, Pc l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)
       let D (r : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (j : ℕ) (t : ℝ) : ℂ :=
         (r.2.1:ℂ)*u 0 j t + (r.2.2.1:ℂ)*v 0 j t + ∑' n : {n:ℕ // 0<n ∧ n%12 ∈ R}, (((r.2.2.2 n.1).1:ℂ)*u n.1 j t + ((r.2.2.2 n.1).2:ℂ)*v n.1 j t)
       let F (g : ℝ→ℂ) (r : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) : ℝ :=
         ((r.1:ℂ)*(Pc 0*g 0 + ∑ j ∈ Finset.Icc 1 6, 2*Pc j*g ((j:ℝ)/6)) + ∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, D r j t * g t).re
       let km (s t : ℝ) : ℂ := (Complex.I/((b:ℂ)*((t:ℂ)+Complex.I*(2/5:ℂ))))*Complex.exp (Complex.I*Real.pi*(-(4/3:ℂ)/((t:ℂ)+Complex.I*(2/5:ℂ))-Complex.I*(2/5:ℂ))*s)
       F (fun t => Complex.exp (Complex.I*Real.pi*t*s)) p + F (km s) q) := by
    intro s
    rw [OAI.SharpPlanar.cardinal_eq_F, OAI.SharpPlanar.K_zero_eq_F]
    dsimp only [p1, p2, OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.mkX_false, OAI.SharpPlanar.mkX_true, OAI.SharpPlanar.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  have hcard2 : ∀ s : ℝ,
      OAI.SharpPlanar.cardinal p2 s + OAI.SharpPlanar.K p1 0 s =
      (let b : ℝ := √3 / 2
       let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
       let Pc : ℕ → ℂ := fun | 0 => 5 | 1 => -1+2*Complex.I*b | 2 => 1+2*Complex.I*b | 3 => -2 | 4 => -1/2+Complex.I*b | 5 => -1-2*Complex.I*b | 6 => 1 | _ => 0
       let u (n j : ℕ) (t : ℝ) : ℂ := -2*(Real.pi:ℂ)^2*Complex.exp (-Complex.I*Real.pi*t*n)*∑ l ∈ Finset.Icc (j+1) 6, ((l:ℂ)/6-t)*Pc l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)
       let v (n j : ℕ) (t : ℝ) : ℂ := 2*Complex.I*Real.pi*Complex.exp (-Complex.I*Real.pi*t*n)*∑ l ∈ Finset.Icc (j+1) 6, Pc l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)
       let D (r : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (j : ℕ) (t : ℝ) : ℂ :=
         (r.2.1:ℂ)*u 0 j t + (r.2.2.1:ℂ)*v 0 j t + ∑' n : {n:ℕ // 0<n ∧ n%12 ∈ R}, (((r.2.2.2 n.1).1:ℂ)*u n.1 j t + ((r.2.2.2 n.1).2:ℂ)*v n.1 j t)
       let F (g : ℝ→ℂ) (r : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) : ℝ :=
         ((r.1:ℂ)*(Pc 0*g 0 + ∑ j ∈ Finset.Icc 1 6, 2*Pc j*g ((j:ℝ)/6)) + ∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, D r j t * g t).re
       let km (s t : ℝ) : ℂ := (Complex.I/((b:ℂ)*((t:ℂ)+Complex.I*(2/5:ℂ))))*Complex.exp (Complex.I*Real.pi*(-(4/3:ℂ)/((t:ℂ)+Complex.I*(2/5:ℂ))-Complex.I*(2/5:ℂ))*s)
       F (fun t => Complex.exp (Complex.I*Real.pi*t*s)) q + F (km s) p) := by
    intro s
    rw [OAI.SharpPlanar.cardinal_eq_F, OAI.SharpPlanar.K_zero_eq_F]
    dsimp only [p1, p2, OAI.SharpPlanar.density, OAI.SharpPlanar.u, OAI.SharpPlanar.v]
    simp_rw [OAI.SharpPlanar.mkX_false, OAI.SharpPlanar.mkX_true, OAI.SharpPlanar.Pcoeff_eq_Pc, ← hkm]
    dsimp only [OAI.SharpPlanar.Node, OAI.SharpPlanar.residues]
  let L := OAI.SharpPlanar.pairLeft p1 p2
  let R := OAI.SharpPlanar.pairRight p1 p2
  have hL_lat : ∀ z : ℤ × ℤ, z ≠ 0 → L (OAI.SharpPlanar.latticePoint z) = 0 := by
    intro z hz
    rw [OAI.SharpPlanar.pairLeft_apply]
    change Real.exp _ * (OAI.SharpPlanar.cardinal p1 (OAI.SharpPlanar.b * ‖OAI.SharpPlanar.hexPoint (z.2, z.1)‖ ^ 2) +
      OAI.SharpPlanar.K p2 0 (OAI.SharpPlanar.b * ‖OAI.SharpPlanar.hexPoint (z.2, z.1)‖ ^ 2)) = 0
    rw [OAI.SharpPlanar.hexPoint_radius]
    have hnd := (OAI.SharpPlanar.hexNode (z.2, z.1) (OAI.SharpPlanar.nonzero_swap_H1 hz)).prop
    have hz0 : OAI.SharpPlanar.cardinal p1 (OAI.SharpPlanar.hexNat (z.2, z.1)) +
        OAI.SharpPlanar.K p2 0 (OAI.SharpPlanar.hexNat (z.2, z.1)) = 0 := by
      rw [hcard1]; exact (hzero _ hnd.1 hnd.2).1
    rw [hz0, mul_zero]
  have hR_lat : ∀ z : ℤ × ℤ, z ≠ 0 → R (OAI.SharpPlanar.latticePoint z) = 0 := by
    intro z hz
    rw [OAI.SharpPlanar.pairRight_apply]
    change Real.exp _ * (OAI.SharpPlanar.cardinal p2 (OAI.SharpPlanar.b * ‖OAI.SharpPlanar.hexPoint (z.2, z.1)‖ ^ 2) +
      OAI.SharpPlanar.K p1 0 (OAI.SharpPlanar.b * ‖OAI.SharpPlanar.hexPoint (z.2, z.1)‖ ^ 2)) = 0
    rw [OAI.SharpPlanar.hexPoint_radius]
    have hnd := (OAI.SharpPlanar.hexNode (z.2, z.1) (OAI.SharpPlanar.nonzero_swap_H1 hz)).prop
    have hz0 : OAI.SharpPlanar.cardinal p2 (OAI.SharpPlanar.hexNat (z.2, z.1)) +
        OAI.SharpPlanar.K p1 0 (OAI.SharpPlanar.hexNat (z.2, z.1)) = 0 := by
      rw [hcard2]; exact (hzero _ hnd.1 hnd.2).2
    rw [hz0, mul_zero]
  have horig_eq : L 0 = R 0 := by
    have hh := OAI.SharpPlanar.pair_lattice_poisson p1 p2
    change (∑' z : ℤ × ℤ, L (OAI.SharpPlanar.latticePoint z)) = ∑' z : ℤ × ℤ, R (OAI.SharpPlanar.latticePoint z) at hh
    rw [tsum_eq_single (0 : ℤ × ℤ) hL_lat, tsum_eq_single (0 : ℤ × ℤ) hR_lat,
      OAI.SharpPlanar.latticePoint_zero] at hh
    exact hh
  have hR0_pos : 0 < R 0 := by
    rw [OAI.SharpPlanar.pairRight_apply]
    norm_num only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, one_mul]
    rw [hcard2]; exact hpos
  have hL0_pos : 0 < L 0 := horig_eq ▸ hR0_pos
  let nc : ℝ := (OAI.SharpPlanar.b * L 0)⁻¹
  have hnc_pos : 0 < nc := inv_pos.mpr (mul_pos OAI.SharpPlanar.b_pos hL0_pos)
  let cand : SchwartzMap OAI.SharpPlanar.Plane ℝ :=
    nc • OAI.SharpPlanar.dilateSchwartz L OAI.SharpPlanar.scaleFactor OAI.SharpPlanar.scaleFactor_pos.ne'
  have hcand_fourier : ∀ ξ : OAI.SharpPlanar.Plane,
      OAI.SharpPlanar.fourier cand ξ = ((R (OAI.SharpPlanar.scaleFactor⁻¹ • ξ) / L 0 : ℝ) : ℂ) := by
    intro ξ
    rw [OAI.SharpPlanar.fourier_eq_fourierIntegral_H1]
    change 𝓕 (fun x : OAI.SharpPlanar.Plane => ((nc * L (OAI.SharpPlanar.scaleFactor • x) : ℝ) : ℂ)) ξ = _
    rw [OAI.SharpPlanar.plane_fourier_real_const,
      OAI.SharpPlanar.plane_fourier_dilation (fun x => (L x : ℂ)) OAI.SharpPlanar.scaleFactor_pos.ne',
      OAI.SharpPlanar.scaleFactor_inv_sq,
      show 𝓕 (fun x => (L x : ℂ)) (OAI.SharpPlanar.scaleFactor⁻¹ • ξ) = (R (OAI.SharpPlanar.scaleFactor⁻¹ • ξ) : ℂ) from
        OAI.SharpPlanar.pair_fourier p1 p2 _]
    simp only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    dsimp [nc]; field_simp [OAI.SharpPlanar.b_pos.ne', hL0_pos.ne']
  refine ⟨cand, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    change nc * L (OAI.SharpPlanar.scaleFactor • x) = nc * L (OAI.SharpPlanar.scaleFactor • y)
    rw [OAI.SharpPlanar.pairLeft_radial p1 p2 (x := OAI.SharpPlanar.scaleFactor • x)
      (y := OAI.SharpPlanar.scaleFactor • y) (by simp only [norm_smul, hxy])]
  · change OAI.SharpPlanar.fourier cand 0 = 1
    rw [hcand_fourier, smul_zero, ← horig_eq, div_self hL0_pos.ne']; norm_num
  · change nc * L (OAI.SharpPlanar.scaleFactor • 0) = 2 / Real.sqrt 3
    rw [smul_zero]; dsimp [nc]
    have hb := OAI.SharpPlanar.b_pos.ne'
    have he := hL0_pos.ne'
    simp only [OAI.SharpPlanar.b]; field_simp
  · intro ξ
    change (OAI.SharpPlanar.fourier cand ξ).im = 0 ∧ 0 ≤ (OAI.SharpPlanar.fourier cand ξ).re
    rw [hcand_fourier]
    refine ⟨rfl, div_nonneg ?_ hL0_pos.le⟩
    rw [OAI.SharpPlanar.pairRight_apply]
    apply mul_nonneg (Real.exp_pos _).le
    rw [hcard2]
    exact hnonneg _ (mul_nonneg OAI.SharpPlanar.b_pos.le (sq_nonneg _))
  · intro x hx
    change nc * L (OAI.SharpPlanar.scaleFactor • x) ≤ 0
    rw [OAI.SharpPlanar.pairLeft_apply, OAI.SharpPlanar.scaled_radius]
    apply mul_nonpos_of_nonneg_of_nonpos hnc_pos.le
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    rw [hcard1]
    exact hneg _ (by nlinarith [norm_nonneg x])
