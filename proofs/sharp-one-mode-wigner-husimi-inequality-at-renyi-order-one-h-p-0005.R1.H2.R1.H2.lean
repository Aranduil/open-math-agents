import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

-- Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1.H2
-- Proves density of normalized polynomial-Gaussian wavefunctions in F^1
-- (weighted Husimi L^{1/2} seminorm) via Bargmann reproducing formula, box truncation,
-- grid discretization to finite coherent superpositions, Hermite truncation, and L^2 normalization.
-- Credit: @knewberg

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform RealInnerProductSpace
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

/-! ### Section 1: Coherent states, Bargmann overlap `d_B`, and reproducing kernel -/

private noncomputable def d_B (f : Wavefunction) (xp : PhaseSpace) : ℂ :=
  ∫ t : ℝ, conj (coherent xp t) * f t

private lemma d_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma d_rpow_neg_quarter_mul_sqrt :
    Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.sqrt Real.pi = Real.rpow Real.pi ((1 : ℝ) / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change Real.pi ^ (-(1 : ℝ) / 4) * Real.sqrt Real.pi = Real.pi ^ ((1 : ℝ) / 4)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
  norm_num

private lemma d_rpow_neg_quarter_mul_quarter :
    Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi ((1 : ℝ) / 4) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change Real.pi ^ (-(1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = 1
  rw [← Real.rpow_add hpi]
  norm_num

private lemma d_coherent_norm (xp : PhaseSpace) (t : ℝ) :
    ‖coherent xp t‖ = Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - xp.1) ^ 2) / 2) := by
  unfold coherent
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrp : 0 < Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi (-(1 : ℝ) / 4)
  have h1 : ‖Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ)‖ = Real.exp (-((t - xp.1) ^ 2) / 2) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
  have h2 : ‖Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [abs_of_pos hrp, h1, h2, mul_one]

private lemma d_coherent_normSq (xp : PhaseSpace) (t : ℝ) :
    Complex.normSq (coherent xp t) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
  rw [Complex.normSq_eq_norm_sq, d_coherent_norm, mul_pow, d_rpow_neg_quarter_sq, sq, ← Real.exp_add]
  congr 2; ring

private lemma d_coherent_norm_le (xp : PhaseSpace) (t : ℝ) :
    ‖coherent xp t‖ ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := by
  rw [d_coherent_norm]
  have hrp : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg Real.pi_pos.le _
  have hexp : Real.exp (-((t - xp.1) ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (t - xp.1)]
  nlinarith

private lemma d_coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma d_coherent_memLp (xp : PhaseSpace) : MemLp (coherent xp) 2 volume := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, d_coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  exact (memLp_two_iff_integrable_sq_norm (d_coherent_continuous xp).aestronglyMeasurable).2 hint_sq

private lemma d_integrable_conj_coherent_mul {f : Wavefunction} (hf : MemLp f 2 volume)
    (xp : PhaseSpace) :
    Integrable (fun t : ℝ => conj (coherent xp t) * f t) volume := by
  have hc2 : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (d_coherent_continuous xp).aestronglyMeasurable).1 (d_coherent_memLp xp)
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hdom : Integrable (fun t : ℝ => (‖coherent xp t‖ ^ 2 + ‖f t‖ ^ 2) / 2) volume :=
    (hc2.add hf2).div_const 2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => conj (coherent xp t) * f t) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (d_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
  simp only [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]

private lemma d_sqrt_pureHusimi_eq (f : Wavefunction) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) = ‖d_B f xp‖ / Real.sqrt (2 * Real.pi) := by
  unfold pureHusimi d_B
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma d_B_continuous {f : Wavefunction} (hf : MemLp f 2 volume) :
    Continuous (d_B f) := by
  unfold d_B
  rw [continuous_iff_continuousAt]
  intro xp0
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2)) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [sub_eq_add_neg] using h0.comp_sub_right xp0.1
  have hbound_int : Integrable
      (fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2) volume :=
    ((hg.const_mul _).add hf2).div_const 2
  have hnhds : ∀ᶠ xp : PhaseSpace in 𝓝 xp0, |xp.1 - xp0.1| < 1 := by
    have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simp)
  refine continuousAt_of_dominated
    (bound := fun t : ℝ =>
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
        ‖f t‖ ^ 2) / 2)
    ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun xp =>
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (d_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · refine hnhds.mono fun xp hxp => Eventually.of_forall fun t => ?_
    simp only [norm_mul, Complex.norm_conj]
    have hsq : ‖coherent xp t‖ ^ 2 ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, d_coherent_normSq, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hdx : (xp.1 - xp0.1) ^ 2 ≤ 1 := by
        have h1 : |xp.1 - xp0.1| ≤ 1 := le_of_lt hxp
        rw [← sq_abs]
        nlinarith [abs_nonneg (xp.1 - xp0.1)]
      have hsplit : (t - xp0.1) ^ 2 ≤ 2 * (t - xp.1) ^ 2 + 2 * (xp.1 - xp0.1) ^ 2 := by
        nlinarith [sq_nonneg ((t - xp.1) - (xp.1 - xp0.1))]
      nlinarith
    nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * f t) := by
      unfold coherent
      fun_prop
    exact hc.continuousAt

private lemma d_integrable_B_of_sqrt_pureHusimi {f : Wavefunction} (hf : MemLp f 2 volume)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi f xp)) volume) :
    Integrable (d_B f) volume := by
  have hnorm : Integrable (fun xp : PhaseSpace => ‖d_B f xp‖) volume := by
    have hmul := hQ.const_mul (Real.sqrt (2 * Real.pi))
    have heq : (fun xp : PhaseSpace => Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f xp)) =
        fun xp : PhaseSpace => ‖d_B f xp‖ := by
      ext xp
      rw [d_sqrt_pureHusimi_eq, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
    rwa [heq] at hmul
  exact (integrable_norm_iff (d_B_continuous hf).aestronglyMeasurable).mp hnorm

private lemma d_integrable_sqrt_pureHusimi_of_B {f : Wavefunction}
    (hBf : Integrable (d_B f) volume) :
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi f xp)) volume := by
  simp_rw [d_sqrt_pureHusimi_eq]
  exact hBf.norm.div_const _

private lemma d_B_add {f g : Wavefunction} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (xp : PhaseSpace) :
    d_B (fun t => f t + g t) xp = d_B f xp + d_B g xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (f t + g t)) =
      fun t : ℝ => conj (coherent xp t) * f t + conj (coherent xp t) * g t := by
    ext t; ring
  rw [hmul, integral_add (d_integrable_conj_coherent_mul hf xp) (d_integrable_conj_coherent_mul hg xp)]

private lemma d_B_sub {f g : Wavefunction} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (xp : PhaseSpace) :
    d_B (fun t => f t - g t) xp = d_B f xp - d_B g xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (f t - g t)) =
      fun t : ℝ => conj (coherent xp t) * f t - conj (coherent xp t) * g t := by
    ext t; ring
  rw [hmul, integral_sub (d_integrable_conj_coherent_mul hf xp) (d_integrable_conj_coherent_mul hg xp)]

private lemma d_B_const_mul (c : ℂ) (f : Wavefunction) (xp : PhaseSpace) :
    d_B (fun t => c * f t) xp = c * d_B f xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (c * f t)) =
      fun t : ℝ => c * (conj (coherent xp t) * f t) := by
    ext t; ring
  rw [hmul, integral_const_mul]

private lemma d_B_sum {ι : Type*} (s : Finset ι) (g : ι → Wavefunction)
    (hg : ∀ i ∈ s, MemLp (g i) 2 volume) (xp : PhaseSpace) :
    d_B (fun t => ∑ i ∈ s, g i t) xp = ∑ i ∈ s, d_B (g i) xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * ∑ i ∈ s, g i t) =
      fun t : ℝ => ∑ i ∈ s, conj (coherent xp t) * g i t := by
    ext t; rw [Finset.mul_sum]
  rw [hmul, integral_finsetSum s fun i hi => d_integrable_conj_coherent_mul (hg i hi) xp]

private lemma d_coherent_inner (xp yq : PhaseSpace) :
    d_B (coherent yq) xp =
      Complex.exp ((-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4 : ℝ) : ℂ) +
        Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) := by
  unfold d_B
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpt : ∀ t : ℝ,
      conj (coherent xp t) * coherent yq t =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ) ^ 2)) := by
    intro t
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hpi_sq :
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, d_rpow_neg_quarter_sq]
    have hexp :
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ))) =
        Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ) ^ 2)) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ)))
          = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              (Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hpi_sq, hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self
      (fun s : ℝ => Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
        Complex.exp (-((1 : ℝ) : ℂ) * (s : ℂ) ^ 2)) ((xp.1 + yq.1) / 2),
    fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 : ℝ) : ℂ).re)]
  have hsqrt_pi : ((Real.pi : ℂ) / ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.ofReal_one, div_one, ← Complex.ofReal_cpow hpi.le, Real.sqrt_eq_rpow]
  rw [hsqrt_pi]
  have hcancel : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), Complex.ofReal_one]
  calc
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) *
          Complex.exp (-((yq.2 - xp.2 : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ))))
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          (Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((yq.2 - xp.2 : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ)))) := by ring
    _ = Complex.exp ((-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4 : ℝ) : ℂ) +
          Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) := by
          rw [hcancel, one_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring

private lemma d_coherent_inner_norm (xp yq : PhaseSpace) :
    ‖d_B (coherent yq) xp‖ = Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) := by
  rw [d_coherent_inner, Complex.norm_exp]
  congr 1
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]
  simp

private lemma d_integrable_exp_2d (a x0 p0 : ℝ) (ha : 0 < a) :
    Integrable (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) volume := by
  have hx : Integrable (fun x : ℝ => Real.exp (-a * (x - x0) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right x0
  have hp : Integrable (fun p : ℝ => Real.exp (-a * (p - p0) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right p0
  have heq : (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) =
      fun xp : ℝ × ℝ => Real.exp (-a * (xp.1 - x0) ^ 2) * Real.exp (-a * (xp.2 - p0) ^ 2) := by
    ext xp; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact hx.mul_prod hp

private lemma d_integral_exp_2d (a x0 p0 : ℝ) (ha : 0 < a) :
    (∫ xp : PhaseSpace, Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) = Real.pi / a := by
  have heq : (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) =
      fun xp : ℝ × ℝ => Real.exp (-a * (xp.1 - x0) ^ 2) * Real.exp (-a * (xp.2 - p0) ^ 2) := by
    ext xp; rw [← Real.exp_add]; congr 1; ring
  change (∫ xp : ℝ × ℝ, Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2)) ∂(volume.prod volume)) = _
  rw [heq,
    integral_prod_mul (f := fun x : ℝ => Real.exp (-a * (x - x0) ^ 2))
      (g := fun p : ℝ => Real.exp (-a * (p - p0) ^ 2)),
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) x0,
    integral_sub_right_eq_self (fun p : ℝ => Real.exp (-a * p ^ 2)) p0,
    integral_gaussian a, Real.mul_self_sqrt (by positivity)]

private lemma d_coherent_inner_integrable (yq : PhaseSpace) :
    Integrable (d_B (coherent yq)) volume := by
  have hcont : Continuous (d_B (coherent yq)) := d_B_continuous (d_coherent_memLp yq)
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
  have heq : (fun xp : PhaseSpace => ‖d_B (coherent yq) xp‖) =
      fun xp : PhaseSpace => Real.exp (-(1 / 4 : ℝ) * ((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2)) := by
    ext xp; rw [d_coherent_inner_norm]; congr 1; ring
  rw [heq]
  exact d_integrable_exp_2d (1 / 4) yq.1 yq.2 (by norm_num)

private lemma d_coherent_inner_integral_norm (yq : PhaseSpace) :
    (∫ xp : PhaseSpace, ‖d_B (coherent yq) xp‖) = 4 * Real.pi := by
  have heq : (fun xp : PhaseSpace => ‖d_B (coherent yq) xp‖) =
      fun xp : PhaseSpace => Real.exp (-(1 / 4 : ℝ) * ((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2)) := by
    ext xp; rw [d_coherent_inner_norm]; congr 1; ring
  rw [heq, d_integral_exp_2d (1 / 4) yq.1 yq.2 (by norm_num)]
  ring

/-! ### Section 2: Reproducing identity, Bargmann uniqueness, and `L^2 ≤ M / √(2π)` -/

private lemma d_reproducing_kernel_integral (xp : PhaseSpace) (t : ℝ) :
    (∫ yq : PhaseSpace, conj (coherent yq t) * d_B (coherent yq) xp) =
      (2 * Real.pi : ℂ) * conj (coherent xp t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : Integrable (fun yq : PhaseSpace => conj (coherent yq t) * d_B (coherent yq) xp) volume := by
    have hcont : Continuous (fun yq : PhaseSpace => conj (coherent yq t) * d_B (coherent yq) xp) := by
      have h1 : Continuous (fun yq : PhaseSpace => conj (coherent yq t)) := by
        unfold coherent; fun_prop
      have h2 : Continuous (fun yq : PhaseSpace => d_B (coherent yq) xp) := by
        simp_rw [d_coherent_inner]; fun_prop
      exact h1.mul h2
    have hdom : Integrable (fun yq : PhaseSpace =>
        Real.rpow Real.pi (-(1 : ℝ) / 4) *
          Real.exp (-(1 / 4 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2))) volume :=
      (d_integrable_exp_2d (1 / 4) xp.1 xp.2 (by norm_num)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun yq => ?_)
    rw [norm_mul, Complex.norm_conj, d_coherent_inner_norm]
    have hle := d_coherent_norm_le yq t
    have heq : -(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4) =
        -(1 / 4 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  change (∫ yq : ℝ × ℝ, conj (coherent yq t) * d_B (coherent yq) xp ∂(volume.prod volume)) = _
  rw [integral_prod _ hint]
  have hinner_q : ∀ y : ℝ,
      (∫ q : ℝ, conj (coherent (y, q) t) * d_B (coherent (y, q)) xp) =
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * conj (coherent xp t) *
        Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) := by
    intro y
    have hpt : ∀ q : ℝ,
        conj (coherent (y, q) t) * d_B (coherent (y, q)) xp =
        (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ)) *
            Complex.exp (-((1 / 4 : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ) ^ 2)) := by
      intro q
      rw [d_coherent_inner]
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hexp :
          Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
            Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
              Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ)) =
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
              Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ)) *
              Complex.exp (-((1 / 4 : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ) ^ 2)) := by
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
            Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
              Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ))
            = ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              (Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
                Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
                  Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun s : ℝ => Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (-((1 / 4 : ℝ) : ℂ) * (s : ℂ) ^ 2)) xp.2,
      fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 / 4 : ℝ) : ℂ).re)]
    have hsqrt : ((Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have h4 : (Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; field_simp
      rw [h4, hcast, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      congr 1
      rw [Real.sqrt_mul (by norm_num)]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
    rw [hsqrt]
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp2 :
        Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ))) =
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
            Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ))))
          = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
              Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hexp2]; ring
  simp_rw [hinner_q]
  rw [integral_const_mul]
  have hy_eq : (∫ y : ℝ, Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    have hre : (fun y : ℝ => Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ)) =
        fun y : ℝ => Complex.ofRealCLM (Real.exp (-((y - t) ^ 2))) := by
      ext y; change Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) = ((Real.exp (-((y - t) ^ 2)) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]; simp
    have hint_g : Integrable (fun y : ℝ => Real.exp (-((y - t) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by
        simpa using integrable_exp_neg_mul_sq zero_lt_one
      simpa [sub_eq_add_neg] using h0.comp_sub_right t
    rw [hre, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_g,
      integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(y ^ 2))) t]
    have hg := integral_gaussian (1 : ℝ)
    simpa using hg
  rw [hy_eq]
  have hsq : ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = (2 * Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hreal : 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = 2 * Real.pi := by
      rw [mul_assoc, Real.mul_self_sqrt hpi.le]
    rw [hreal]
    push_cast; ring
  calc
    ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * conj (coherent xp t) * (Real.sqrt Real.pi : ℂ)
        = (((2 * Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) * conj (coherent xp t) := by ring
    _ = (2 * Real.pi : ℂ) * conj (coherent xp t) := by rw [hsq]

private lemma d_B_reproducing {f : Wavefunction} (hf : MemLp f 2 volume) (xp : PhaseSpace) :
    (∫ yq : PhaseSpace, d_B f yq * d_B (coherent yq) xp) = (2 * Real.pi : ℂ) * d_B f xp := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hF_int : Integrable (fun p : PhaseSpace × ℝ =>
      (conj (coherent p.1 p.2) * f p.2) * d_B (coherent p.1) xp) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : PhaseSpace × ℝ =>
        (conj (coherent p.1 p.2) * f p.2) * d_B (coherent p.1) xp) (volume.prod volume) := by
      have hc1 : Continuous (fun p : PhaseSpace × ℝ => conj (coherent p.1 p.2)) := by
        unfold coherent; fun_prop
      have hc2 : Continuous (fun p : PhaseSpace × ℝ => d_B (coherent p.1) xp) := by
        simp_rw [d_coherent_inner]; fun_prop
      have hf_prod : AEStronglyMeasurable (fun p : PhaseSpace × ℝ => f p.2) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_snd
      exact (hc1.aestronglyMeasurable.mul hf_prod).mul hc2.aestronglyMeasurable
    have hdom1 : Integrable (fun yq : PhaseSpace =>
        Real.exp (-(1 / 8 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2))) volume :=
      d_integrable_exp_2d (1 / 8) xp.1 xp.2 (by norm_num)
    have hdom2 : Integrable (fun t : ℝ =>
        Real.rpow Real.pi (-(1 : ℝ) / 4) * (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) * ‖f t‖)) volume := by
      have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * (t - xp.1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right xp.1
      have hmul : Integrable (fun t : ℝ => Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) * ‖f t‖) volume := by
        refine ((hg.add hf2).div_const 2).mono'
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2)).aestronglyMeasurable.mul
            hf.aestronglyMeasurable.norm)
          (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        have hsq : (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2)) ^ 2 =
            Real.exp (-(1 / 8 : ℝ) * (t - xp.1) ^ 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith [sq_nonneg (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) - ‖f t‖)]
      exact hmul.const_mul _
    refine (hdom1.mul_prod hdom2).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, d_coherent_norm, d_coherent_inner_norm]
    have hrp : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
    have hexp :
        Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4)) ≤
        Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
          Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : (p.2 - xp.1) ^ 2 ≤ 2 * (p.2 - p.1.1) ^ 2 + 2 * (p.1.1 - xp.1) ^ 2 := by
        nlinarith [sq_nonneg ((p.2 - p.1.1) - (p.1.1 - xp.1))]
      nlinarith [sq_nonneg (p.2 - p.1.1), sq_nonneg (p.1.1 - xp.1), sq_nonneg (p.1.2 - xp.2)]
    have hmul_le := mul_le_mul_of_nonneg_left hexp (mul_nonneg hrp (norm_nonneg (f p.2)))
    linarith [show Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * ‖f p.2‖ *
        Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4)) =
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖f p.2‖) *
        (Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4))) by ring,
      show Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * (Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2) * ‖f p.2‖)) =
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖f p.2‖) *
        (Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
          Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2)) by ring]
  have h1 : (∫ yq : PhaseSpace, d_B f yq * d_B (coherent yq) xp) =
      ∫ yq : PhaseSpace, ∫ t : ℝ, (conj (coherent yq t) * f t) * d_B (coherent yq) xp := by
    congr 1; ext yq
    unfold d_B
    rw [integral_mul_const]
  rw [h1, integral_integral_swap hF_int]
  have h2 : ∀ t : ℝ,
      (∫ yq : PhaseSpace, (conj (coherent yq t) * f t) * d_B (coherent yq) xp) =
      (2 * Real.pi : ℂ) * (conj (coherent xp t) * f t) := by
    intro t
    have hrearr : (fun yq : PhaseSpace => (conj (coherent yq t) * f t) * d_B (coherent yq) xp) =
        fun yq : PhaseSpace => f t * (conj (coherent yq t) * d_B (coherent yq) xp) := by
      ext yq; ring
    rw [hrearr, integral_const_mul, d_reproducing_kernel_integral]
    ring
  simp_rw [h2]
  rw [integral_const_mul]
  rfl

private lemma d_ae_eq_zero_of_B_eq_zero {h : Wavefunction} (hh : MemLp h 2 volume)
    (hB : ∀ xp : PhaseSpace, d_B h xp = 0) :
    h =ᵐ[volume] 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let k : ℝ → ℂ := fun t => Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) * h t
  have hk_int : Integrable k volume := by
    have hh2 : Integrable (fun t : ℝ => ‖h t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
    have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    refine ((hg.add hh2).div_const 2).mono'
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    dsimp only [k, Pi.add_apply]
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hsq : (Real.exp (-((t ^ 2) / 2))) ^ 2 = Real.exp (-(t ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((t ^ 2) / 2)) - ‖h t‖)]
  -- Step 1: 𝓕 k = 0 everywhere
  have hFk_zero : ∀ u : ℝ, 𝓕 k u = 0 := by
    intro u
    have h0 := hB (0, 2 * Real.pi * u)
    unfold d_B at h0
    have heq : (fun t : ℝ => conj (coherent (0, 2 * Real.pi * u) t) * h t) =
        fun t : ℝ => ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (Real.fourierChar (-⟪t, u⟫) • k t) := by
      ext t
      unfold coherent
      simp only [k, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      have hphase :
          Complex.exp (-Complex.I * (((2 * Real.pi * u) * (t - 0 / 2) : ℝ) : ℂ)) =
          Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) := by
        congr 1; push_cast; ring
      rw [sub_zero, hphase]
      ring
    rw [heq, integral_const_mul] at h0
    have hrp_ne : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpi _).ne'
    have hint0 : (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • k t) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hrp_ne
    exact hint0
  -- Step 2: Gaussian convolution of k is identically 0 for every c > 0 and v : ℝ
  have hconv_zero : ∀ (c : ℝ), 0 < c → ∀ v : ℝ,
      (∫ w : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) = 0 := by
    intro c hc v
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hJ : Integrable (fun u : ℝ =>
        Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc_inv_pos) _ _
    have hflip :
        (∫ w : ℝ,
          𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) • 𝓕 k u := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hJ hk_int)
    have hzero_lhs :
        (∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u) = 0 := by
      simp_rw [hFk_zero, smul_zero, integral_zero]
    have hpt : ∀ w : ℝ,
        𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w =
        (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2) := by
      intro w
      rw [fourier_gaussian_innerProductSpace' (by simpa using hc_inv_pos)]
      congr 1
      · simp
      · congr 1; simp; ring
    have hEq : (∫ w : ℝ,
        ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u := by
      simp_rw [← hpt]
      exact hflip
    rw [hEq, hzero_lhs]
  -- Step 3: For every compact set K, ∫ w in K, k w = 0
  have hK_zero : ∀ K : Set ℝ, IsCompact K → (∫ w in K, k w) = 0 := by
    intro K hK
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      have hR_nn : 0 ≤ max R 0 := le_max_right R 0
      set R0 : ℝ := max R 0
      let η : ℕ → ℝ → ℂ := fun n v => ((max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K) : ℝ) : ℂ)
      have hη_cont : ∀ n : ℕ, Continuous (η n) := fun n => by
        unfold η
        exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K))))
      have hη_norm_le : ∀ n : ℕ, ∀ v : ℝ, ‖η n v‖ ≤ 1 := by
        intro n v
        dsimp only [η]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        apply max_le zero_le_one
        have hd : 0 ≤ Metric.infDist v K := Metric.infDist_nonneg
        have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hη_supp : ∀ n : ℕ, ∀ v : ℝ, R0 + 1 < |v| → η n v = 0 := by
        intro n v hv
        dsimp only [η]
        have hinf : 1 ≤ Metric.infDist v K := by
          rw [Metric.le_infDist hKne]
          intro y hy
          have hyR : |y| ≤ R0 := by
            have h1 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
            rw [Real.dist_eq, sub_zero] at h1
            exact h1.trans (le_max_left R 0)
          rw [Real.dist_eq]
          have htri : |v| - |y| ≤ |v - y| := abs_sub_abs_le_abs_sub v y
          linarith
        have hle0 : 1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K ≤ 0 := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          nlinarith
        rw [max_eq_left hle0, Complex.ofReal_zero]
      have hη_int : ∀ n : ℕ, Integrable (η n) volume := by
        intro n
        have hdom : Integrable ((Icc (-(R0 + 1)) (R0 + 1)).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
          rw [integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp)
        refine hdom.mono' (hη_cont n).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ Icc (-(R0 + 1)) (R0 + 1)
        · rw [Set.indicator_of_mem hv]; exact hη_norm_le n v
        · rw [Set.indicator_of_notMem hv]
          have hgt : R0 + 1 < |v| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
            rcases hv with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hη_supp n v hgt, norm_zero]
      -- Step 3a: For each n, ∫ w, η n w * k w = 0 via Fubini with Gaussian kernel and c → ∞
      have hη_k_zero : ∀ n : ℕ, (∫ w : ℝ, η n w * k w) = 0 := by
        intro n
        -- Helper: for c > 0, Gaussian kernel as a real nonnegative function with integral 1
        have hGc_norm : ∀ (c : ℝ), 0 < c → ∀ v w : ℝ,
            ‖(Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)‖ =
            Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
          intro c hc v w
          have hfr : (Module.finrank ℝ ℝ : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by simp
          rw [hfr, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cpow (by positivity),
            Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
            Complex.norm_exp]
          congr 2
          have hre : (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2).re =
              -(Real.pi ^ 2 * c) * (v - w) ^ 2 := by
            have hcast : -(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2 =
                ((-(Real.pi ^ 2 * c) * (v - w) ^ 2 : ℝ) : ℂ) := by
              rw [Real.norm_eq_abs, ← Complex.ofReal_pow |v - w|, sq_abs]; push_cast; ring
            rw [hcast, Complex.ofReal_re]
          exact hre
        have hGc_int : ∀ (c : ℝ), 0 < c → ∀ w : ℝ,
            (∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) = 1 := by
          intro c hc w
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(Real.pi ^ 2 * c) * s ^ 2)) w,
            integral_gaussian (Real.pi ^ 2 * c)]
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : Real.pi * c * (Real.pi / (Real.pi ^ 2 * c)) = 1 := by field_simp
          rw [h1, Real.sqrt_one]
        have hswap : ∀ c : ℝ, 0 < c →
            (∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v)) = 0 := by
          intro c hc
          have hpair_int : Integrable (fun p : ℝ × ℝ =>
              η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
              (volume.prod volume) := by
            have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
                η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
                (volume.prod volume) := by
              have h1 : Continuous (fun p : ℝ × ℝ => η n p.1) := (hη_cont n).comp continuous_fst
              have h2 : Continuous (fun p : ℝ × ℝ =>
                  (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) := by
                have hnorm_c : Continuous (fun p : ℝ × ℝ => (‖p.1 - p.2‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))
                exact continuous_const.mul (Complex.continuous_exp.comp
                  ((continuous_const.mul (hnorm_c.pow 2))))
              exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.smul hk_int.aestronglyMeasurable.comp_snd)
            refine ⟨hmeas, ?_⟩
            rw [HasFiniteIntegral]
            have hle : ∀ p : ℝ × ℝ,
                ‖η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2)‖ₑ ≤
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖) := by
              intro p
              rw [← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              rw [norm_mul, norm_smul, hGc_norm c hc p.1 p.2]
              have h1 := hη_norm_le n p.1
              have hnn : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2) * ‖k p.2‖ := by
                positivity
              nlinarith
            refine lt_of_le_of_lt (lintegral_mono hle) ?_
            have hm_rhs : AEMeasurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖))
                (volume.prod volume) := by
              have hc' : Continuous (fun p : ℝ × ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) := by fun_prop
              exact (hc'.measurable.aemeasurable.mul hk_int.aestronglyMeasurable.norm.aemeasurable.comp_snd).ennreal_ofReal
            rw [lintegral_prod_symm _ hm_rhs]
            have hinner : ∀ w : ℝ,
                (∫⁻ v : ℝ, ENNReal.ofReal ((Real.sqrt (Real.pi * c) *
                  Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖)) = ENNReal.ofReal ‖k w‖ := by
              intro w
              have hint_v : Integrable (fun v : ℝ =>
                  (Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact (hg0.const_mul _).mul_const _
              rw [← ofReal_integral_eq_lintegral_ofReal hint_v (Eventually.of_forall fun _ => by positivity),
                integral_mul_const, hGc_int c hc w, one_mul]
            simp_rw [hinner]
            rw [← ofReal_integral_eq_lintegral_ofReal hk_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
            exact ENNReal.ofReal_lt_top
          have h0_v : (∫ v : ℝ, ∫ w : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
            have hinner0 : ∀ v : ℝ,
                (∫ w : ℝ, η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
              intro v
              rw [integral_const_mul, hconv_zero c hc v, mul_zero]
            simp_rw [hinner0, integral_zero]
          rw [integral_integral_swap hpair_int] at h0_v
          have hrearr : (fun w : ℝ => ∫ v : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) =
              fun w : ℝ => k w * (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
            ext w
            rw [← integral_const_mul]
            congr 1; ext v
            rw [norm_sub_rev v w, smul_eq_mul, smul_eq_mul]
            ring
          rwa [hrearr] at h0_v
        have htend : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 (∫ w : ℝ, k w * η n w)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖k w‖) ?_ ?_ hk_int.norm ?_
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            have hcont_c : Continuous (fun w : ℝ =>
                ∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
              refine continuous_of_dominated (bound := fun v : ℝ => Real.sqrt (Real.pi * c) * ‖η n v‖) ?_ ?_ ?_ ?_
              · intro w
                have hc1 : Continuous (fun v : ℝ =>
                    ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
                  have hnorm_c : Continuous (fun v : ℝ => (‖w - v‖ : ℂ)) :=
                    Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_const.sub continuous_id))
                  exact (continuous_const.mul (Complex.continuous_exp.comp
                    (continuous_const.mul (hnorm_c.pow 2)))).smul (hη_cont n)
                exact hc1.aestronglyMeasurable
              · intro w
                refine Eventually.of_forall fun v => ?_
                rw [norm_smul, hGc_norm c hc' w v]
                have hpc : 0 ≤ Real.pi ^ 2 * c := by positivity
                have hexp1 : Real.exp (-(Real.pi ^ 2 * c) * (w - v) ^ 2) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (w - v)]
                have hprod_nn : 0 ≤ Real.sqrt (Real.pi * c) * ‖η n v‖ := by positivity
                nlinarith
              · exact (hη_int n).norm.const_mul _
              · refine Eventually.of_forall fun v => ?_
                have hnorm_c : Continuous (fun w : ℝ => (‖w - v‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_id.sub continuous_const))
                exact (continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (hnorm_c.pow 2)))).smul continuous_const
            exact hk_int.aestronglyMeasurable.mul hcont_c.aestronglyMeasurable
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            refine Eventually.of_forall fun w => ?_
            rw [norm_mul]
            have hle1 : ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ ≤ 1 := by
              have hint_b : Integrable (fun v : ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact hg0.const_mul _
              calc
                ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖
                    ≤ ∫ v : ℝ, ‖((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ :=
                      norm_integral_le_integral_norm _
                _ ≤ ∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_b
                        (Eventually.of_forall fun v => ?_)
                      dsimp only
                      rw [norm_smul, hGc_norm c hc' w v]
                      have hsq : (w - v) ^ 2 = (v - w) ^ 2 := by ring
                      rw [hsq]
                      have h1 := hη_norm_le n v
                      have hpos_g : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                        positivity
                      nlinarith
                _ = 1 := hGc_int c hc' w
            nlinarith [norm_nonneg (k w)]
          · refine Eventually.of_forall fun w => ?_
            have ht := Real.tendsto_integral_gaussian_smul' (hη_int n) (hη_cont n).continuousAt (v := w)
            exact tendsto_const_nhds.mul ht
        have htend0 : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
          exact (hswap c hc).symm
        have heq0 : (∫ w : ℝ, k w * η n w) = 0 := tendsto_nhds_unique htend htend0
        have hcomm : (fun w : ℝ => η n w * k w) = fun w : ℝ => k w * η n w := by ext w; ring
        rw [hcomm, heq0]
      -- Step 3b: Let n → ∞ to get ∫ w in K, k w = 0
      have htend_K : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop
          (𝓝 (∫ w : ℝ, K.indicator k w)) := by
        refine tendsto_integral_of_dominated_convergence (fun w => ‖k w‖) ?_ hk_int.norm ?_ ?_
        · intro n
          exact (hη_cont n).aestronglyMeasurable.mul hk_int.aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun w => ?_
          rw [norm_mul]
          nlinarith [hη_norm_le n w, norm_nonneg (k w)]
        · refine Eventually.of_forall fun w => ?_
          by_cases hw : w ∈ K
          · rw [Set.indicator_of_mem hw]
            have hconst : ∀ n : ℕ, η n w * k w = k w := by
              intro n
              dsimp only [η]
              rw [Metric.infDist_zero_of_mem hw, mul_zero, sub_zero, max_eq_right zero_le_one,
                Complex.ofReal_one, one_mul]
            simp_rw [hconst]
            exact tendsto_const_nhds
          · rw [Set.indicator_of_notMem hw]
            have hd_pos : 0 < Metric.infDist w K := (hK.isClosed.notMem_iff_infDist_pos hKne).mp hw
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist w K)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ici_mem_atTop N] with n hn
            dsimp only [η]
            have hn_gt : 1 / Metric.infDist w K < ((n + 1 : ℕ) : ℝ) := by
              have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith
            have hmul_gt : 1 < ((n + 1 : ℕ) : ℝ) * Metric.infDist w K := (div_lt_iff₀ hd_pos).mp hn_gt
            rw [max_eq_left (by linarith), Complex.ofReal_zero, zero_mul]
      have htend_K0 : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop (𝓝 0) := by
        simp_rw [hη_k_zero]; exact tendsto_const_nhds
      have hset : (∫ w : ℝ, K.indicator k w) = 0 := tendsto_nhds_unique htend_K htend_K0
      rwa [integral_indicator hK.measurableSet] at hset
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, setIntegral_empty]
  -- Step 4: Conclude k =ᵐ 0, hence h =ᵐ 0
  have hk_ae : k =ᵐ[volume] 0 := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hk_int hK_zero
  filter_upwards [hk_ae] with t ht
  dsimp only [k, Pi.zero_apply] at ht ⊢
  exact (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)

private lemma d_coherent_synthesis (F : PhaseSpace → ℂ) (hF : Integrable F volume) :
    let g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * coherent yq t
    MemLp g 2 volume ∧
      (∫ t : ℝ, Complex.normSq (g t)) ≤ (∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2 ∧
      ∀ xp : PhaseSpace, d_B g xp = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * d_B (coherent yq) xp := by
  dsimp only
  set g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * coherent yq t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrp_nn : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
  have hg_cont : Continuous g := by
    have hinner : Continuous (fun t : ℝ => ∫ yq : PhaseSpace, F yq * coherent yq t) := by
      refine continuous_of_dominated (bound := fun yq : PhaseSpace => ‖F yq‖ * Real.rpow Real.pi (-(1 : ℝ) / 4))
        ?_ ?_ (hF.norm.mul_const _) ?_
      · intro t
        have hc : Continuous (fun yq : PhaseSpace => coherent yq t) := by unfold coherent; fun_prop
        exact hF.aestronglyMeasurable.mul hc.aestronglyMeasurable
      · intro t
        refine Eventually.of_forall fun yq => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (d_coherent_norm_le yq t) (norm_nonneg _)
      · refine Eventually.of_forall fun yq => continuous_const.mul (d_coherent_continuous yq)
    exact continuous_const.mul hinner
  -- L^2 bound via Tonelli on ‖g t‖^2
  have hl2_lintegral :
      (∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2)) ≤
        ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2) := by
    have hpt_le : ∀ t : ℝ,
        ENNReal.ofReal (‖g t‖ ^ 2) ≤
          ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
      intro t
      have hgt_le : ‖g t‖ ≤ (2 * Real.pi)⁻¹ * ∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖ := by
        dsimp only [g]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        calc
          ‖∫ yq : PhaseSpace, F yq * coherent yq t‖
              ≤ ∫ yq : PhaseSpace, ‖F yq * coherent yq t‖ := norm_integral_le_integral_norm _
          _ = ∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖ := by simp_rw [norm_mul]
      have hsq_le : ‖g t‖ ^ 2 ≤
          ((2 * Real.pi) ^ 2)⁻¹ * (∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg (g t)) hgt_le 2
        rw [mul_pow, inv_pow] at h1
        exact h1
      have hint_Fc : Integrable (fun yq : PhaseSpace => ‖F yq‖ * ‖coherent yq t‖) volume := by
        have hc : Continuous (fun yq : PhaseSpace => ‖coherent yq t‖) := by
          simp_rw [d_coherent_norm]; fun_prop
        refine (hF.norm.mul_const (Real.rpow Real.pi (-(1 : ℝ) / 4))).mono'
          (hF.aestronglyMeasurable.norm.mul hc.aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (d_coherent_norm_le yq t) (norm_nonneg _)
      have hsq_prod : (∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖) ^ 2 =
          ∫ p : PhaseSpace × PhaseSpace, ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖) := by
        rw [sq, ← integral_prod_mul]
        congr 1; ext p; ring
      have hint_prod : Integrable (fun p : PhaseSpace × PhaseSpace =>
          ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) volume := by
        have hmul : Integrable (fun p : PhaseSpace × PhaseSpace =>
            (‖F p.1‖ * ‖coherent p.1 t‖) * (‖F p.2‖ * ‖coherent p.2 t‖)) volume :=
          hint_Fc.mul_prod hint_Fc
        have heq : (fun p : PhaseSpace × PhaseSpace =>
            (‖F p.1‖ * ‖coherent p.1 t‖) * (‖F p.2‖ * ‖coherent p.2 t‖)) =
            fun p : PhaseSpace × PhaseSpace =>
              ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖) := by ext p; ring
        rwa [heq] at hmul
      calc
        ENNReal.ofReal (‖g t‖ ^ 2)
            ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ *
                ∫ p : PhaseSpace × PhaseSpace, ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
              apply ENNReal.ofReal_le_ofReal
              rwa [← hsq_prod]
        _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ENNReal.ofReal (∫ p : PhaseSpace × PhaseSpace,
                ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
              ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ∫⁻ p : PhaseSpace × PhaseSpace,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun _ => by positivity)]
    have hm_3 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) =>
        ENNReal.ofReal (‖F q.2.1‖ * ‖F q.2.2‖ * (‖coherent q.2.1 q.1‖ * ‖coherent q.2.2 q.1‖)))
        (volume.prod (volume.prod volume)) := by
      have hf1 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) => ‖F q.2.1‖)
          (volume.prod (volume.prod volume)) :=
        hF.aestronglyMeasurable.norm.aemeasurable.comp_fst.comp_snd
      have hf2 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) => ‖F q.2.2‖)
          (volume.prod (volume.prod volume)) :=
        hF.aestronglyMeasurable.norm.aemeasurable.comp_snd.comp_snd
      have hc : Continuous (fun q : ℝ × (PhaseSpace × PhaseSpace) =>
          ‖coherent q.2.1 q.1‖ * ‖coherent q.2.2 q.1‖) := by
        simp_rw [d_coherent_norm]; fun_prop
      exact ((hf1.mul hf2).mul hc.measurable.aemeasurable).ennreal_ofReal
    have hcoh_int_le : ∀ p : PhaseSpace × PhaseSpace,
        (∫⁻ t : ℝ, ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) ≤ 1 := by
      intro p
      have hpt : (fun t : ℝ => ‖coherent p.1 t‖ * ‖coherent p.2 t‖) =
          fun t : ℝ => ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4))) *
            Real.exp (-((t - (p.1.1 + p.2.1) / 2) ^ 2)) := by
        ext t
        rw [d_coherent_norm, d_coherent_norm]
        have hrp2 : Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi (-(1 : ℝ) / 4) =
            (Real.sqrt Real.pi)⁻¹ := by
          rw [← sq, d_rpow_neg_quarter_sq]
        calc
          Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - p.1.1) ^ 2) / 2) *
              (Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - p.2.1) ^ 2) / 2))
              = (Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi (-(1 : ℝ) / 4)) *
                (Real.exp (-((t - p.1.1) ^ 2) / 2) * Real.exp (-((t - p.2.1) ^ 2) / 2)) := by ring
          _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4) + -((t - (p.1.1 + p.2.1) / 2) ^ 2)) := by
                rw [hrp2, ← Real.exp_add]; congr 2; ring
          _ = _ := by rw [Real.exp_add]; ring
      have hint_t : Integrable (fun t : ℝ => ‖coherent p.1 t‖ * ‖coherent p.2 t‖) volume := by
        rw [hpt]
        have hg0 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
          simpa using integrable_exp_neg_mul_sq zero_lt_one
        have hg1 : Integrable (fun t : ℝ => Real.exp (-((t - (p.1.1 + p.2.1) / 2) ^ 2))) volume := by
          simpa [sub_eq_add_neg] using hg0.comp_sub_right ((p.1.1 + p.2.1) / 2)
        exact hg1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => by positivity),
        hpt, integral_const_mul,
        integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(s ^ 2))) ((p.1.1 + p.2.1) / 2)]
      have hg1 : (∫ s : ℝ, Real.exp (-(s ^ 2))) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hg1]
      have hval : (Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4)) * Real.sqrt Real.pi =
          Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4)) := by
        have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
        field_simp [hne]
      rw [hval, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (p.1.1 - p.2.1)]
    calc
      (∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2))
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ∫⁻ p : PhaseSpace × PhaseSpace,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
            lintegral_mono hpt_le
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ t : ℝ, ∫⁻ p : PhaseSpace × PhaseSpace,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
            lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace, ∫⁻ t : ℝ,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
            rw [lintegral_lintegral_swap hm_3]
      _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace, ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono fun p => ?_) zero_le
            have hsplit : ∀ t : ℝ,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) =
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) * ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖) :=
              fun t => ENNReal.ofReal_mul (by positivity)
            simp_rw [hsplit]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            calc
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) *
                  ∫⁻ t : ℝ, ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖)
                  ≤ ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) * 1 := mul_le_mul_of_nonneg_left (hcoh_int_le p) zero_le
              _ = ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) := mul_one _
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2) := by
            have hFprod : Integrable (fun p : PhaseSpace × PhaseSpace => ‖F p.1‖ * ‖F p.2‖)
                volume := hF.norm.mul_prod hF.norm
            rw [← ofReal_integral_eq_lintegral_ofReal hFprod (Eventually.of_forall fun _ => by positivity),
              Measure.volume_eq_prod,
              integral_prod_mul (f := fun yq : PhaseSpace => ‖F yq‖) (g := fun yq : PhaseSpace => ‖F yq‖), ← sq]
      _ = ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hg_sq_int : Integrable (fun t : ℝ => ‖g t‖ ^ 2) volume := by
    refine ⟨(hg_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ t : ℝ, ‖‖g t‖ ^ 2‖ₑ) = ∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2) :=
      lintegral_congr fun t => Real.enorm_eq_ofReal (sq_nonneg _)
    rw [heq]
    exact lt_of_le_of_lt hl2_lintegral ENNReal.ofReal_lt_top
  have hg_memLp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2 hg_sq_int
  have hg_l2_le : (∫ t : ℝ, Complex.normSq (g t)) ≤ (∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2 := by
    simp_rw [Complex.normSq_eq_norm_sq]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hg_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hl2_lintegral
  refine ⟨hg_memLp, hg_l2_le, fun xp => ?_⟩
  -- Compute d_B g xp by Fubini
  have hpair : Integrable (fun p : ℝ × PhaseSpace =>
      conj (coherent xp p.1) * (F p.2 * coherent p.2 p.1)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × PhaseSpace =>
        conj (coherent xp p.1) * (F p.2 * coherent p.2 p.1)) (volume.prod volume) := by
      have hc1 : Continuous (fun p : ℝ × PhaseSpace => conj (coherent xp p.1)) :=
        (Complex.continuous_conj.comp (d_coherent_continuous xp)).comp continuous_fst
      have hc2 : Continuous (fun p : ℝ × PhaseSpace => coherent p.2 p.1) := by unfold coherent; fun_prop
      exact hc1.aestronglyMeasurable.mul (hF.aestronglyMeasurable.comp_snd.mul hc2.aestronglyMeasurable)
    have hdom1 : Integrable (fun t : ℝ => ‖coherent xp t‖) volume := by
      simp_rw [d_coherent_norm]
      have hg0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp.1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right xp.1
      have heq : (fun t : ℝ => Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - xp.1) ^ 2) / 2)) =
          fun t : ℝ => Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * (t - xp.1) ^ 2) := by
        ext t; congr 2; ring
      rw [heq]; exact hg0.const_mul _
    have hdom2 : Integrable (fun yq : PhaseSpace => ‖F yq‖ * Real.rpow Real.pi (-(1 : ℝ) / 4)) volume :=
      hF.norm.mul_const _
    refine (hdom1.mul_prod hdom2).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d_coherent_norm_le p.2 p.1) (norm_nonneg _)) (norm_nonneg _)
  unfold d_B
  have h1 : (fun t : ℝ => conj (coherent xp t) * g t) =
      fun t : ℝ => ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ yq : PhaseSpace, conj (coherent xp t) * (F yq * coherent yq t) := by
    ext t
    dsimp only [g]
    rw [← mul_assoc, mul_comm (conj (coherent xp t)), mul_assoc, ← integral_const_mul]
  rw [h1, integral_const_mul, integral_integral_swap hpair]
  congr 1
  congr 1; ext yq
  have hrearr : (fun t : ℝ => conj (coherent xp t) * (F yq * coherent yq t)) =
      fun t : ℝ => F yq * (conj (coherent xp t) * coherent yq t) := by ext t; ring
  rw [hrearr, integral_const_mul]

private lemma d_l2_norm_le_of_B_integrable {f : Wavefunction} (hf : MemLp f 2 volume)
    (hBf : Integrable (d_B f) volume) :
    (∫ t : ℝ, Complex.normSq (f t)) ≤ (∫ yq : PhaseSpace, ‖d_B f yq‖) ^ 2 / (2 * Real.pi) ^ 2 := by
  set g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, d_B f yq * coherent yq t
  rcases d_coherent_synthesis (d_B f) hBf with ⟨hg_mem, hg_l2, hg_B⟩
  have hB_diff : ∀ xp : PhaseSpace, d_B (fun t => f t - g t) xp = 0 := by
    intro xp
    rw [d_B_sub hf hg_mem xp, hg_B xp, d_B_reproducing hf xp]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hinv : (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((2 * Real.pi : ℂ) * d_B f xp)) = d_B f xp := by
      push_cast; field_simp [h2pi_ne]
    rw [hinv, sub_self]
  have hae : (fun t => f t - g t) =ᵐ[volume] 0 := d_ae_eq_zero_of_B_eq_zero (hf.sub hg_mem) hB_diff
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht
  have hns : (fun t : ℝ => Complex.normSq (f t)) =ᵐ[volume] (fun t : ℝ => Complex.normSq (g t)) :=
    hfg.mono fun t ht => by dsimp only; rw [ht]
  rw [integral_congr_ae hns]
  exact hg_l2

/-! ### Section 3: Box truncation and grid discretization to finite coherent superpositions -/

private lemma d_norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hftc : (∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w)) = Complex.exp w - 1 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * w)) (w * Complex.exp ((s : ℂ) * w)) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * w) (1 * w) s :=
        Complex.ofRealCLM.hasDerivAt.mul_const w
      have h2 := h1.cexp
      simpa [mul_comm] using h2
    have hint : IntervalIntegrable (fun s : ℝ => w * Complex.exp ((s : ℂ) * w)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc]
  calc
    ‖∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖w * Complex.exp ((s : ℂ) * w)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ‖w‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
          · exact (continuous_const.mul (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const))).norm.intervalIntegrable 0 1
          · rw [norm_mul, Complex.norm_exp]
            have hre : ((s : ℂ) * w).re = s * w.re := by simp
            rw [hre]
            have hexp1 : Real.exp (s * w.re) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [hs.1, hw]
            nlinarith [norm_nonneg w]
    _ = ‖w‖ := by simp

private lemma d_norm_exp_sub_exp_le (u v : ℂ) (M : ℝ) (hu : u.re ≤ M) (hv : v.re ≤ M) :
    ‖Complex.exp u - Complex.exp v‖ ≤ Real.exp M * ‖u - v‖ := by
  by_cases huv : u.re ≤ v.re
  · have hfac : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u - v) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hfac, norm_mul, Complex.norm_exp]
    have h1 : ‖Complex.exp (u - v) - 1‖ ≤ ‖u - v‖ :=
      d_norm_exp_sub_one_le_of_re_nonpos (by simp [huv])
    have h2 : Real.exp v.re ≤ Real.exp M := Real.exp_le_exp.mpr hv
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
  · push Not at huv
    rw [norm_sub_rev]
    have hfac : Complex.exp v - Complex.exp u = Complex.exp u * (Complex.exp (v - u) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hfac, norm_mul, Complex.norm_exp]
    have h1 : ‖Complex.exp (v - u) - 1‖ ≤ ‖v - u‖ :=
      d_norm_exp_sub_one_le_of_re_nonpos (by simp [huv.le])
    have h2 : Real.exp u.re ≤ Real.exp M := Real.exp_le_exp.mpr hu
    rw [norm_sub_rev v u] at h1
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le

private lemma d_coherent_inner_sub_bound (R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (xp yq yq0 : PhaseSpace)
    (hy : |yq.1| ≤ R) (hq : |yq.2| ≤ R) (hy0 : |yq0.1| ≤ R) (hq0 : |yq0.2| ≤ R)
    (hdy : |yq.1 - yq0.1| ≤ h) (hdq : |yq.2 - yq0.2| ≤ h) :
    ‖d_B (coherent yq) xp - d_B (coherent yq0) xp‖ ≤
      h * (2 * Real.exp (R ^ 2 / 2) * (|xp.1| + |xp.2| + R) *
        Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) := by
  rw [d_coherent_inner, d_coherent_inner]
  set u : ℂ := ((-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4 : ℝ) : ℂ) +
      Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ))
  set v : ℂ := ((-(((xp.1 - yq0.1) ^ 2 + (xp.2 - yq0.2) ^ 2) / 4 : ℝ) : ℂ) +
      Complex.I * (((yq0.2 * xp.1 - xp.2 * yq0.1) / 2 : ℝ) : ℂ))
  have hu_re : u.re ≤ R ^ 2 / 2 - (xp.1 ^ 2 + xp.2 ^ 2) / 8 := by
    have hre : u.re = -(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4) := by
      dsimp only [u]; rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]; simp
    rw [hre]
    have hy2 : yq.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg yq.1]
    have hq2 : yq.2 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg yq.2]
    nlinarith [sq_nonneg (xp.1 - 2 * yq.1), sq_nonneg (xp.2 - 2 * yq.2)]
  have hv_re : v.re ≤ R ^ 2 / 2 - (xp.1 ^ 2 + xp.2 ^ 2) / 8 := by
    have hre : v.re = -(((xp.1 - yq0.1) ^ 2 + (xp.2 - yq0.2) ^ 2) / 4) := by
      dsimp only [v]; rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]; simp
    rw [hre]
    have hy2 : yq0.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg yq0.1]
    have hq2 : yq0.2 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg yq0.2]
    nlinarith [sq_nonneg (xp.1 - 2 * yq0.1), sq_nonneg (xp.2 - 2 * yq0.2)]
  have hdiff_le : ‖u - v‖ ≤ 2 * h * (|xp.1| + |xp.2| + R) := by
    have hre_d : |(u - v).re| ≤ h * (|xp.1| + |xp.2| + 2 * R) / 2 := by
      have hre : (u - v).re =
          ((yq.1 - yq0.1) * (2 * xp.1 - yq.1 - yq0.1) +
            (yq.2 - yq0.2) * (2 * xp.2 - yq.2 - yq0.2)) / 4 := by
        dsimp only [u, v]
        rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.neg_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_re]
        simp; ring
      rw [hre, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : |(yq.1 - yq0.1) * (2 * xp.1 - yq.1 - yq0.1)| ≤ h * (2 * |xp.1| + 2 * R) := by
        rw [abs_mul]
        have ha1 : |2 * xp.1 - yq.1 - yq0.1| ≤ 2 * |xp.1| + 2 * R := by
          calc
            |2 * xp.1 - yq.1 - yq0.1| ≤ |2 * xp.1 - yq.1| + |yq0.1| := abs_sub _ _
            _ ≤ |2 * xp.1| + |yq.1| + |yq0.1| := by linarith [abs_sub (2 * xp.1) yq.1]
            _ = 2 * |xp.1| + |yq.1| + |yq0.1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |xp.1| + 2 * R := by linarith
        exact mul_le_mul hdy ha1 (abs_nonneg _) hh
      have h2 : |(yq.2 - yq0.2) * (2 * xp.2 - yq.2 - yq0.2)| ≤ h * (2 * |xp.2| + 2 * R) := by
        rw [abs_mul]
        have ha2 : |2 * xp.2 - yq.2 - yq0.2| ≤ 2 * |xp.2| + 2 * R := by
          calc
            |2 * xp.2 - yq.2 - yq0.2| ≤ |2 * xp.2 - yq.2| + |yq0.2| := abs_sub _ _
            _ ≤ |2 * xp.2| + |yq.2| + |yq0.2| := by linarith [abs_sub (2 * xp.2) yq.2]
            _ = 2 * |xp.2| + |yq.2| + |yq0.2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |xp.2| + 2 * R := by linarith
        exact mul_le_mul hdq ha2 (abs_nonneg _) hh
      have h3 := abs_add_le ((yq.1 - yq0.1) * (2 * xp.1 - yq.1 - yq0.1))
        ((yq.2 - yq0.2) * (2 * xp.2 - yq.2 - yq0.2))
      linarith
    have him_d : |(u - v).im| ≤ h * (|xp.1| + |xp.2|) / 2 := by
      have him : (u - v).im = ((yq.2 - yq0.2) * xp.1 - (yq.1 - yq0.1) * xp.2) / 2 := by
        dsimp only [u, v]
        rw [Complex.sub_im, Complex.add_im, Complex.add_im, Complex.neg_im, Complex.neg_im,
          Complex.ofReal_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
        simp; ring
      rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |(yq.2 - yq0.2) * xp.1| ≤ h * |xp.1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdq (abs_nonneg _)
      have h2 : |(yq.1 - yq0.1) * xp.2| ≤ h * |xp.2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdy (abs_nonneg _)
      have h3 := abs_sub ((yq.2 - yq0.2) * xp.1) ((yq.1 - yq0.1) * xp.2)
      linarith
    have hnorm_sum : ‖u - v‖ ≤ |(u - v).re| + |(u - v).im| := Complex.norm_le_abs_re_add_abs_im (u - v)
    nlinarith [abs_nonneg xp.1, abs_nonneg xp.2]
  have hexp_le := d_norm_exp_sub_exp_le u v (R ^ 2 / 2 - (xp.1 ^ 2 + xp.2 ^ 2) / 8) hu_re hv_re
  have hsplit : Real.exp (R ^ 2 / 2 - (xp.1 ^ 2 + xp.2 ^ 2) / 8) =
      Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit] at hexp_le
  have hfinal := mul_le_mul_of_nonneg_left hdiff_le
    (mul_nonneg (Real.exp_pos (R ^ 2 / 2)).le (Real.exp_pos (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))).le)
  linarith

private lemma d_integrable_abs_mul_exp (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) volume := by
  have hg : Integrable (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hcont : Continuous (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) := by fun_prop
  have hC : Integrable (fun x : ℝ => (1 / Real.sqrt a) * Real.exp (-(a / 2) * x ^ 2)) volume :=
    hg.const_mul _
  refine hC.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  -- Use |x| * √a ≤ exp(a * x^2 / 2): since t ≤ exp(t^2/2) for t ≥ 0 (t ≤ 1 + t^2/2 ≤ exp(t^2/2))!
  have ht : |x| * Real.sqrt a ≤ Real.exp ((a / 2) * x ^ 2) := by
    have h1 : |x| * Real.sqrt a ≤ 1 + (a / 2) * x ^ 2 := by
      have hsq : (|x| * Real.sqrt a - 1) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : (|x| * Real.sqrt a) ^ 2 = a * x ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt ha.le]; ring
      nlinarith
    have h2 : 1 + (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    exact h1.trans h2
  have hmul : |x| * Real.exp (-a * x ^ 2) ≤ (1 / Real.sqrt a) * Real.exp (-(a / 2) * x ^ 2) := by
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    rw [← mul_le_mul_iff_left₀ hsqa]
    have hlhs : |x| * Real.exp (-a * x ^ 2) * Real.sqrt a = (|x| * Real.sqrt a) * Real.exp (-a * x ^ 2) := by ring
    have hrhs : 1 / Real.sqrt a * Real.exp (-(a / 2) * x ^ 2) * Real.sqrt a =
        Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) := by
      rw [← Real.exp_add]
      have hne : Real.sqrt a ≠ 0 := hsqa.ne'
      field_simp [hne]
      congr 1; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
  exact hmul

private lemma d_integrable_K_R (R : ℝ) :
    Integrable (fun xp : PhaseSpace =>
      2 * Real.exp (R ^ 2 / 2) * (|xp.1| + |xp.2| + R) *
        Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
  have hx0 : Integrable (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hx1 : Integrable (fun x : ℝ => |x| * Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
    d_integrable_abs_mul_exp (1 / 8) (by norm_num)
  have h1 : Integrable (fun xp : PhaseSpace =>
      |xp.1| * Real.exp (-(1 / 8 : ℝ) * xp.1 ^ 2) * Real.exp (-(1 / 8 : ℝ) * xp.2 ^ 2)) volume :=
    hx1.mul_prod hx0
  have h2 : Integrable (fun xp : PhaseSpace =>
      Real.exp (-(1 / 8 : ℝ) * xp.1 ^ 2) * (|xp.2| * Real.exp (-(1 / 8 : ℝ) * xp.2 ^ 2))) volume :=
    hx0.mul_prod hx1
  have h3 : Integrable (fun xp : PhaseSpace =>
      R * (Real.exp (-(1 / 8 : ℝ) * xp.1 ^ 2) * Real.exp (-(1 / 8 : ℝ) * xp.2 ^ 2))) volume :=
    (hx0.mul_prod hx0).const_mul R
  have hsum := ((h1.add h2).add h3).const_mul (2 * Real.exp (R ^ 2 / 2))
  refine hsum.congr (Eventually.of_forall fun xp => ?_)
  dsimp only [Pi.add_apply]
  have hexp : Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) =
      Real.exp (-(1 / 8 : ℝ) * xp.1 ^ 2) * Real.exp (-(1 / 8 : ℝ) * xp.2 ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma d_biUnion_Ico_partition (R : ℝ) (hR : 0 < R) (m : ℕ) (hm : 0 < m) :
    let h : ℝ := 2 * R / (m : ℝ)
    (⋃ j ∈ Finset.range m, Ico (-R + (j : ℝ) * h) (-R + ((j + 1 : ℕ) : ℝ) * h)) = Ico (-R) R := by
  dsimp only
  set h : ℝ := 2 * R / (m : ℝ)
  have hh : 0 < h := by positivity
  ext x
  simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_Ico]
  constructor
  · rintro ⟨j, hj, hlo, hhi⟩
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    have hmh : (m : ℝ) * h = 2 * R := by
      dsimp only [h]; field_simp
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hlo, hhi⟩
    set j : ℕ := Nat.floor ((x + R) / h)
    have hnn : 0 ≤ (x + R) / h := div_nonneg (by linarith) hh.le
    have hlt_m : (x + R) / h < (m : ℝ) := by
      rw [div_lt_iff₀ hh]
      have hmh : (m : ℝ) * h = 2 * R := by dsimp only [h]; field_simp
      linarith
    refine ⟨j, ?_, ?_, ?_⟩
    · exact_mod_cast (Nat.floor_le hnn).trans_lt hlt_m
    · have hfl := (Nat.floor_le hnn)
      have h1 := (le_div_iff₀ hh).mp hfl
      linarith
    · have hfl := Nat.lt_floor_add_one ((x + R) / h)
      have h1 := (div_lt_iff₀ hh).mp hfl
      push_cast; linarith

private lemma d_approx_by_finite_coherent {ψ : Wavefunction} (hψ : MemLp ψ 2 volume)
    (hBψ : Integrable (d_B ψ) volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ) (z : ι → PhaseSpace),
      (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - ∑ i : ι, w i * coherent (z i) t) xp‖) < δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Step A: Choose R : ℕ (R ≥ 1) such that 2 * ∫_{(S R)ᶜ} ‖d_B ψ‖ < δ / 2
  let S : ℕ → Set PhaseSpace := fun R => Ico (-(R : ℝ)) (R : ℝ) ×ˢ Ico (-(R : ℝ)) (R : ℝ)
  have hS_meas : ∀ R : ℕ, MeasurableSet (S R) := fun R => measurableSet_Ico.prod measurableSet_Ico
  have htend_tail : Tendsto (fun R : ℕ => ∫ yq : PhaseSpace, (S R)ᶜ.indicator (fun p => ‖d_B ψ p‖) yq)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : PhaseSpace, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun yq => ‖d_B ψ yq‖) ?_ hBψ.norm ?_ ?_
    · intro R
      exact hBψ.aestronglyMeasurable.norm.indicator (hS_meas R).compl
    · intro R
      refine Eventually.of_forall fun yq => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)]
      by_cases hyq : yq ∈ (S R)ᶜ <;> simp [hyq]
    · refine Eventually.of_forall fun yq => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max |yq.1| |yq.2|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop N] with R hR
      have h1 : max |yq.1| |yq.2| < (R : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hR)
      have hmem : yq ∈ S R := by
        have hx : |yq.1| < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1
        have hp : |yq.2| < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
        exact ⟨⟨by linarith [neg_abs_le yq.1], lt_of_le_of_lt (le_abs_self _) hx⟩,
          ⟨by linarith [neg_abs_le yq.2], lt_of_le_of_lt (le_abs_self _) hp⟩⟩
      rw [Set.indicator_of_notMem (not_not.mpr hmem)]
  have hev := (Metric.tendsto_atTop.mp htend_tail) (δ / 4) (by positivity)
  rcases hev with ⟨R0, hR0⟩
  set R : ℕ := max R0 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := le_max_right R0 1
    exact_mod_cast lt_of_lt_of_le zero_lt_one this
  have htail_lt : (∫ yq : PhaseSpace, (S R)ᶜ.indicator (fun p => ‖d_B ψ p‖) yq) < δ / 4 := by
    have hdist := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)] at hdist
    exact hdist
  -- Define truncated synthesis ψ_R
  set F_R : PhaseSpace → ℂ := (S R).indicator (d_B ψ)
  have hFR_int : Integrable F_R volume := hBψ.indicator (hS_meas R)
  set ψ_R : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F_R yq * coherent yq t
  rcases d_coherent_synthesis F_R hFR_int with ⟨hψR_mem, _, hψR_B⟩
  -- Bound ∫ ‖d_B (ψ - ψ_R)‖ < δ / 2
  have hdiff_R_lt : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - ψ_R t) xp‖) < δ / 2 := by
    have hB_diff : ∀ xp : PhaseSpace,
        d_B (fun t => ψ t - ψ_R t) xp =
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, (S R)ᶜ.indicator (d_B ψ) yq * d_B (coherent yq) xp := by
      intro xp
      rw [d_B_sub hψ hψR_mem xp, hψR_B xp]
      have hrep := d_B_reproducing hψ xp
      have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      have hψ_rep : d_B ψ xp = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, d_B ψ yq * d_B (coherent yq) xp := by
        rw [hrep]; push_cast; field_simp [h2pi_ne]
      rw [hψ_rep, ← mul_sub]
      congr 1
      have hint1 : Integrable (fun yq : PhaseSpace => d_B ψ yq * d_B (coherent yq) xp) volume := by
        refine hBψ.norm.mono' (hBψ.aestronglyMeasurable.mul
          (by simp_rw [d_coherent_inner]; fun_prop : Continuous fun yq : PhaseSpace => d_B (coherent yq) xp).aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)
        rw [norm_mul, d_coherent_inner_norm]
        have hexp1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)]
        nlinarith [norm_nonneg (d_B ψ yq)]
      have hint2 : Integrable (fun yq : PhaseSpace => F_R yq * d_B (coherent yq) xp) volume := by
        refine hFR_int.norm.mono' (hFR_int.aestronglyMeasurable.mul
          (by simp_rw [d_coherent_inner]; fun_prop : Continuous fun yq : PhaseSpace => d_B (coherent yq) xp).aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)
        rw [norm_mul, d_coherent_inner_norm]
        have hexp1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)]
        nlinarith [norm_nonneg (F_R yq)]
      rw [← integral_sub hint1 hint2]
      congr 1; ext yq
      by_cases hyq : yq ∈ S R
      · simp [F_R, hyq]
      · simp [F_R, hyq]
    -- Bound integral via Tonelli
    have hFcomp_int : Integrable ((S R)ᶜ.indicator (d_B ψ)) volume := hBψ.indicator (hS_meas R).compl
    have hpair_tail : Integrable (fun p : PhaseSpace × PhaseSpace =>
        ‖(S R)ᶜ.indicator (d_B ψ) p.2‖ * ‖d_B (coherent p.2) p.1‖) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : PhaseSpace × PhaseSpace =>
          ‖(S R)ᶜ.indicator (d_B ψ) p.2‖ * ‖d_B (coherent p.2) p.1‖) (volume.prod volume) := by
        have hc : Continuous (fun p : PhaseSpace × PhaseSpace => ‖d_B (coherent p.2) p.1‖) := by
          simp_rw [d_coherent_inner_norm]; fun_prop
        exact hFcomp_int.aestronglyMeasurable.norm.comp_snd.mul hc.aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral]
      have hm : AEMeasurable (fun p : PhaseSpace × PhaseSpace =>
          ENNReal.ofReal (‖(S R)ᶜ.indicator (d_B ψ) p.2‖ * ‖d_B (coherent p.2) p.1‖)) (volume.prod volume) :=
        hmeas.aemeasurable.ennreal_ofReal
      have heq : (∫⁻ p : PhaseSpace × PhaseSpace,
          ‖‖(S R)ᶜ.indicator (d_B ψ) p.2‖ * ‖d_B (coherent p.2) p.1‖‖ₑ ∂(volume.prod volume)) =
          ∫⁻ p : PhaseSpace × PhaseSpace,
            ENNReal.ofReal (‖(S R)ᶜ.indicator (d_B ψ) p.2‖ * ‖d_B (coherent p.2) p.1‖) ∂(volume.prod volume) :=
        lintegral_congr fun p => Real.enorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [heq, lintegral_prod_symm _ hm]
      have hinner : ∀ yq : PhaseSpace,
          (∫⁻ xp : PhaseSpace, ENNReal.ofReal (‖(S R)ᶜ.indicator (d_B ψ) yq‖ * ‖d_B (coherent yq) xp‖)) =
          ENNReal.ofReal (‖(S R)ᶜ.indicator (d_B ψ) yq‖ * (4 * Real.pi)) := by
        intro yq
        have hi := (d_coherent_inner_integrable yq).norm.const_mul ‖(S R)ᶜ.indicator (d_B ψ) yq‖
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity),
          integral_const_mul, d_coherent_inner_integral_norm yq]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (hFcomp_int.norm.mul_const _)
        (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    have hle_2tail : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - ψ_R t) xp‖) ≤
        2 * ∫ yq : PhaseSpace, (S R)ᶜ.indicator (fun p => ‖d_B ψ p‖) yq := by
      have hrhs_eq : (2 * ∫ yq : PhaseSpace, (S R)ᶜ.indicator (fun p => ‖d_B ψ p‖) yq) =
          (2 * Real.pi)⁻¹ * ∫ xp : PhaseSpace, ∫ yq : PhaseSpace,
            ‖(S R)ᶜ.indicator (d_B ψ) yq‖ * ‖d_B (coherent yq) xp‖ := by
        rw [integral_integral_swap hpair_tail]
        have hinner : ∀ yq : PhaseSpace,
            (∫ xp : PhaseSpace, ‖(S R)ᶜ.indicator (d_B ψ) yq‖ * ‖d_B (coherent yq) xp‖) =
            ‖(S R)ᶜ.indicator (d_B ψ) yq‖ * (4 * Real.pi) := by
          intro yq; rw [integral_const_mul, d_coherent_inner_integral_norm yq]
        simp_rw [hinner]
        rw [integral_mul_const]
        have hnorm_ind : (fun yq : PhaseSpace => ‖(S R)ᶜ.indicator (d_B ψ) yq‖) =
            (S R)ᶜ.indicator (fun p => ‖d_B ψ p‖) := by
          ext yq; by_cases h : yq ∈ (S R)ᶜ <;> simp [h]
        rw [hnorm_ind]
        field_simp; ring
      rw [hrhs_eq, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hpair_tail.integral_prod_left.const_mul _) (Eventually.of_forall fun xp => ?_)
      dsimp only
      rw [hB_diff xp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      calc
        ‖∫ yq : PhaseSpace, (S R)ᶜ.indicator (d_B ψ) yq * d_B (coherent yq) xp‖
            ≤ ∫ yq : PhaseSpace, ‖(S R)ᶜ.indicator (d_B ψ) yq * d_B (coherent yq) xp‖ :=
              norm_integral_le_integral_norm _
        _ = ∫ yq : PhaseSpace, ‖(S R)ᶜ.indicator (d_B ψ) yq‖ * ‖d_B (coherent yq) xp‖ := by
              simp_rw [norm_mul]
    linarith
  -- Step B: Grid discretization of ψ_R into m × m sub-squares
  set K_R : PhaseSpace → ℝ := fun xp =>
    2 * Real.exp ((R : ℝ) ^ 2 / 2) * (|xp.1| + |xp.2| + (R : ℝ)) *
      Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))
  have hKR_int : Integrable K_R volume := d_integrable_K_R (R : ℝ)
  set C_tot : ℝ := ((R : ℝ) / Real.pi) * (∫ yq : PhaseSpace, ‖d_B ψ yq‖) * (∫ xp : PhaseSpace, K_R xp)
  have hC_nn : 0 ≤ C_tot := by
    have h1 : 0 ≤ ∫ yq : PhaseSpace, ‖d_B ψ yq‖ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ xp : PhaseSpace, K_R xp := integral_nonneg fun xp => by dsimp only [K_R]; positivity
    positivity
  obtain ⟨m0, hm0⟩ := exists_nat_gt (C_tot / (δ / 2))
  set m : ℕ := max m0 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m0 1)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hC_div_lt : C_tot / (m : ℝ) < δ / 2 := by
    have hlt : C_tot / (δ / 2) < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    rw [div_lt_iff₀ hm_real_pos]
    have hmul := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hlt
    linarith
  set h : ℝ := 2 * (R : ℝ) / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  let cellI : ℕ → Set ℝ := fun j => Ico (-(R : ℝ) + (j : ℝ) * h) (-(R : ℝ) + ((j + 1 : ℕ) : ℝ) * h)
  let Q : Fin m × Fin m → Set PhaseSpace := fun p => cellI p.1.1 ×ˢ cellI p.2.1
  let z : Fin m × Fin m → PhaseSpace := fun p => (-(R : ℝ) + (p.1.1 : ℝ) * h, -(R : ℝ) + (p.2.1 : ℝ) * h)
  let w : Fin m × Fin m → ℂ := fun p => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq in Q p, d_B ψ yq
  refine ⟨Fin m × Fin m, inferInstance, w, z, ?_⟩
  set φ_c : Wavefunction := fun t => ∑ p : Fin m × Fin m, w p * coherent (z p) t
  have hφc_mem : MemLp φ_c 2 volume :=
    memLp_finsetSum Finset.univ fun p _ => (d_coherent_memLp (z p)).const_mul (w p)
  have hQ_meas : ∀ p : Fin m × Fin m, MeasurableSet (Q p) :=
    fun p => measurableSet_Ico.prod measurableSet_Ico
  have hQ_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin m × Fin m))) (Function.onFun Disjoint Q) := by
    intro p1 _ p2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro yq hy1 hy2
    apply hne
    have hI_eq : ∀ {j1 j2 : ℕ} {x : ℝ}, x ∈ cellI j1 → x ∈ cellI j2 → j1 = j2 := by
      intro j1 j2 x hx1 hx2
      dsimp only [cellI] at hx1 hx2
      rw [mem_Ico] at hx1 hx2
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hle : ((j1 + 1 : ℕ) : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : ((j2 + 1 : ℕ) : ℝ) ≤ (j1 : ℝ) := by exact_mod_cast hgt
        nlinarith
    exact Prod.ext (Fin.ext (hI_eq hy1.1 hy2.1)) (Fin.ext (hI_eq hy1.2 hy2.2))
  have hQ_union : (⋃ p ∈ (Finset.univ : Finset (Fin m × Fin m)), Q p) = S R := by
    have hpart := d_biUnion_Ico_partition (R : ℝ) hR_pos m hm_pos
    ext yq
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, Q, S, mem_prod]
    constructor
    · rintro ⟨⟨j, k⟩, hj, hk⟩
      have hj' : yq.1 ∈ ⋃ i ∈ Finset.range m, cellI i :=
        mem_iUnion₂.mpr ⟨j.1, Finset.mem_range.mpr j.2, hj⟩
      have hk' : yq.2 ∈ ⋃ i ∈ Finset.range m, cellI i :=
        mem_iUnion₂.mpr ⟨k.1, Finset.mem_range.mpr k.2, hk⟩
      exact ⟨hpart ▸ hj', hpart ▸ hk'⟩
    · rintro ⟨hx, hp⟩
      have hx' : yq.1 ∈ ⋃ i ∈ Finset.range m, cellI i := hpart.symm ▸ hx
      have hp' : yq.2 ∈ ⋃ i ∈ Finset.range m, cellI i := hpart.symm ▸ hp
      rcases mem_iUnion₂.mp hx' with ⟨j, hj, hyj⟩
      rcases mem_iUnion₂.mp hp' with ⟨k, hk, hyk⟩
      exact ⟨(⟨j, Finset.mem_range.mp hj⟩, ⟨k, Finset.mem_range.mp hk⟩), hyj, hyk⟩
  -- Pointwise bound on ‖d_B (ψ_R - φ_c) xp‖ ≤ ((2π)⁻¹ * h * ∫ ‖d_B ψ‖) * K_R xp
  have hB_disc_le : ∀ xp : PhaseSpace,
      ‖d_B (fun t => ψ_R t - φ_c t) xp‖ ≤
        ((2 * Real.pi)⁻¹ * h * (∫ yq : PhaseSpace, ‖d_B ψ yq‖)) * K_R xp := by
    intro xp
    have hB_eq : d_B (fun t => ψ_R t - φ_c t) xp =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∑ p : Fin m × Fin m, ∫ yq in Q p,
            d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp) := by
      rw [d_B_sub hψR_mem hφc_mem xp, hψR_B xp]
      have hBφ : d_B φ_c xp =
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            ∑ p : Fin m × Fin m, ∫ yq in Q p, d_B ψ yq * d_B (coherent (z p)) xp := by
        dsimp only [φ_c]
        rw [d_B_sum Finset.univ _ (fun p _ => (d_coherent_memLp (z p)).const_mul (w p)) xp]
        simp_rw [d_B_const_mul]
        dsimp only [w]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc, integral_mul_const]
      have hBψR : (∫ yq : PhaseSpace, F_R yq * d_B (coherent yq) xp) =
          ∑ p : Fin m × Fin m, ∫ yq in Q p, d_B ψ yq * d_B (coherent yq) xp := by
        have hind : (fun yq : PhaseSpace => F_R yq * d_B (coherent yq) xp) =
            (S R).indicator (fun yq => d_B ψ yq * d_B (coherent yq) xp) := by
          ext yq; by_cases hy : yq ∈ S R <;> simp [F_R, hy]
        have hint_all : Integrable (fun yq : PhaseSpace => d_B ψ yq * d_B (coherent yq) xp) volume := by
          refine hBψ.norm.mono' (hBψ.aestronglyMeasurable.mul
            (by simp_rw [d_coherent_inner]; fun_prop : Continuous fun yq : PhaseSpace => d_B (coherent yq) xp).aestronglyMeasurable)
            (Eventually.of_forall fun yq => ?_)
          rw [norm_mul, d_coherent_inner_norm]
          have hexp1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)]
          nlinarith [norm_nonneg (d_B ψ yq)]
        rw [hind, integral_indicator (hS_meas R), ← hQ_union,
          integral_biUnion_finset Finset.univ (fun p _ => hQ_meas p) hQ_disj
            (fun p _ => hint_all.integrableOn)]
      rw [hBψR, hBφ, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have hi1 : IntegrableOn (fun yq : PhaseSpace => d_B ψ yq * d_B (coherent yq) xp) (Q p) volume := by
        refine (hBψ.norm.mono' (hBψ.aestronglyMeasurable.mul
          (by simp_rw [d_coherent_inner]; fun_prop : Continuous fun yq : PhaseSpace => d_B (coherent yq) xp).aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)).integrableOn
        dsimp only [Pi.mul_apply]
        rw [norm_mul, d_coherent_inner_norm]
        have hexp1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)]
        nlinarith [norm_nonneg (d_B ψ yq)]
      have hi2 : IntegrableOn (fun yq : PhaseSpace => d_B ψ yq * d_B (coherent (z p)) xp) (Q p) volume :=
        (hBψ.mul_const _).integrableOn
      rw [← integral_sub hi1 hi2]
      congr 1; ext yq; ring
    rw [hB_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsum_le :
        ‖∑ p : Fin m × Fin m, ∫ yq in Q p, d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖ ≤
          (h * K_R xp) * ∫ yq : PhaseSpace, ‖d_B ψ yq‖ := by
      have hterm : ∀ p : Fin m × Fin m,
          ‖∫ yq in Q p, d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖ ≤
            (h * K_R xp) * ∫ yq in Q p, ‖d_B ψ yq‖ := by
        intro p
        rw [← integral_const_mul]
        calc
          ‖∫ yq in Q p, d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖
              ≤ ∫ yq in Q p, ‖d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ yq in Q p, (h * K_R xp) * ‖d_B ψ yq‖ := by
                refine setIntegral_mono_on ?_ ((hBψ.norm.const_mul _).integrableOn) (hQ_meas p) fun yq hyq => ?_
                · have hc_diff : Continuous (fun yq : PhaseSpace => d_B (coherent yq) xp - d_B (coherent (z p)) xp) := by
                    simp_rw [d_coherent_inner]; fun_prop
                  refine ((hBψ.norm.mul_const 2).mono'
                    (hBψ.aestronglyMeasurable.mul hc_diff.aestronglyMeasurable)
                    (Eventually.of_forall fun yq => ?_)).norm.integrableOn
                  dsimp only [Pi.mul_apply]
                  rw [norm_mul]
                  have hle2 : ‖d_B (coherent yq) xp - d_B (coherent (z p)) xp‖ ≤ 2 := by
                    calc
                      ‖d_B (coherent yq) xp - d_B (coherent (z p)) xp‖
                          ≤ ‖d_B (coherent yq) xp‖ + ‖d_B (coherent (z p)) xp‖ := norm_sub_le _ _
                      _ ≤ 1 + 1 := by
                            rw [d_coherent_inner_norm, d_coherent_inner_norm]
                            have h1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 := by
                              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)]
                            have h2 : Real.exp (-(((xp.1 - (z p).1) ^ 2 + (xp.2 - (z p).2) ^ 2) / 4)) ≤ 1 := by
                              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (xp.1 - (z p).1), sq_nonneg (xp.2 - (z p).2)]
                            linarith
                      _ = 2 := by norm_num
                  exact mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
                · rw [norm_mul]
                  have hyqS : yq ∈ S R := hQ_union ▸ mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, hyq⟩
                  have hzpS : z p ∈ S R := by
                    have hmem : z p ∈ Q p := by
                      refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩ <;> (push_cast; linarith)
                    exact hQ_union ▸ mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, hmem⟩
                  have habs : ∀ q : PhaseSpace, q ∈ S R → |q.1| ≤ (R : ℝ) ∧ |q.2| ≤ (R : ℝ) := by
                    intro q hqS
                    exact ⟨abs_le.mpr ⟨hqS.1.1, hqS.1.2.le⟩, abs_le.mpr ⟨hqS.2.1, hqS.2.2.le⟩⟩
                  have hdy : |yq.1 - (z p).1| ≤ h := by
                    rw [abs_le]
                    dsimp only [Q, cellI, z] at hyq ⊢
                    constructor
                    · linarith [hyq.1.1]
                    · have h1 := hyq.1.2
                      push_cast at h1; linarith
                  have hdq : |yq.2 - (z p).2| ≤ h := by
                    rw [abs_le]
                    dsimp only [Q, cellI, z] at hyq ⊢
                    constructor
                    · linarith [hyq.2.1]
                    · have h1 := hyq.2.2
                      push_cast at h1; linarith
                  have hbnd := d_coherent_inner_sub_bound (R : ℝ) h hR_pos.le hh_pos.le xp yq (z p)
                    (habs yq hyqS).1 (habs yq hyqS).2 (habs (z p) hzpS).1 (habs (z p) hzpS).2 hdy hdq
                  have hmul := mul_le_mul_of_nonneg_left hbnd (norm_nonneg (d_B ψ yq))
                  linarith
      calc
        ‖∑ p : Fin m × Fin m, ∫ yq in Q p, d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖
            ≤ ∑ p : Fin m × Fin m, ‖∫ yq in Q p, d_B ψ yq * (d_B (coherent yq) xp - d_B (coherent (z p)) xp)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ p : Fin m × Fin m, (h * K_R xp) * ∫ yq in Q p, ‖d_B ψ yq‖ :=
              Finset.sum_le_sum fun p _ => hterm p
        _ = (h * K_R xp) * ∑ p : Fin m × Fin m, ∫ yq in Q p, ‖d_B ψ yq‖ := by rw [Finset.mul_sum]
        _ = (h * K_R xp) * ∫ yq in S R, ‖d_B ψ yq‖ := by
              rw [← hQ_union, integral_biUnion_finset Finset.univ (fun p _ => hQ_meas p) hQ_disj
                (fun p _ => hBψ.norm.integrableOn)]
        _ ≤ (h * K_R xp) * ∫ yq : PhaseSpace, ‖d_B ψ yq‖ :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hBψ.norm (Eventually.of_forall fun _ => norm_nonneg _))
                (by dsimp only [K_R]; positivity)
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    linarith
  have hdisc_int_lt : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ_R t - φ_c t) xp‖) < δ / 2 := by
    calc
      (∫ xp : PhaseSpace, ‖d_B (fun t => ψ_R t - φ_c t) xp‖)
          ≤ ∫ xp : PhaseSpace, ((2 * Real.pi)⁻¹ * h * (∫ yq : PhaseSpace, ‖d_B ψ yq‖)) * K_R xp :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hKR_int.const_mul _) (Eventually.of_forall hB_disc_le)
      _ = ((2 * Real.pi)⁻¹ * h * (∫ yq : PhaseSpace, ‖d_B ψ yq‖)) * ∫ xp : PhaseSpace, K_R xp :=
            integral_const_mul _ _
      _ = C_tot / (m : ℝ) := by
            dsimp only [C_tot, h]
            field_simp [hpi.ne', hm_real_pos.ne']
      _ < δ / 2 := hC_div_lt
  -- Combine ψ - ψ_R and ψ_R - φ_c by triangle inequality
  have hBψR_int : Integrable (d_B ψ_R) volume := by
    have htri : Integrable (fun xp : PhaseSpace => ‖d_B ψ xp‖ + ‖d_B (fun t => ψ t - ψ_R t) xp‖) volume := by
      -- Even simpler: d_B ψ_R xp = d_B ψ xp - d_B (ψ - ψ_R) xp, and both are integrable!
      -- Wait: prove Integrable (d_B (ψ - ψ_R)) directly from hdiff_R_lt? No, hB_diff + hpair_tail already gave it!
      -- Wait: even simpler! d_B φ_c is integrable (finite sum of coherent states), and ψ_R - φ_c is bounded by K_R!
      have hBφc_int : Integrable (d_B φ_c) volume := by
        have heq : d_B φ_c = fun xp => ∑ p : Fin m × Fin m, w p * d_B (coherent (z p)) xp := by
          ext xp
          dsimp only [φ_c]
          rw [d_B_sum Finset.univ _ (fun p _ => (d_coherent_memLp (z p)).const_mul (w p)) xp]
          simp_rw [d_B_const_mul]
        rw [heq]
        exact integrable_finsetSum Finset.univ fun p _ => (d_coherent_inner_integrable (z p)).const_mul (w p)
      have hBdisc_int : Integrable (d_B (fun t => ψ_R t - φ_c t)) volume :=
        (hKR_int.const_mul _).mono' (d_B_continuous (hψR_mem.sub hφc_mem)).aestronglyMeasurable
          (Eventually.of_forall hB_disc_le)
      have hBψR_eq : d_B ψ_R = fun xp => d_B (fun t => ψ_R t - φ_c t) xp + d_B φ_c xp := by
        ext xp; rw [d_B_sub hψR_mem hφc_mem xp]; ring
      have hψR_i : Integrable (d_B ψ_R) volume := by rw [hBψR_eq]; exact hBdisc_int.add hBφc_int
      have hsub_i : Integrable (d_B (fun t => ψ t - ψ_R t)) volume := by
        have heq : d_B (fun t => ψ t - ψ_R t) = fun xp => d_B ψ xp - d_B ψ_R xp := by
          ext xp; exact d_B_sub hψ hψR_mem xp
        rw [heq]; exact hBψ.sub hψR_i
      exact hBψ.norm.add hsub_i.norm
    -- Actually we just need Integrable (fun xp => ‖d_B (ψ - ψ_R) xp‖) and Integrable (fun xp => ‖d_B (ψ_R - φ_c) xp‖) below!
    have hBφc_int : Integrable (d_B φ_c) volume := by
      have heq : d_B φ_c = fun xp => ∑ p : Fin m × Fin m, w p * d_B (coherent (z p)) xp := by
        ext xp
        dsimp only [φ_c]
        rw [d_B_sum Finset.univ _ (fun p _ => (d_coherent_memLp (z p)).const_mul (w p)) xp]
        simp_rw [d_B_const_mul]
      rw [heq]
      exact integrable_finsetSum Finset.univ fun p _ => (d_coherent_inner_integrable (z p)).const_mul (w p)
    have hBdisc_int : Integrable (d_B (fun t => ψ_R t - φ_c t)) volume :=
      (hKR_int.const_mul _).mono' (d_B_continuous (hψR_mem.sub hφc_mem)).aestronglyMeasurable
        (Eventually.of_forall hB_disc_le)
    have hBψR_eq : d_B ψ_R = fun xp => d_B (fun t => ψ_R t - φ_c t) xp + d_B φ_c xp := by
      ext xp; rw [d_B_sub hψR_mem hφc_mem xp]; ring
    rw [hBψR_eq]; exact hBdisc_int.add hBφc_int
  have h1_int : Integrable (fun xp : PhaseSpace => ‖d_B (fun t => ψ t - ψ_R t) xp‖) volume := by
    have heq : d_B (fun t => ψ t - ψ_R t) = fun xp => d_B ψ xp - d_B ψ_R xp := by
      ext xp; exact d_B_sub hψ hψR_mem xp
    have hsub : Integrable (d_B (fun t => ψ t - ψ_R t)) volume := by
      rw [heq]; exact hBψ.sub hBψR_int
    exact hsub.norm
  have h2_int : Integrable (fun xp : PhaseSpace => ‖d_B (fun t => ψ_R t - φ_c t) xp‖) volume :=
    ((hKR_int.const_mul _).mono' (d_B_continuous (hψR_mem.sub hφc_mem)).aestronglyMeasurable
      (Eventually.of_forall hB_disc_le)).norm
  calc
    (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ_c t) xp‖)
        ≤ ∫ xp : PhaseSpace, (‖d_B (fun t => ψ t - ψ_R t) xp‖ + ‖d_B (fun t => ψ_R t - φ_c t) xp‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h1_int.add h2_int)
            (Eventually.of_forall fun xp => ?_)
          dsimp only
          rw [d_B_sub hψ hφc_mem xp, d_B_sub hψ hψR_mem xp, d_B_sub hψR_mem hφc_mem xp]
          exact norm_sub_le_norm_sub_add_norm_sub (d_B ψ xp) (d_B ψ_R xp) (d_B φ_c xp)
    _ = (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - ψ_R t) xp‖) +
          (∫ xp : PhaseSpace, ‖d_B (fun t => ψ_R t - φ_c t) xp‖) := integral_add h1_int h2_int
    _ < δ / 2 + δ / 2 := add_lt_add hdiff_R_lt hdisc_int_lt
    _ = δ := by ring

/-! ### Section 4: Hermite polynomials and single coherent-state approximation by polynomial-Gaussians -/

private def d_IsPolyGauss (φ : Wavefunction) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℂ), ∀ t : ℝ,
    φ t = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)

private lemma d_IsPolyGauss_zero : d_IsPolyGauss (fun _ : ℝ => (0 : ℂ)) :=
  ⟨0, fun _ => 0, fun _ => by simp⟩

private lemma d_IsPolyGauss_const_mul (a : ℂ) {φ : Wavefunction} (hφ : d_IsPolyGauss φ) :
    d_IsPolyGauss (fun t => a * φ t) := by
  rcases hφ with ⟨N, c, hc⟩
  refine ⟨N, fun k => a * c k, fun t => ?_⟩
  dsimp only
  rw [hc t, ← mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => by ring

private lemma d_IsPolyGauss_add {φ1 φ2 : Wavefunction}
    (h1 : d_IsPolyGauss φ1) (h2 : d_IsPolyGauss φ2) :
    d_IsPolyGauss (fun t => φ1 t + φ2 t) := by
  rcases h1 with ⟨N1, c1, hc1⟩
  rcases h2 with ⟨N2, c2, hc2⟩
  refine ⟨max N1 N2, fun k => (if k < N1 then c1 k else 0) + (if k < N2 then c2 k else 0), fun t => ?_⟩
  dsimp only
  rw [hc1 t, hc2 t, ← add_mul]
  congr 1
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hs1 : (∑ k ∈ Finset.range (max N1 N2), (if k < N1 then c1 k else 0) * (t : ℂ) ^ k) =
      ∑ k ∈ Finset.range N1, c1 k * (t : ℂ) ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left N1 N2))]
    · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
    · intro k _ hk; simp [Finset.mem_range.not.mp hk]
  have hs2 : (∑ k ∈ Finset.range (max N1 N2), (if k < N2 then c2 k else 0) * (t : ℂ) ^ k) =
      ∑ k ∈ Finset.range N2, c2 k * (t : ℂ) ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right N1 N2))]
    · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
    · intro k _ hk; simp [Finset.mem_range.not.mp hk]
  rw [hs1, hs2]

private lemma d_IsPolyGauss_sum {ι : Type*} (s : Finset ι) (g : ι → Wavefunction)
    (hg : ∀ i ∈ s, d_IsPolyGauss (g i)) :
    d_IsPolyGauss (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d_IsPolyGauss_zero
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact d_IsPolyGauss_add h1 h2

private lemma d_pow_mul_exp_le (k : ℕ) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    |t| ^ k * Real.exp (-a * t ^ 2) ≤ (k.factorial : ℝ) * Real.exp (1 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
  have h1 : |t| ^ k / (k.factorial : ℝ) ≤ Real.exp |t| := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := by
    rw [mul_comm]; exact (div_le_iff₀ hfac).mp h1
  have h3 : |t| - a * t ^ 2 ≤ 1 / (2 * a) - (a / 2) * t ^ 2 := by
    have hsq : (Real.sqrt (a / 2) * |t| - 1 / (2 * Real.sqrt (a / 2))) ^ 2 ≥ 0 := sq_nonneg _
    have hsq2 : (Real.sqrt (a / 2) * |t|) ^ 2 = (a / 2) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hsq3 : (1 / (2 * Real.sqrt (a / 2))) ^ 2 = 1 / (2 * a) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hcross : 2 * (Real.sqrt (a / 2) * |t|) * (1 / (2 * Real.sqrt (a / 2))) = |t| := by
      have hne : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    nlinarith
  calc
    |t| ^ k * Real.exp (-a * t ^ 2)
        ≤ ((k.factorial : ℝ) * Real.exp |t|) * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (|t| - a * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (k.factorial : ℝ) * Real.exp (1 / (2 * a) - (a / 2) * t ^ 2) := by
          gcongr
    _ = (k.factorial : ℝ) * Real.exp (1 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma d_integrable_pow_mul_exp (k : ℕ) (a x0 : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) volume := by
  have hg : Integrable (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hcont : Continuous (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) := by fun_prop
  have hdom : Integrable (fun t : ℝ =>
      (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))) *
        Real.exp (-(a / 4) * t ^ 2)) volume := hg.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  have hexp_sh : Real.exp (-a * (t - x0) ^ 2) ≤ Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (t - 2 * x0)]
  have hb := d_pow_mul_exp_le k (a / 2) (by positivity) t
  have hhalf : 1 / (2 * (a / 2)) = 1 / a := by field_simp
  have hq : -(a / 2 / 2) = -(a / 4) := by ring
  rw [hhalf, hq] at hb
  calc
    |t| ^ k * Real.exp (-a * (t - x0) ^ 2)
        ≤ |t| ^ k * (Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_sh (pow_nonneg (abs_nonneg _) _)
    _ = Real.exp (a * x0 ^ 2) * (|t| ^ k * Real.exp (-(a / 2) * t ^ 2)) := by ring
    _ ≤ Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a) * Real.exp (-(a / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by ring

private lemma d_tendsto_pow_mul_exp_zero (k : ℕ) (a x0 : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) atBot (𝓝 0) := by
  have hbound : ∀ t : ℝ,
      |t| ^ k * Real.exp (-a * (t - x0) ^ 2) ≤
        (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))) *
          Real.exp (-(a / 4) * t ^ 2) := by
    intro t
    have hexp_sh : Real.exp (-a * (t - x0) ^ 2) ≤ Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (t - 2 * x0)]
    have hb := d_pow_mul_exp_le k (a / 2) (by positivity) t
    have hhalf : 1 / (2 * (a / 2)) = 1 / a := by field_simp
    have hq : -(a / 2 / 2) = -(a / 4) := by ring
    rw [hhalf, hq] at hb
    calc
      |t| ^ k * Real.exp (-a * (t - x0) ^ 2)
          ≤ Real.exp (a * x0 ^ 2) * (|t| ^ k * Real.exp (-(a / 2) * t ^ 2)) := by
            nlinarith [pow_nonneg (abs_nonneg t) k, hexp_sh]
      _ ≤ Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a) * Real.exp (-(a / 4) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by ring
  have htop_exp : Tendsto (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have hmul : Tendsto (fun t : ℝ => (a / 4) * t ^ 2) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by positivity)).mpr hsq
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
  have hbot_exp : Tendsto (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) atBot (𝓝 0) := by
    have heven : (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) =
        (fun t : ℝ => Real.exp (-(a / 4) * (-t) ^ 2)) := by ext t; simp
    rw [heven]
    exact htop_exp.comp tendsto_neg_atBot_atTop
  constructor
  · exact squeeze_zero (fun t => mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le) hbound
      (by simpa using htop_exp.const_mul (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))))
  · exact squeeze_zero (fun t => mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le) hbound
      (by simpa using hbot_exp.const_mul (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))))

private noncomputable def d_hermite : ℕ → ℝ → ℂ
  | 0, _ => 1
  | 1, t => (t : ℂ)
  | n + 2, t => (t : ℂ) * d_hermite (n + 1) t - (((n + 1 : ℕ) : ℂ) / 2) * d_hermite n t

private lemma d_hermite_isPolyGauss (n : ℕ) :
    d_IsPolyGauss (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine ⟨1, fun _ => 1, fun t => ?_⟩
      simp [d_hermite]
    | 1 =>
      refine ⟨2, fun k => if k = 1 then 1 else 0, fun t => ?_⟩
      simp [d_hermite]
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨N1, c1, hc1⟩
      rcases ih m (by omega) with ⟨N2, c2, hc2⟩
      have hmul_t : d_IsPolyGauss (fun t : ℝ => ((t : ℂ) * d_hermite (m + 1) t) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
        refine ⟨N1 + 1, fun k => if k = 0 then 0 else c1 (k - 1), fun t => ?_⟩
        have h1 := hc1 t
        have hsum : (∑ k ∈ Finset.range (N1 + 1), (if k = 0 then 0 else c1 (k - 1)) * (t : ℂ) ^ k) =
            (t : ℂ) * ∑ k ∈ Finset.range N1, c1 k * (t : ℂ) ^ k := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        rw [hsum, mul_assoc, ← h1]
        ring
      have hsub : d_IsPolyGauss (fun t : ℝ =>
          (-(((m + 1 : ℕ) : ℂ) / 2)) * (d_hermite m t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) :=
        d_IsPolyGauss_const_mul _ ⟨N2, c2, hc2⟩
      have heq : (fun t : ℝ => d_hermite (m + 2) t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) =
          fun t : ℝ => ((t : ℂ) * d_hermite (m + 1) t) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) +
            (-(((m + 1 : ℕ) : ℂ) / 2)) * (d_hermite m t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
        ext t; simp [d_hermite]; ring
      rw [heq]
      exact d_IsPolyGauss_add hmul_t hsub

private lemma d_polyGauss_memLp {φ : Wavefunction} (hφ : d_IsPolyGauss φ) :
    MemLp φ 2 volume := by
  rcases hφ with ⟨N, c, hc⟩
  have hcont : Continuous φ := by
    have heq : φ = fun t : ℝ => (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) :=
      funext hc
    rw [heq]
    refine (continuous_finsetSum _ fun k _ => ?_).mul ?_
    · exact continuous_const.mul (Complex.continuous_ofReal.pow k)
    · fun_prop
  have hsq : Integrable (fun t : ℝ => ‖φ t‖ ^ 2) volume := by
    have hsum_int : Integrable (fun t : ℝ =>
        (N : ℝ) * ∑ k ∈ Finset.range N, (‖c k‖ ^ 2) * (|t| ^ (2 * k) * Real.exp (-(t ^ 2)))) volume := by
      refine (integrable_finsetSum (Finset.range N) fun k _ => ?_).const_mul (N : ℝ)
      have hi : Integrable (fun t : ℝ => |t| ^ (2 * k) * Real.exp (-(t ^ 2))) volume := by
        simpa using d_integrable_pow_mul_exp (2 * k) 1 0 zero_lt_one
      exact hi.const_mul (‖c k‖ ^ 2)
    refine hsum_int.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hc t, norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow]
    have hexp2 : (Real.exp (-((t ^ 2) / 2))) ^ 2 = Real.exp (-(t ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]
    have hcs : ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ^ 2 ≤
        (N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * |t| ^ (2 * k) := by
      have h1 : ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ≤
          ∑ k ∈ Finset.range N, ‖c k * (t : ℂ) ^ k‖ := norm_sum_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) (fun k => ‖c k * (t : ℂ) ^ k‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
      refine h2.trans (h3.trans_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm k 2]
    calc
      ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ^ 2 * Real.exp (-(t ^ 2))
          ≤ ((N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * |t| ^ (2 * k)) * Real.exp (-(t ^ 2)) :=
            mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
      _ = (N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * (|t| ^ (2 * k) * Real.exp (-(t ^ 2))) := by
            rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hsq

private lemma d_hermite_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (d_hermite n) (if n = 0 then 0 else (n : ℂ) * d_hermite (n - 1) t) t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa [d_hermite] using hasDerivAt_const t (1 : ℂ)
    | 1 =>
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [d_hermite] using hof
    | m + 2 =>
      have hd1 := ih (m + 1) (by omega)
      have hd0 := ih m (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hd1 ⊢
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hterm1 : HasDerivAt (fun s : ℝ => (s : ℂ) * d_hermite (m + 1) s)
          (1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t)) t :=
        hof.mul hd1
      have hterm2 : HasDerivAt (fun s : ℝ => (((m + 1 : ℕ) : ℂ) / 2) * d_hermite m s)
          ((((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t)) t :=
        hd0.const_mul _
      have hsub : HasDerivAt (fun s : ℝ => (s : ℂ) * d_hermite (m + 1) s - (((m + 1 : ℕ) : ℂ) / 2) * d_hermite m s)
          (1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t) -
            (((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t)) t :=
        hterm1.sub hterm2
      have hderiv_eq :
          1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t) -
            (((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t) =
          ((m + 2 : ℕ) : ℂ) * d_hermite (m + 1) t := by
        cases m with
        | zero => simp [d_hermite]; ring
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrec : d_hermite (k + 2) t = (t : ℂ) * d_hermite (k + 1) t - (((k + 1 : ℕ) : ℂ) / 2) * d_hermite k t := rfl
          rw [hrec]; push_cast; ring
      rw [hderiv_eq] at hsub
      exact hsub

private lemma d_B_hermite_gauss (n : ℕ) (xp : PhaseSpace) :
    d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp =
      ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
        (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let F : ℝ → ℂ := fun t => Complex.exp (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ))
  have hF_norm : ∀ t : ℝ, ‖F t‖ = Real.exp (-((t - xp.1 / 2) ^ 2)) := by
    intro t
    dsimp only [F]
    rw [Complex.norm_exp]
    congr 1
    have hre : (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ)).re =
        -((t - xp.1 / 2) ^ 2) := by
      have hcast : -(((t - xp.1 / 2) : ℂ) ^ 2) = ((-((t - xp.1 / 2) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ) =
          Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, hcast2, Complex.sub_re, Complex.ofReal_re, Complex.mul_re]
      simp
    exact hre
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F ((-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) * F t) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ => -(((s - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((s - xp.1 / 2) : ℂ))
        (-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) - (xp.1 / 2 : ℂ))) 1 t := by
        simpa using Complex.ofRealCLM.hasDerivAt.sub_const ((xp.1 / 2 : ℝ) : ℂ)
      have h2 : HasDerivAt (fun s : ℝ => -(((s : ℂ) - (xp.1 / 2 : ℂ)) ^ 2))
          (-(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1)) t := (h1.pow 2).neg
      have h3 : HasDerivAt (fun s : ℝ => Complex.I * (xp.2 : ℂ) * ((s : ℂ) - (xp.1 / 2 : ℂ)))
          (Complex.I * (xp.2 : ℂ) * 1) t := h1.const_mul _
      have hsub : HasDerivAt (fun s : ℝ => -(((s : ℂ) - (xp.1 / 2 : ℂ)) ^ 2) - Complex.I * (xp.2 : ℂ) * ((s : ℂ) - (xp.1 / 2 : ℂ)))
          (-(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1) - Complex.I * (xp.2 : ℂ) * 1) t := h2.sub h3
      have hval : -(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1) - Complex.I * (xp.2 : ℂ) * 1 =
          -2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) := by ring
      rw [hval] at hsub
      exact hsub
    simpa [F, mul_comm] using harg.cexp
  have hI_eq : ∀ m : ℕ,
      (∫ t : ℝ, F t * d_hermite m t) =
        (Real.sqrt Real.pi : ℂ) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [d_hermite, mul_one, pow_zero]
      have hpt : (fun t : ℝ => F t) =
          fun t : ℝ => Complex.exp (Complex.I * ((-xp.2 : ℝ) : ℂ) * ((t - xp.1 / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - xp.1 / 2 : ℝ) : ℂ) ^ 2) := by
        ext t; dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hpt,
        integral_sub_right_eq_self
          (fun s : ℝ => Complex.exp (Complex.I * ((-xp.2 : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * (s : ℂ) ^ 2)) (xp.1 / 2),
        fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 : ℝ) : ℂ).re)]
      have hsqrt_pi : ((Real.pi : ℂ) / ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [hcast, Complex.ofReal_one, div_one, ← Complex.ofReal_cpow hpi.le, Real.sqrt_eq_rpow]
      rw [hsqrt_pi]
      congr 2; push_cast; ring
    | succ k ih =>
      -- Total derivative of F(t) * d_hermite k t is ((x - i p) * h_k(t) - 2 * h_{k+1}(t)) * F(t)
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => F s * d_hermite k s)
            ((((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (F t * d_hermite k t)) -
              2 * (F t * d_hermite (k + 1) t)) t := by
        intro t
        have hprod := (hF_deriv t).mul (d_hermite_hasDerivAt k t)
        have halg :
            (-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) * F t * d_hermite k t +
              F t * (if k = 0 then 0 else (k : ℂ) * d_hermite (k - 1) t) =
            ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (F t * d_hermite k t) -
              2 * (F t * d_hermite (k + 1) t) := by
          cases k with
          | zero => simp [d_hermite]; ring
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hrec : d_hermite (j + 2) t = (t : ℂ) * d_hermite (j + 1) t - (((j + 1 : ℕ) : ℂ) / 2) * d_hermite j t := rfl
            rw [hrec]; ring
        rwa [halg] at hprod
      -- Integrability and limits at ±∞ of F(t) * d_hermite m t
      have hFh_int : ∀ m : ℕ, Integrable (fun t : ℝ => F t * d_hermite m t) volume := by
        intro m
        rcases d_hermite_isPolyGauss m with ⟨N, c, hc⟩
        have hpoly : ∀ t : ℝ, d_hermite m t = ∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j := by
          intro t
          have h1 := hc t
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
        have hcont : Continuous (fun t : ℝ => F t * d_hermite m t) := by
          simp_rw [hpoly]
          have hFc : Continuous F := by dsimp only [F]; fun_prop
          exact hFc.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.pow j))
        have hdom : Integrable (fun t : ℝ => ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2)))) volume := by
          refine integrable_finsetSum _ fun j _ => ?_
          have hj : Integrable (fun t : ℝ => |t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) volume := by
            simpa using d_integrable_pow_mul_exp j 1 (xp.1 / 2) zero_lt_one
          exact hj.const_mul _
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [norm_mul, hF_norm t, hpoly t]
        calc
          Real.exp (-((t - xp.1 / 2) ^ 2)) * ‖∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j‖
              ≤ Real.exp (-((t - xp.1 / 2) ^ 2)) * ∑ j ∈ Finset.range N, ‖c j * (t : ℂ) ^ j‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
      have hFh_tendsto : Tendsto (fun t : ℝ => F t * d_hermite k t) atBot (𝓝 0) ∧
          Tendsto (fun t : ℝ => F t * d_hermite k t) atTop (𝓝 0) := by
        rcases d_hermite_isPolyGauss k with ⟨N, c, hc⟩
        have hpoly : ∀ t : ℝ, d_hermite k t = ∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j :=
          fun t => mul_right_cancel₀ (Complex.exp_ne_zero _) (hc t)
        have hle : ∀ t : ℝ,
            ‖F t * d_hermite k t‖ ≤ ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
          intro t
          rw [norm_mul, hF_norm t, hpoly t]
          calc
            Real.exp (-((t - xp.1 / 2) ^ 2)) * ‖∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j‖
                ≤ Real.exp (-((t - xp.1 / 2) ^ 2)) * ∑ j ∈ Finset.range N, ‖c j * (t : ℂ) ^ j‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
            _ = ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
        constructor
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
          have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range N, (0 : ℝ) := by simp
          rw [h0]
          exact tendsto_finsetSum _ fun j _ => by
            have ht := (d_tendsto_pow_mul_exp_zero j 1 (xp.1 / 2) zero_lt_one).2
            simpa using ht.const_mul ‖c j‖
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
          have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range N, (0 : ℝ) := by simp
          rw [h0]
          exact tendsto_finsetSum _ fun j _ => by
            have ht := (d_tendsto_pow_mul_exp_zero j 1 (xp.1 / 2) zero_lt_one).1
            simpa using ht.const_mul ‖c j‖
      have hzero := integral_of_hasDerivAt_of_tendsto hderiv
        (((hFh_int k).const_mul _).sub ((hFh_int (k + 1)).const_mul 2)) hFh_tendsto.1 hFh_tendsto.2
      rw [sub_self, integral_sub ((hFh_int k).const_mul _) ((hFh_int (k + 1)).const_mul 2),
        integral_const_mul, integral_const_mul, sub_eq_zero] at hzero
      have hstep : (∫ t : ℝ, F t * d_hermite (k + 1) t) =
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) * (∫ t : ℝ, F t * d_hermite k t) := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        rw [div_mul_eq_mul_div, eq_div_iff h2]
        linear_combination -hzero
      rw [hstep, ih, pow_succ]
      ring
  -- Connect d_B to ∫ F * d_hermite n
  unfold d_B
  have hpt : ∀ t : ℝ,
      conj (coherent xp t) * (d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) =
        (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ))) *
          (F t * d_hermite n t) := by
    intro t
    unfold coherent
    dsimp only [F]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp :
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) =
        Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) *
          Complex.exp (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ)) := by
      simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
          = ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) * d_hermite n t := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul, hI_eq n]
  have hrp_sq :
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) =
        ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, d_rpow_neg_quarter_mul_sqrt]
  have hexp_comb :
      Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n)
        = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          (Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ))) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n := by ring
    _ = _ := by rw [hrp_sq, hexp_comb]

private lemma d_B_hermite_gauss_integrable (n : ℕ) :
    Integrable (d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) volume := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) :=
    d_B_continuous (d_polyGauss_memLp (d_hermite_isPolyGauss n))
  have hdom : Integrable (fun xp : PhaseSpace =>
      (Real.rpow Real.pi ((1 : ℝ) / 4) * (n.factorial : ℝ) * Real.exp 2) *
        Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
    have h0 : Integrable (fun xp : PhaseSpace => Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
      simpa using d_integrable_exp_2d (1 / 8) 0 0 (by norm_num)
    exact h0.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun xp => ?_)
  have hrp_pos : 0 < Real.rpow Real.pi ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi _
  rw [d_B_hermite_gauss n xp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hrp_pos, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_pow]
  set r : ℝ := ‖((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2‖
  have hr2 : r ^ 2 = (xp.1 ^ 2 + xp.2 ^ 2) / 4 := by
    dsimp only [r]
    rw [norm_div, div_pow, Complex.norm_ofNat, ← Complex.normSq_eq_norm_sq]
    have hns : Complex.normSq ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) = xp.1 ^ 2 + xp.2 ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns]; ring
  have h1 : r ^ n / (n.factorial : ℝ) ≤ Real.exp r := Real.pow_div_factorial_le_exp r (norm_nonneg _) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2 : r ^ n ≤ (n.factorial : ℝ) * Real.exp r := by
    rw [mul_comm]; exact (div_le_iff₀ hfac).mp h1
  have h3 : r - r ^ 2 ≤ 2 - (1 / 2) * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hexp_le : r ^ n * Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2) / 4)) ≤
      (n.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
    have hr_neg : -((xp.1 ^ 2 + xp.2 ^ 2) / 4) = -(r ^ 2) := by linarith
    have hr_neg8 : -(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2) = -(1 / 2) * r ^ 2 := by linarith
    rw [hr_neg, hr_neg8]
    calc
      r ^ n * Real.exp (-(r ^ 2))
          ≤ ((n.factorial : ℝ) * Real.exp r) * Real.exp (-(r ^ 2)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * Real.exp (r - r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ (n.factorial : ℝ) * Real.exp (2 - (1 / 2) * r ^ 2) := by gcongr
      _ = (n.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrp_nn : 0 ≤ Real.rpow Real.pi ((1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
  have hmul := mul_le_mul_of_nonneg_left hexp_le hrp_nn
  linarith

private lemma d_approx_coherent_by_polyGauss (yq : PhaseSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Wavefunction, d_IsPolyGauss φ ∧ MemLp φ 2 volume ∧ Integrable (d_B φ) volume ∧
      (∫ xp : PhaseSpace, ‖d_B (fun t => coherent yq t - φ t) xp‖) < δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set u : ℂ := (yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)
  set c0 : ℂ := ((Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) : ℝ) : ℂ)
  let g : ℕ → Wavefunction := fun N t =>
    c0 * ∑ n ∈ Finset.range N, (u ^ n / (n.factorial : ℂ)) *
      (d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
  have hg_poly : ∀ N : ℕ, d_IsPolyGauss (g N) := fun N =>
    d_IsPolyGauss_const_mul c0 (d_IsPolyGauss_sum (Finset.range N) _ fun n _ =>
      d_IsPolyGauss_const_mul _ (d_hermite_isPolyGauss n))
  have hg_mem : ∀ N : ℕ, MemLp (g N) 2 volume := fun N => d_polyGauss_memLp (hg_poly N)
  have hg_B_eq : ∀ (N : ℕ) (xp : PhaseSpace),
      d_B (g N) xp =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
          ∑ n ∈ Finset.range N,
            ((((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * u / 2) ^ n / (n.factorial : ℂ)) := by
    intro N xp
    dsimp only [g]
    rw [d_B_const_mul,
      d_B_sum (Finset.range N) _ (fun n _ => (d_polyGauss_memLp (d_hermite_isPolyGauss n)).const_mul _)]
    simp_rw [d_B_const_mul, d_B_hermite_gauss]
    have hfactor :
        c0 * (((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ))) =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
      dsimp only [c0]
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have hrp1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, d_rpow_neg_quarter_mul_quarter, Complex.ofReal_one]
      have hexp1 :
          Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
            Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) =
          Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
        ring
      have hneg_cast : (Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4) : ℝ) : ℂ)) =
          Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hneg_cast]
      calc
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
            (((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)))
            = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ)) *
              (Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hrp1, one_mul, hexp1]
    rw [← hfactor, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_pow, div_pow, mul_pow]
    ring
  have hg_B_int : ∀ N : ℕ, Integrable (d_B (g N)) volume := by
    intro N
    have heq : d_B (g N) = fun xp => c0 * ∑ n ∈ Finset.range N,
        (u ^ n / (n.factorial : ℂ)) * d_B (fun t => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
      ext xp
      dsimp only [g]
      rw [d_B_const_mul,
        d_B_sum (Finset.range N) _ (fun n _ => (d_polyGauss_memLp (d_hermite_isPolyGauss n)).const_mul _)]
      simp_rw [d_B_const_mul]
    rw [heq]
    exact (integrable_finsetSum (Finset.range N) fun n _ =>
      (d_B_hermite_gauss_integrable n).const_mul _).const_mul c0
  have hcoh_factor : ∀ xp : PhaseSpace,
      d_B (coherent yq) xp =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
          Complex.exp (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * u / 2) := by
    intro xp
    rw [d_coherent_inner, ← Complex.exp_add]
    congr 1
    dsimp only [u]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Dominated convergence as N → ∞
  have hdom : Integrable (fun xp : PhaseSpace =>
      Real.exp ((yq.1 ^ 2 + yq.2 ^ 2) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
    have h0 : Integrable (fun xp : PhaseSpace => Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
      simpa using d_integrable_exp_2d (1 / 8) 0 0 (by norm_num)
    exact h0.const_mul _
  have htend : Tendsto (fun N : ℕ => ∫ xp : PhaseSpace, ‖d_B (fun t => coherent yq t - g N t) xp‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : PhaseSpace, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
    · intro N
      exact (d_B_continuous ((d_coherent_memLp yq).sub (hg_mem N))).norm.aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun xp => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        d_B_sub (d_coherent_memLp yq) (hg_mem N) xp, hcoh_factor xp, hg_B_eq N xp,
        ← mul_sub, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      set z : ℂ := ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * u / 2
      have htail := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z N
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, ‖z‖ ^ n / (n.factorial : ℝ) :=
        Finset.sum_nonneg fun n _ => by positivity
      have hle_exp : ‖Complex.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖ ≤ Real.exp ‖z‖ := by
        linarith
      have hznorm : ‖z‖ ≤ (xp.1 ^ 2 + xp.2 ^ 2) / 8 + (yq.1 ^ 2 + yq.2 ^ 2) / 2 := by
        have hz2 : ‖z‖ ^ 2 = ((xp.1 ^ 2 + xp.2 ^ 2) * (yq.1 ^ 2 + yq.2 ^ 2)) / 4 := by
          dsimp only [z, u]
          rw [norm_div, norm_mul, div_pow, mul_pow, Complex.norm_ofNat,
            ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have h1 : Complex.normSq ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) = xp.1 ^ 2 + xp.2 ^ 2 := by
            simp [Complex.normSq_apply]; ring
          have h2 : Complex.normSq ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) = yq.1 ^ 2 + yq.2 ^ 2 := by
            simp [Complex.normSq_apply]; ring
          rw [h1, h2]; ring
        have hsq : (‖z‖ - ((xp.1 ^ 2 + xp.2 ^ 2) / 8 + (yq.1 ^ 2 + yq.2 ^ 2) / 2)) ≤ 0 := by
          have hnn : 0 ≤ (xp.1 ^ 2 + xp.2 ^ 2) / 8 + (yq.1 ^ 2 + yq.2 ^ 2) / 2 := by positivity
          have hle_sq : ‖z‖ ^ 2 ≤ ((xp.1 ^ 2 + xp.2 ^ 2) / 8 + (yq.1 ^ 2 + yq.2 ^ 2) / 2) ^ 2 := by
            rw [hz2]
            nlinarith [sq_nonneg ((xp.1 ^ 2 + xp.2 ^ 2) / 8 - (yq.1 ^ 2 + yq.2 ^ 2) / 2)]
          nlinarith [norm_nonneg z]
        linarith
      calc
        Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)) *
            ‖Complex.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖
            ≤ Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)) * Real.exp ‖z‖ :=
              mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
        _ = Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4) + ‖z‖) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((yq.1 ^ 2 + yq.2 ^ 2) / 4 + -(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
              apply Real.exp_le_exp.mpr; linarith
        _ = Real.exp ((yq.1 ^ 2 + yq.2 ^ 2) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) :=
              Real.exp_add _ _
    · refine Eventually.of_forall fun xp => ?_
      set z : ℂ := ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * u / 2
      have hsum : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp z
      have hdiff0 : Tendsto (fun N : ℕ => ‖Complex.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ‖Complex.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖)
            atTop (𝓝 ‖Complex.exp z - Complex.exp z‖) :=
          ((tendsto_const_nhds (x := Complex.exp z)).sub hsum.tendsto_sum_nat).norm
        simpa [sub_self] using h1
      have hpt_eq : (fun N : ℕ => ‖d_B (fun t => coherent yq t - g N t) xp‖) =
          fun N : ℕ => Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)) *
            ‖Complex.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖ := by
        ext N
        rw [d_B_sub (d_coherent_memLp yq) (hg_mem N) xp, hcoh_factor xp, hg_B_eq N xp,
          ← mul_sub, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      rw [hpt_eq]
      simpa using hdiff0.const_mul (Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hlt
  exact ⟨g N, hg_poly N, hg_mem N, hg_B_int N, hlt⟩

/-! ### Section 5: Combine approximation and `L^2` normalization to prove `OMA.solution` -/

theorem OMA.solution :
    OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1.H2 := by
  intro ψ hψ hQ ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBψ : Integrable (d_B ψ) volume := d_integrable_B_of_sqrt_pureHusimi hψ.1 hQ
  set M_B : ℝ := ∫ xp : PhaseSpace, ‖d_B ψ xp‖
  have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => norm_nonneg _
  -- Choose δ > 0 small enough so both L^2 normalization error and F^1 error fit inside ε * √(2π)
  let δ : ℝ := min (Real.pi / 2) ((ε * Real.sqrt (2 * Real.pi)) / (2 * (1 + (M_B + Real.pi) / Real.pi)))
  have hδ_pos : 0 < δ := by
    apply lt_min (by positivity)
    positivity
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ (ε * Real.sqrt (2 * Real.pi)) / (2 * (1 + (M_B + Real.pi) / Real.pi)) := min_le_right _ _
  -- Step 1: Approximate ψ by a finite linear combination of coherent states within δ / 2
  rcases d_approx_by_finite_coherent hψ.1 hBψ (by positivity : 0 < δ / 2) with ⟨ι, hfin, w, z, hcoh_lt⟩
  let _ : Fintype ι := hfin
  set φ_c : Wavefunction := fun t => ∑ i : ι, w i * coherent (z i) t
  have hφc_mem : MemLp φ_c 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => (d_coherent_memLp (z i)).const_mul (w i)
  have hBφc_int : Integrable (d_B φ_c) volume := by
    have heq : d_B φ_c = fun xp => ∑ i : ι, w i * d_B (coherent (z i)) xp := by
      ext xp
      dsimp only [φ_c]
      rw [d_B_sum Finset.univ _ (fun i _ => (d_coherent_memLp (z i)).const_mul (w i)) xp]
      simp_rw [d_B_const_mul]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ => (d_coherent_inner_integrable (z i)).const_mul (w i)
  -- Step 2: Approximate each coherent state z i by a polynomial-Gaussian g i
  set W : ℝ := (∑ i : ι, ‖w i‖) + 1
  have hW_pos : 0 < W := by
    have hs : 0 ≤ ∑ i : ι, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hex_g : ∀ i : ι, ∃ g : Wavefunction, d_IsPolyGauss g ∧ MemLp g 2 volume ∧ Integrable (d_B g) volume ∧
      (∫ xp : PhaseSpace, ‖d_B (fun t => coherent (z i) t - g t) xp‖) < (δ / 2) / W :=
    fun i => d_approx_coherent_by_polyGauss (z i) (by positivity)
  choose g hg_poly hg_mem hg_Bint hg_lt using hex_g
  set φ0 : Wavefunction := fun t => ∑ i : ι, w i * g i t
  have hφ0_poly : d_IsPolyGauss φ0 :=
    d_IsPolyGauss_sum Finset.univ _ fun i _ => d_IsPolyGauss_const_mul (w i) (hg_poly i)
  have hφ0_mem : MemLp φ0 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => (hg_mem i).const_mul (w i)
  have hBφ0_int : Integrable (d_B φ0) volume := by
    have heq : d_B φ0 = fun xp => ∑ i : ι, w i * d_B (g i) xp := by
      ext xp
      dsimp only [φ0]
      rw [d_B_sum Finset.univ _ (fun i _ => (hg_mem i).const_mul (w i)) xp]
      simp_rw [d_B_const_mul]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ => (hg_Bint i).const_mul (w i)
  -- Bound ∫ ‖d_B (φ_c - φ0)‖ < δ / 2
  have hdiff_c0_lt : (∫ xp : PhaseSpace, ‖d_B (fun t => φ_c t - φ0 t) xp‖) < δ / 2 := by
    have hpt_le : ∀ xp : PhaseSpace,
        ‖d_B (fun t => φ_c t - φ0 t) xp‖ ≤
          ∑ i : ι, ‖w i‖ * ‖d_B (fun t => coherent (z i) t - g i t) xp‖ := by
      intro xp
      have hsub_eq : d_B (fun t => φ_c t - φ0 t) xp =
          ∑ i : ι, w i * d_B (fun t => coherent (z i) t - g i t) xp := by
        rw [d_B_sub hφc_mem hφ0_mem xp]
        dsimp only [φ_c, φ0]
        rw [d_B_sum Finset.univ _ (fun i _ => (d_coherent_memLp (z i)).const_mul (w i)) xp,
          d_B_sum Finset.univ _ (fun i _ => (hg_mem i).const_mul (w i)) xp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [d_B_const_mul, d_B_const_mul, d_B_sub (d_coherent_memLp (z i)) (hg_mem i) xp, mul_sub]
      rw [hsub_eq]
      calc
        ‖∑ i : ι, w i * d_B (fun t => coherent (z i) t - g i t) xp‖
            ≤ ∑ i : ι, ‖w i * d_B (fun t => coherent (z i) t - g i t) xp‖ := norm_sum_le _ _
        _ = ∑ i : ι, ‖w i‖ * ‖d_B (fun t => coherent (z i) t - g i t) xp‖ := by simp_rw [norm_mul]
    have hterm_int : ∀ i : ι, Integrable (fun xp : PhaseSpace =>
        ‖w i‖ * ‖d_B (fun t => coherent (z i) t - g i t) xp‖) volume := by
      intro i
      have hsub : Integrable (d_B (fun t => coherent (z i) t - g i t)) volume := by
        have heq : d_B (fun t => coherent (z i) t - g i t) =
            fun xp => d_B (coherent (z i)) xp - d_B (g i) xp := by
          ext xp; exact d_B_sub (d_coherent_memLp (z i)) (hg_mem i) xp
        rw [heq]; exact (d_coherent_inner_integrable (z i)).sub (hg_Bint i)
      exact hsub.norm.const_mul _
    calc
      (∫ xp : PhaseSpace, ‖d_B (fun t => φ_c t - φ0 t) xp‖)
          ≤ ∫ xp : PhaseSpace, ∑ i : ι, ‖w i‖ * ‖d_B (fun t => coherent (z i) t - g i t) xp‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_finsetSum Finset.univ fun i _ => hterm_int i) (Eventually.of_forall hpt_le)
      _ = ∑ i : ι, ∫ xp : PhaseSpace, ‖w i‖ * ‖d_B (fun t => coherent (z i) t - g i t) xp‖ :=
            integral_finsetSum Finset.univ fun i _ => hterm_int i
      _ = ∑ i : ι, ‖w i‖ * ∫ xp : PhaseSpace, ‖d_B (fun t => coherent (z i) t - g i t) xp‖ := by
            refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ ≤ ∑ i : ι, ‖w i‖ * ((δ / 2) / W) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_lt i).le (norm_nonneg _)
      _ = (∑ i : ι, ‖w i‖) * ((δ / 2) / W) := by rw [← Finset.sum_mul]
      _ < W * ((δ / 2) / W) := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            dsimp only [W]; linarith
      _ = δ / 2 := mul_div_cancel₀ _ hW_pos.ne'
  -- Combine: ∫ ‖d_B (ψ - φ0)‖ < δ
  have hB_diff0_int : Integrable (d_B (fun t => ψ t - φ0 t)) volume := by
    have heq : d_B (fun t => ψ t - φ0 t) = fun xp => d_B ψ xp - d_B φ0 xp := by
      ext xp; exact d_B_sub hψ.1 hφ0_mem xp
    rw [heq]; exact hBψ.sub hBφ0_int
  have hB_diffc_int : Integrable (d_B (fun t => ψ t - φ_c t)) volume := by
    have heq : d_B (fun t => ψ t - φ_c t) = fun xp => d_B ψ xp - d_B φ_c xp := by
      ext xp; exact d_B_sub hψ.1 hφc_mem xp
    rw [heq]; exact hBψ.sub hBφc_int
  have hB_diffc0_int : Integrable (d_B (fun t => φ_c t - φ0 t)) volume := by
    have heq : d_B (fun t => φ_c t - φ0 t) = fun xp => d_B φ_c xp - d_B φ0 xp := by
      ext xp; exact d_B_sub hφc_mem hφ0_mem xp
    rw [heq]; exact hBφc_int.sub hBφ0_int
  have hdiff0_lt : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ0 t) xp‖) < δ := by
    calc
      (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ0 t) xp‖)
          ≤ ∫ xp : PhaseSpace, (‖d_B (fun t => ψ t - φ_c t) xp‖ + ‖d_B (fun t => φ_c t - φ0 t) xp‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hB_diffc_int.norm.add hB_diffc0_int.norm) (Eventually.of_forall fun xp => ?_)
            dsimp only
            rw [d_B_sub hψ.1 hφ0_mem xp, d_B_sub hψ.1 hφc_mem xp, d_B_sub hφc_mem hφ0_mem xp]
            exact norm_sub_le_norm_sub_add_norm_sub (d_B ψ xp) (d_B φ_c xp) (d_B φ0 xp)
      _ = (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ_c t) xp‖) +
            (∫ xp : PhaseSpace, ‖d_B (fun t => φ_c t - φ0 t) xp‖) :=
            integral_add hB_diffc_int.norm hB_diffc0_int.norm
      _ < δ / 2 + δ / 2 := add_lt_add hcoh_lt hdiff_c0_lt
      _ = δ := by ring
  -- Step 3: Normalize φ0 using L^2 bound from d_l2_norm_le_of_B_integrable
  set N0 : ℝ := Real.sqrt (∫ t : ℝ, Complex.normSq (φ0 t))
  have hl2_diff : Real.sqrt (∫ t : ℝ, Complex.normSq (ψ t - φ0 t)) ≤ δ / (2 * Real.pi) := by
    have hle := d_l2_norm_le_of_B_integrable (hψ.1.sub hφ0_mem) hB_diff0_int
    have hle2 : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ0 t) xp‖) ^ 2 / (2 * Real.pi) ^ 2 ≤
        (δ / (2 * Real.pi)) ^ 2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hdiff0_lt.le 2
    calc
      Real.sqrt (∫ t : ℝ, Complex.normSq (ψ t - φ0 t))
          ≤ Real.sqrt ((δ / (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt (hle.trans hle2)
      _ = δ / (2 * Real.pi) := Real.sqrt_sq (by positivity)
  -- Triangle inequality in L^2: |N0 - 1| ≤ √(∫ ‖ψ - φ0‖^2) ≤ δ / (2π) ≤ 1/4
  have hN0_diff : |N0 - 1| ≤ δ / (2 * Real.pi) := by
    have hψ_sq : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hψ.1.aestronglyMeasurable).1 hψ.1
    have hφ0_sq : Integrable (fun t : ℝ => ‖φ0 t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hφ0_mem.aestronglyMeasurable).1 hφ0_mem
    have hd_sq : Integrable (fun t : ℝ => ‖ψ t - φ0 t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hψ.1.sub hφ0_mem).aestronglyMeasurable).1 (hψ.1.sub hφ0_mem)
    have hl2_tri : ∀ (u v : Wavefunction), MemLp u 2 volume → MemLp v 2 volume →
        Real.sqrt (∫ t : ℝ, Complex.normSq (u t + v t)) ≤
          Real.sqrt (∫ t : ℝ, Complex.normSq (u t)) + Real.sqrt (∫ t : ℝ, Complex.normSq (v t)) := by
      intro u v hu hv
      have hu2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
      have hv2 : Integrable (fun t : ℝ => ‖v t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
      have huv_prod : Integrable (fun t : ℝ => ‖u t‖ * ‖v t‖) volume := by
        refine ((hu2.add hv2).div_const 2).mono' (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm)
          (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]
      have hcs : (∫ t : ℝ, ‖u t‖ * ‖v t‖) ≤
          Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) := by
        set A := Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2)
        set B := Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)
        have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
        have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
        have hA2 : A ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
        have hB2 : B ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
        by_cases hA0 : A = 0
        · have hu0 : (∫ t : ℝ, ‖u t‖ ^ 2) = 0 := by rw [← hA2, hA0]; ring
          have hae0 : (fun t : ℝ => ‖u t‖ ^ 2) =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu2).mp hu0
          have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
            filter_upwards [hae0] with t ht
            dsimp only [Pi.zero_apply] at ht ⊢
            have h1 : ‖u t‖ = 0 := sq_eq_zero_iff.mp ht
            rw [h1, zero_mul]
          rw [integral_congr_ae hprod0, integral_zero, hA0, zero_mul]
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          by_cases hB0 : B = 0
          · have hv0 : (∫ t : ℝ, ‖v t‖ ^ 2) = 0 := by rw [← hB2, hB0]; ring
            have hae0 : (fun t : ℝ => ‖v t‖ ^ 2) =ᵐ[volume] 0 :=
              (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv2).mp hv0
            have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
              filter_upwards [hae0] with t ht
              dsimp only [Pi.zero_apply] at ht ⊢
              have h1 : ‖v t‖ = 0 := sq_eq_zero_iff.mp ht
              rw [h1, mul_zero]
            rw [integral_congr_ae hprod0, integral_zero, hB0, mul_zero]
          · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
            have h0 : 0 ≤ ∫ t : ℝ, (B * ‖u t‖ - A * ‖v t‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
            have hexp : (fun t : ℝ => (B * ‖u t‖ - A * ‖v t‖) ^ 2) =
                fun t : ℝ => (B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) - (2 * A * B) * (‖u t‖ * ‖v t‖) := by
              ext t; ring
            have hsum_uv : Integrable (fun t : ℝ => B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) volume :=
              (hu2.const_mul (B ^ 2)).add (hv2.const_mul (A ^ 2))
            rw [hexp, integral_sub hsum_uv (huv_prod.const_mul (2 * A * B)),
              integral_add (hu2.const_mul (B ^ 2)) (hv2.const_mul (A ^ 2)),
              integral_const_mul, integral_const_mul, integral_const_mul, ← hA2, ← hB2] at h0
            nlinarith [mul_pos hA_pos hB_pos]
      simp_rw [Complex.normSq_eq_norm_sq]
      have hlhs_le : (∫ t : ℝ, ‖u t + v t‖ ^ 2) ≤
          (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2 := by
        have hstep1 : (∫ t : ℝ, ‖u t + v t‖ ^ 2) ≤
            ∫ t : ℝ, (‖u t‖ ^ 2 + ‖v t‖ ^ 2 + 2 * (‖u t‖ * ‖v t‖)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            ((hu2.add hv2).add (huv_prod.const_mul 2)) (Eventually.of_forall fun t => ?_)
          dsimp only
          have ht := norm_add_le (u t) (v t)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
          nlinarith
        have hsum2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2 + ‖v t‖ ^ 2) volume := hu2.add hv2
        rw [integral_add hsum2 (huv_prod.const_mul 2), integral_add hu2 hv2, integral_const_mul] at hstep1
        have hrhs : (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2 =
            (∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2) +
              2 * (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) := by
          ring_nf
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        linarith
      calc
        Real.sqrt (∫ t : ℝ, ‖u t + v t‖ ^ 2)
            ≤ Real.sqrt ((Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2) :=
              Real.sqrt_le_sqrt hlhs_le
        _ = Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h1 : 1 ≤ N0 + Real.sqrt (∫ t : ℝ, Complex.normSq (ψ t - φ0 t)) := by
      have htri := hl2_tri φ0 (fun t => ψ t - φ0 t) hφ0_mem (hψ.1.sub hφ0_mem)
      have heq : (fun t : ℝ => Complex.normSq (φ0 t + (ψ t - φ0 t))) = fun t : ℝ => Complex.normSq (ψ t) := by
        ext t; congr 1; ring
      rw [heq, hψ.2, Real.sqrt_one] at htri
      exact htri
    have h2 : N0 ≤ 1 + Real.sqrt (∫ t : ℝ, Complex.normSq (ψ t - φ0 t)) := by
      have htri := hl2_tri ψ (fun t => -(ψ t - φ0 t)) hψ.1 (hψ.1.sub hφ0_mem).neg
      have heq : (fun t : ℝ => Complex.normSq (ψ t + -(ψ t - φ0 t))) = fun t : ℝ => Complex.normSq (φ0 t) := by
        ext t; congr 1; ring
      have hneg : (fun t : ℝ => Complex.normSq (-(ψ t - φ0 t))) = fun t => Complex.normSq (ψ t - φ0 t) := by
        ext t; exact Complex.normSq_neg _
      rw [heq, hψ.2, Real.sqrt_one, hneg] at htri
      exact htri
    rw [abs_le]
    constructor <;> linarith
  have hN0_ge_half : (1 / 2 : ℝ) ≤ N0 := by
    have h1 := (abs_le.mp hN0_diff).1
    have h2 : δ / (2 * Real.pi) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    linarith
  have hN0_pos : 0 < N0 := by linarith
  set φ : Wavefunction := fun t => ((N0⁻¹ : ℝ) : ℂ) * φ0 t
  have hφ_poly : d_IsPolyGauss φ := d_IsPolyGauss_const_mul _ hφ0_poly
  have hφ_mem : MemLp φ 2 volume := hφ0_mem.const_mul _
  have hφ_norm : (∫ t : ℝ, Complex.normSq (φ t)) = 1 := by
    have hpt : (fun t : ℝ => Complex.normSq (φ t)) = fun t : ℝ => (N0 ^ 2)⁻¹ * Complex.normSq (φ0 t) := by
      ext t
      dsimp only [φ]
      rw [map_mul, Complex.normSq_ofReal, ← sq, inv_pow]
    rw [hpt, integral_const_mul]
    have hN0_sq : N0 ^ 2 = ∫ t : ℝ, Complex.normSq (φ0 t) :=
      Real.sq_sqrt (integral_nonneg fun _ => Complex.normSq_nonneg _)
    rw [← hN0_sq, inv_mul_cancel₀ (pow_ne_zero 2 hN0_pos.ne')]
  have hφ_wf : IsWavefunction φ := ⟨hφ_mem, hφ_norm⟩
  have hBφ_int : Integrable (d_B φ) volume := by
    have heq : d_B φ = fun xp => ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp := by
      ext xp; exact d_B_const_mul _ _ xp
    rw [heq]; exact hBφ0_int.const_mul _
  have hQφ_int : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi φ xp)) volume :=
    d_integrable_sqrt_pureHusimi_of_B hBφ_int
  refine ⟨φ, hφ_wf, hφ_poly, hQφ_int, ?_⟩
  -- Final bound on ∫ √(pureHusimi (ψ - φ)) = (∫ ‖d_B (ψ - φ)‖) / √(2π) < ε
  simp_rw [d_sqrt_pureHusimi_eq]
  rw [integral_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hBφ0_le : (∫ xp : PhaseSpace, ‖d_B φ0 xp‖) ≤ M_B + δ := by
    calc
      (∫ xp : PhaseSpace, ‖d_B φ0 xp‖)
          ≤ ∫ xp : PhaseSpace, (‖d_B ψ xp‖ + ‖d_B (fun t => ψ t - φ0 t) xp‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hBψ.norm.add hB_diff0_int.norm) (Eventually.of_forall fun xp => ?_)
            dsimp only
            rw [d_B_sub hψ.1 hφ0_mem xp]
            have h1 := norm_sub_le (d_B ψ xp) (d_B ψ xp - d_B φ0 xp)
            simpa [sub_sub_cancel] using h1
      _ = M_B + ∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ0 t) xp‖ := integral_add hBψ.norm hB_diff0_int.norm
      _ ≤ M_B + δ := by linarith
  have hB_0φ_le : (∫ xp : PhaseSpace, ‖d_B (fun t => φ0 t - φ t) xp‖) ≤
      (δ / Real.pi) * (M_B + Real.pi) := by
    have heq : (fun xp : PhaseSpace => ‖d_B (fun t => φ0 t - φ t) xp‖) =
        fun xp : PhaseSpace => |1 - N0⁻¹| * ‖d_B φ0 xp‖ := by
      ext xp
      rw [d_B_sub hφ0_mem hφ_mem xp]
      have h1 : d_B φ xp = ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp := d_B_const_mul _ _ xp
      rw [h1]
      have hfac : d_B φ0 xp - ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp = ((1 - N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [heq, integral_const_mul]
    have hcoeff : |1 - N0⁻¹| ≤ δ / Real.pi := by
      have h1 : 1 - N0⁻¹ = (N0 - 1) / N0 := by field_simp [hN0_pos.ne']
      rw [h1, abs_div, abs_of_pos hN0_pos]
      calc
        |N0 - 1| / N0 ≤ (δ / (2 * Real.pi)) / (1 / 2) := by
          apply div_le_div₀ (by positivity) hN0_diff (by norm_num) hN0_ge_half
        _ = δ / Real.pi := by ring
    have hMB_le : (∫ xp : PhaseSpace, ‖d_B φ0 xp‖) ≤ M_B + Real.pi := by linarith
    exact mul_le_mul hcoeff hMB_le (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hB_0φ_int : Integrable (d_B (fun t => φ0 t - φ t)) volume := by
    have heq : d_B (fun t => φ0 t - φ t) = fun xp => d_B φ0 xp - d_B φ xp := by
      ext xp; exact d_B_sub hφ0_mem hφ_mem xp
    rw [heq]; exact hBφ0_int.sub hBφ_int
  have htot_le : (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ t) xp‖) <
      δ + (δ / Real.pi) * (M_B + Real.pi) := by
    calc
      (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ t) xp‖)
          ≤ ∫ xp : PhaseSpace, (‖d_B (fun t => ψ t - φ0 t) xp‖ + ‖d_B (fun t => φ0 t - φ t) xp‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hB_diff0_int.norm.add hB_0φ_int.norm) (Eventually.of_forall fun xp => ?_)
            dsimp only
            rw [d_B_sub hψ.1 hφ_mem xp, d_B_sub hψ.1 hφ0_mem xp, d_B_sub hφ0_mem hφ_mem xp]
            exact norm_sub_le_norm_sub_add_norm_sub (d_B ψ xp) (d_B φ0 xp) (d_B φ xp)
      _ = (∫ xp : PhaseSpace, ‖d_B (fun t => ψ t - φ0 t) xp‖) +
            (∫ xp : PhaseSpace, ‖d_B (fun t => φ0 t - φ t) xp‖) :=
            integral_add hB_diff0_int.norm hB_0φ_int.norm
      _ < δ + (δ / Real.pi) * (M_B + Real.pi) := add_lt_add_of_lt_of_le hdiff0_lt hB_0φ_le
  have hbound_eps : δ + (δ / Real.pi) * (M_B + Real.pi) ≤ ε * Real.sqrt (2 * Real.pi) := by
    have hfac : δ + (δ / Real.pi) * (M_B + Real.pi) = δ * (1 + (M_B + Real.pi) / Real.pi) := by ring
    rw [hfac]
    have hden_pos : 0 < 2 * (1 + (M_B + Real.pi) / Real.pi) := by positivity
    have hmul := (le_div_iff₀ hden_pos).mp hδ_le_eps
    linarith [mul_pos hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
  exact lt_of_lt_of_le htot_le hbound_eps
