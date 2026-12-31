import OMAStatements.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Measure

-- Reduction sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1 of Sharp one-mode Wigner-Husimi inequality at Renyi order one half
-- Credit: @knewberg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

private lemma rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma coherent_normSq (xp : PhaseSpace) (t : ℝ) :
    Complex.normSq (coherent xp t) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
  unfold coherent
  simp only [map_mul, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ)) =
      Real.exp (-((t - xp.1) ^ 2)) := by
    rw [← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    congr 1
    ring
  have h2 : Complex.normSq (Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h1, h2, mul_one, ← sq, rpow_neg_quarter_sq]

private lemma coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma coherent_isWavefunction (xp : PhaseSpace) : IsWavefunction (coherent xp) := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
      simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm (coherent_continuous xp).aestronglyMeasurable).2 hint_sq, ?_⟩
  simp_rw [coherent_normSq]
  rw [integral_const_mul]
  have hval : (∫ t : ℝ, Real.exp (-((t - xp.1) ^ 2))) = Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2))) xp.1]
    have hg := integral_gaussian (1 : ℝ)
    simpa using hg
  rw [hval, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

private lemma measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun y : ℝ => x - y) (volume : Measure ℝ) volume :=
  Measure.measurePreserving_sub_left (volume : Measure ℝ) x

private lemma norm_integral_conj_mul_le_one {f g : Wavefunction}
    (hf : IsWavefunction f) (hg : IsWavefunction g) :
    ‖∫ t : ℝ, conj (f t) * g t‖ ≤ 1 := by
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).1 hf.1
  have hg2 : Integrable (fun t : ℝ => ‖g t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.1.aestronglyMeasurable).1 hg.1
  have hdom : Integrable (fun t : ℝ => (‖f t‖ ^ 2 + ‖g t‖ ^ 2) / 2) volume :=
    (hf2.add hg2).div_const 2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => conj (f t) * g t) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.1.aestronglyMeasurable).mul
      hg.1.aestronglyMeasurable
  have hbound : ∀ t : ℝ, ‖conj (f t) * g t‖ ≤ (‖f t‖ ^ 2 + ‖g t‖ ^ 2) / 2 := by
    intro t
    simp only [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]
  have hint : Integrable (fun t : ℝ => conj (f t) * g t) volume :=
    hdom.mono' hmeas (Filter.Eventually.of_forall hbound)
  calc
    ‖∫ t : ℝ, conj (f t) * g t‖ ≤ ∫ t : ℝ, ‖conj (f t) * g t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (‖f t‖ ^ 2 + ‖g t‖ ^ 2) / 2 :=
      integral_mono hint.norm hdom hbound
    _ = ((∫ t : ℝ, ‖f t‖ ^ 2) + (∫ t : ℝ, ‖g t‖ ^ 2)) / 2 := by
      rw [integral_div, integral_add hf2 hg2]
    _ = 1 := by
      have hf1 : (∫ t : ℝ, ‖f t‖ ^ 2) = 1 := by
        simpa [Complex.normSq_eq_norm_sq] using hf.2
      have hg1 : (∫ t : ℝ, ‖g t‖ ^ 2) = 1 := by
        simpa [Complex.normSq_eq_norm_sq] using hg.2
      rw [hf1, hg1]
      norm_num

private lemma pureHusimi_nonneg (ψ : Wavefunction) (xp : PhaseSpace) :
    0 ≤ pureHusimi ψ xp := by
  unfold pureHusimi
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

private lemma pureHusimi_le (ψ : Wavefunction) (hψ : IsWavefunction ψ) (xp : PhaseSpace) :
    pureHusimi ψ xp ≤ (2 * Real.pi)⁻¹ := by
  unfold pureHusimi
  rw [div_eq_mul_inv]
  have h1 : Complex.normSq (∫ t : ℝ, conj (coherent xp t) * ψ t) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hle := norm_integral_conj_mul_le_one (coherent_isWavefunction xp) hψ
    nlinarith [norm_nonneg (∫ t : ℝ, conj (coherent xp t) * ψ t)]
  have hpos : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  nlinarith

private lemma pureWigner_abs_le (ψ : Wavefunction) (hψ : IsWavefunction ψ) (xp : PhaseSpace) :
    |pureWigner ψ xp| ≤ Real.pi⁻¹ := by
  unfold pureWigner
  rw [abs_div, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  have hadd : IsWavefunction (fun y : ℝ => ψ (xp.1 + y)) := by
    have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1
    refine ⟨hψ.1.comp_measurePreserving hmp, ?_⟩
    simpa [integral_add_left_eq_self (fun t => Complex.normSq (ψ t)) xp.1] using hψ.2
  have hsub : IsWavefunction (fun y : ℝ => ψ (xp.1 - y)) := by
    have hmp := measurePreserving_sub_left_real xp.1
    refine ⟨hψ.1.comp_measurePreserving hmp, ?_⟩
    have h1 : (∫ y : ℝ, Complex.normSq (ψ (xp.1 - y))) = ∫ t : ℝ, Complex.normSq (ψ t) := by
      have hsub_eq : (fun y : ℝ => Complex.normSq (ψ (xp.1 - y))) =
          (fun y : ℝ => Complex.normSq (ψ (xp.1 + (-y)))) := by
        ext y
        rw [sub_eq_add_neg]
      rw [hsub_eq, integral_neg_eq_self (fun y : ℝ => Complex.normSq (ψ (xp.1 + y))),
        integral_add_left_eq_self (fun t => Complex.normSq (ψ t)) xp.1]
    rw [h1]
    exact hψ.2
  have hf2 : Integrable (fun y : ℝ => ‖ψ (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.1.aestronglyMeasurable).1 hadd.1
  have hg2 : Integrable (fun y : ℝ => ‖ψ (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.1.aestronglyMeasurable).1 hsub.1
  have hdom : Integrable (fun y : ℝ => (‖ψ (xp.1 + y)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2) volume :=
    (hf2.add hg2).div_const 2
  have hphase_cont : Continuous (fun y : ℝ => Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.1.aestronglyMeasurable).mul
      hsub.1.aestronglyMeasurable).mul hphase_cont.aestronglyMeasurable
  have hbound : ∀ y : ℝ,
      ‖conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
        (‖ψ (xp.1 + y)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 := by
    intro y
    simp only [norm_mul, Complex.norm_conj]
    have hph : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hph, mul_one]
    nlinarith [sq_nonneg (‖ψ (xp.1 + y)‖ - ‖ψ (xp.1 - y)‖)]
  have hint : Integrable
      (fun y : ℝ => conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    hdom.mono' hmeas (Filter.Eventually.of_forall hbound)
  have hre_le : |(∫ y : ℝ, conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).re| ≤ 1 := by
    calc
      |(∫ y : ℝ, conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).re|
          ≤ ‖∫ y : ℝ, conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ∫ y : ℝ, ‖conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖ψ (xp.1 + y)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 :=
        integral_mono hint.norm hdom hbound
      _ = ((∫ y : ℝ, ‖ψ (xp.1 + y)‖ ^ 2) + (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2)) / 2 := by
        rw [integral_div, integral_add hf2 hg2]
      _ = 1 := by
        have h1 : (∫ y : ℝ, ‖ψ (xp.1 + y)‖ ^ 2) = 1 := by
          simpa [Complex.normSq_eq_norm_sq] using hadd.2
        have h2 : (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2) = 1 := by
          simpa [Complex.normSq_eq_norm_sq] using hsub.2
        rw [h1, h2]
        norm_num
  have hpi_inv : 0 ≤ Real.pi⁻¹ := by positivity
  nlinarith

private lemma pureHusimi_continuous (ψ : Wavefunction) (hψ : IsWavefunction ψ) :
    Continuous (pureHusimi ψ) := by
  unfold pureHusimi
  have hinner : Continuous (fun xp : PhaseSpace => ∫ t : ℝ, conj (coherent xp t) * ψ t) := by
    rw [continuous_iff_continuousAt]
    intro xp0
    have hψ2 : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hψ.1.aestronglyMeasurable).1 hψ.1
    have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2)) volume := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      simpa [sub_eq_add_neg] using h0.comp_sub_right xp0.1
    have hbound_int : Integrable
        (fun t : ℝ =>
          ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
            ‖ψ t‖ ^ 2) / 2) volume :=
      ((hg.const_mul _).add hψ2).div_const 2
    have hnhds : ∀ᶠ xp : PhaseSpace in nhds xp0, |xp.1 - xp0.1| < 1 := by
      have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated
      (bound := fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖ψ t‖ ^ 2) / 2)
      ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun xp =>
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (coherent_continuous xp).aestronglyMeasurable).mul hψ.1.aestronglyMeasurable
    · refine hnhds.mono fun xp hxp => Filter.Eventually.of_forall fun t => ?_
      simp only [norm_mul, Complex.norm_conj]
      have hsq : ‖coherent xp t‖ ^ 2 ≤
          (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, coherent_normSq, mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hdx : (xp.1 - xp0.1) ^ 2 ≤ 1 := by
          have h1 : |xp.1 - xp0.1| ≤ 1 := le_of_lt hxp
          rw [← sq_abs]
          nlinarith [abs_nonneg (xp.1 - xp0.1)]
        have hsplit : (t - xp0.1) ^ 2 ≤ 2 * (t - xp.1) ^ 2 + 2 * (xp.1 - xp0.1) ^ 2 := by
          nlinarith [sq_nonneg ((t - xp.1) - (xp.1 - xp0.1))]
        nlinarith
      nlinarith [sq_nonneg (‖coherent xp t‖ - ‖ψ t‖)]
    · refine Filter.Eventually.of_forall fun t => ?_
      have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * ψ t) := by
        unfold coherent
        fun_prop
      exact hc.continuousAt
  exact (Complex.continuous_normSq.comp hinner).div_const _

private lemma pureWigner_stronglyMeasurable (ψ : Wavefunction) (hψ : IsWavefunction ψ) :
    StronglyMeasurable (pureWigner ψ) := by
  let φ := hψ.1.aestronglyMeasurable.mk ψ
  have hφ : StronglyMeasurable φ := hψ.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : ψ =ᵐ[volume] φ := hψ.1.aestronglyMeasurable.ae_eq_mk
  have heq : pureWigner ψ = pureWigner φ := by
    ext xp
    unfold pureWigner
    congr 2
    apply integral_congr_ae
    have h1 : (fun y : ℝ => ψ (xp.1 + y)) =ᵐ[volume] (fun y : ℝ => φ (xp.1 + y)) :=
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
    have h2 : (fun y : ℝ => ψ (xp.1 - y)) =ᵐ[volume] (fun y : ℝ => φ (xp.1 - y)) :=
      (measurePreserving_sub_left_real xp.1).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
  rw [heq]
  unfold pureWigner
  have hF : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
      conj (φ (xpy.1.1 + xpy.2)) * φ (xpy.1.1 - xpy.2) *
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
    have h1 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => conj (φ (xpy.1.1 + xpy.2))) :=
      Complex.continuous_conj.comp_stronglyMeasurable
        (hφ.comp_measurable ((measurable_fst.comp measurable_fst).add measurable_snd))
    have h2 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => φ (xpy.1.1 - xpy.2)) :=
      hφ.comp_measurable ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have h3 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
      have hc : Continuous (fun xpy : PhaseSpace × ℝ =>
          Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
        fun_prop
      exact hc.stronglyMeasurable
    exact (h1.mul h2).mul h3
  have hint_m : StronglyMeasurable (fun xp : PhaseSpace =>
      ∫ y : ℝ, conj (φ (xp.1 + y)) * φ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) :=
    hF.integral_prod_right'
  exact (continuous_id.div_const Real.pi).comp_stronglyMeasurable
    (Complex.continuous_re.comp_stronglyMeasurable hint_m)

private lemma pureWigner_congr_phase_ae {ψ φ : Wavefunction} {phase : ℂ}
    (hphase : Complex.normSq phase = 1)
    (hae : ψ =ᵐ[volume] (fun t => phase * φ t)) (xp : PhaseSpace) :
    pureWigner ψ xp = pureWigner φ xp := by
  unfold pureWigner
  congr 2
  apply integral_congr_ae
  have h1 : (fun y : ℝ => ψ (xp.1 + y)) =ᵐ[volume] (fun y : ℝ => phase * φ (xp.1 + y)) :=
    (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
  have h2 : (fun y : ℝ => ψ (xp.1 - y)) =ᵐ[volume] (fun y : ℝ => phase * φ (xp.1 - y)) :=
    (measurePreserving_sub_left_real xp.1).quasiMeasurePreserving.ae_eq_comp hae
  have hpp : conj phase * phase = 1 := by
    rw [mul_comm, Complex.mul_conj, hphase]
    simp
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2, map_mul]
  calc
    conj phase * conj (φ (xp.1 + y)) * (phase * φ (xp.1 - y)) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))
        = (conj phase * phase) * (conj (φ (xp.1 + y)) * φ (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by ring
    _ = conj (φ (xp.1 + y)) * φ (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by rw [hpp, one_mul]

private lemma pureHusimi_congr_phase_ae {ψ φ : Wavefunction} {phase : ℂ}
    (hphase : Complex.normSq phase = 1)
    (hae : ψ =ᵐ[volume] (fun t => phase * φ t)) (xp : PhaseSpace) :
    pureHusimi ψ xp = pureHusimi φ xp := by
  unfold pureHusimi
  congr 1
  have hint : (∫ t : ℝ, conj (coherent xp t) * ψ t) =
      phase * (∫ t : ℝ, conj (coherent xp t) * φ t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    rw [ht]
    ring
  rw [hint, map_mul, hphase, one_mul]

private lemma complex_cpow_pi_half :
    ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [div_one, Real.sqrt_eq_rpow]
  have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hcast, ← Complex.ofReal_cpow Real.pi_pos.le]

private lemma pureWigner_coherent (xp0 xp : PhaseSpace) :
    pureWigner (coherent xp0) xp =
      Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) / Real.pi := by
  unfold pureWigner
  congr 1
  have hintegrand : ∀ y : ℝ,
      conj (coherent xp0 (xp.1 + y)) * coherent xp0 (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) =
      (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((2 * (xp.2 - xp0.2) : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2)) := by
    intro y
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hre1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, rpow_neg_quarter_sq]
    have hexp :
        Complex.exp ((-((xp.1 + y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((xp0.2 * (xp.1 + y - xp0.1 / 2) : ℝ) : ℂ)) *
        Complex.exp ((-((xp.1 - y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((xp0.2 * (xp.1 - y - xp0.1 / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) =
        Complex.exp ((-((xp.1 - xp0.1) ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((2 * (xp.2 - xp0.2) : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2)) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((xp.1 + y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp0.2 * (xp.1 + y - xp0.1 / 2) : ℝ) : ℂ)) *
          (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((xp.1 - y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((xp0.2 * (xp.1 - y - xp0.1 / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))
          = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp ((-((xp.1 + y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((xp0.2 * (xp.1 + y - xp0.1 / 2) : ℝ) : ℂ)) *
            Complex.exp ((-((xp.1 - y - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((xp0.2 * (xp.1 - y - xp0.1 / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by ring
      _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((-((xp.1 - xp0.1) ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((2 * (xp.2 - xp0.2) : ℝ) : ℂ) * (y : ℂ)) *
              Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2))) := by rw [hre1, hexp]
      _ = (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((2 * (xp.2 - xp0.2) : ℝ) : ℂ) * (y : ℂ)) *
              Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_exp]
            ring
  simp_rw [hintegrand]
  rw [integral_const_mul, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  rw [complex_cpow_pi_half]
  have hcexp : Complex.exp (-((2 * (xp.2 - xp0.2) : ℝ) : ℂ) ^ 2 / (4 * 1)) =
      (Real.exp (-((xp.2 - xp0.2) ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hcexp]
  have hsimp : (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2)) : ℝ) : ℂ) *
      ((Real.sqrt Real.pi : ℂ) * (Real.exp (-((xp.2 - xp0.2) ^ 2)) : ℂ)) =
      (Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) : ℂ) := by
    have hsqrt : (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi = 1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hcomb : Real.exp (-((xp.1 - xp0.1) ^ 2)) * Real.exp (-((xp.2 - xp0.2) ^ 2)) =
        Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2)) *
          (Real.sqrt Real.pi * Real.exp (-((xp.2 - xp0.2) ^ 2)))
          = ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
            (Real.exp (-((xp.1 - xp0.1) ^ 2)) * Real.exp (-((xp.2 - xp0.2) ^ 2))) := by ring
      _ = Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) := by rw [hsqrt, one_mul, hcomb]
  rw [hsimp, Complex.ofReal_re]

private lemma pureHusimi_coherent (xp0 xp : PhaseSpace) :
    pureHusimi (coherent xp0) xp =
      Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2) / 2) / (2 * Real.pi) := by
  unfold pureHusimi
  congr 1
  let m : ℝ := (xp.1 + xp0.1) / 2
  rw [← integral_add_right_eq_self (fun t : ℝ => conj (coherent xp t) * coherent xp0 t) m]
  have hintegrand : ∀ s : ℝ,
      conj (coherent xp (s + m)) * coherent xp0 (s + m) =
      ((((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2) / 4) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((xp0.2 - xp.2) * m + (xp.2 * xp.1 - xp0.2 * xp0.1) / 2 : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * ((xp0.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (-(1 : ℂ) * (s : ℂ) ^ 2)) := by
    intro s
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hre1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, rpow_neg_quarter_sq]
    have hexp :
        Complex.exp ((-((s + m - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((xp.2 * (s + m - xp.1 / 2) : ℝ) : ℂ)) *
        Complex.exp ((-((s + m - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((xp0.2 * (s + m - xp0.1 / 2) : ℝ) : ℂ)) =
        Complex.exp ((-((xp.1 - xp0.1) ^ 2) / 4 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((xp0.2 - xp.2) * m + (xp.2 * xp.1 - xp0.2 * xp0.1) / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((xp0.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (-(1 : ℂ) * (s : ℂ) ^ 2)) := by
      simp only [← Complex.exp_add]
      congr 1
      dsimp only [m]
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((s + m - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (s + m - xp.1 / 2) : ℝ) : ℂ)) *
          (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((s + m - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((xp0.2 * (s + m - xp0.1 / 2) : ℝ) : ℂ)))
          = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp ((-((s + m - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((xp.2 * (s + m - xp.1 / 2) : ℝ) : ℂ)) *
            Complex.exp ((-((s + m - xp0.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((xp0.2 * (s + m - xp0.1 / 2) : ℝ) : ℂ))) := by ring
      _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((-((xp.1 - xp0.1) ^ 2) / 4 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((xp0.2 - xp.2) * m + (xp.2 * xp.1 - xp0.2 * xp0.1) / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((xp0.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-(1 : ℂ) * (s : ℂ) ^ 2))) := by rw [hre1, hexp]
      _ = ((((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2) / 4) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((xp0.2 - xp.2) * m + (xp.2 * xp.1 - xp0.2 * xp0.1) / 2 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((xp0.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-(1 : ℂ) * (s : ℂ) ^ 2)) := by
            rw [Complex.ofReal_mul, Complex.ofReal_exp]; ring
  simp_rw [hintegrand]
  rw [integral_const_mul, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  rw [complex_cpow_pi_half]
  have hcexp : Complex.exp (-((xp0.2 - xp.2 : ℝ) : ℂ) ^ 2 / (4 * 1)) =
      (Real.exp (-((xp.2 - xp0.2) ^ 2) / 4) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hcexp]
  simp only [map_mul, Complex.normSq_ofReal]
  have hph : Complex.normSq
      (Complex.exp (Complex.I * (((xp0.2 - xp.2) * m + (xp.2 * xp.1 - xp0.2 * xp0.1) / 2 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [hph, mul_one]
  have hsqrt : (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  calc
    (Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2) / 4) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((xp.1 - xp0.1) ^ 2) / 4)) *
        (Real.sqrt Real.pi * Real.sqrt Real.pi *
          (Real.exp (-((xp.2 - xp0.2) ^ 2) / 4) * Real.exp (-((xp.2 - xp0.2) ^ 2) / 4)))
        = (((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) ^ 2) *
          ((Real.exp (-((xp.1 - xp0.1) ^ 2) / 4) * Real.exp (-((xp.1 - xp0.1) ^ 2) / 4)) *
           (Real.exp (-((xp.2 - xp0.2) ^ 2) / 4) * Real.exp (-((xp.2 - xp0.2) ^ 2) / 4))) := by ring
    _ = Real.exp (-((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2) / 2) := by
      rw [hsqrt, one_pow, one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

private lemma integrable_gaussian_2d (a : ℝ) (ha : 0 < a) (xp0 : PhaseSpace) :
    Integrable (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2))) volume := by
  have hx : Integrable (fun x : ℝ => Real.exp (-a * (x - xp0.1) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right xp0.1
  have hp : Integrable (fun p : ℝ => Real.exp (-a * (p - xp0.2) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right xp0.2
  have hprod := hx.mul_prod hp
  refine hprod.congr (Filter.Eventually.of_forall fun xp => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private lemma integral_gaussian_2d (a : ℝ) (ha : 0 < a) (xp0 : PhaseSpace) :
    (∫ xp : PhaseSpace, Real.exp (-a * ((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2))) = Real.pi / a := by
  have heq : (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2))) =
      fun xp : PhaseSpace => Real.exp (-a * (xp.1 - xp0.1) ^ 2) * Real.exp (-a * (xp.2 - xp0.2) ^ 2) := by
    ext xp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  have hmul : (∫ xp : ℝ × ℝ,
      Real.exp (-a * (xp.1 - xp0.1) ^ 2) * Real.exp (-a * (xp.2 - xp0.2) ^ 2) ∂(volume.prod volume)) =
      (∫ x : ℝ, Real.exp (-a * (x - xp0.1) ^ 2)) * (∫ p : ℝ, Real.exp (-a * (p - xp0.2) ^ 2)) :=
    integral_prod_mul (f := fun x : ℝ => Real.exp (-a * (x - xp0.1) ^ 2))
      (g := fun p : ℝ => Real.exp (-a * (p - xp0.2) ^ 2))
  change (∫ xp : ℝ × ℝ,
      Real.exp (-a * (xp.1 - xp0.1) ^ 2) * Real.exp (-a * (xp.2 - xp0.2) ^ 2) ∂(volume.prod volume)) = Real.pi / a
  rw [hmul]
  have hx : (∫ x : ℝ, Real.exp (-a * (x - xp0.1) ^ 2)) = Real.sqrt (Real.pi / a) := by
    rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) xp0.1, integral_gaussian a]
  have hp : (∫ p : ℝ, Real.exp (-a * (p - xp0.2) ^ 2)) = Real.sqrt (Real.pi / a) := by
    rw [integral_sub_right_eq_self (fun p : ℝ => Real.exp (-a * p ^ 2)) xp0.2, integral_gaussian a]
  rw [hx, hp, Real.mul_self_sqrt (by positivity)]

private lemma pureWigner_coherent_integral (xp0 : PhaseSpace) :
    Integrable (fun xp : PhaseSpace => |pureWigner (coherent xp0) xp|) volume ∧
      (∫ xp : PhaseSpace, |pureWigner (coherent xp0) xp|) = 1 := by
  have heq : (fun xp : PhaseSpace => |pureWigner (coherent xp0) xp|) =
      fun xp : PhaseSpace => Real.exp (-(1 : ℝ) * ((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) / Real.pi := by
    ext xp
    rw [pureWigner_coherent, abs_of_pos (by positivity)]
    congr 1
    ring_nf
  rw [heq]
  refine ⟨(integrable_gaussian_2d 1 zero_lt_one xp0).div_const Real.pi, ?_⟩
  rw [integral_div, integral_gaussian_2d 1 zero_lt_one xp0, div_one, div_self Real.pi_ne_zero]

private lemma pureHusimi_coherent_sqrt_integral (xp0 : PhaseSpace) :
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi (coherent xp0) xp)) volume ∧
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (coherent xp0) xp)) = 2 * Real.sqrt (2 * Real.pi) := by
  have heq : (fun xp : PhaseSpace => Real.sqrt (pureHusimi (coherent xp0) xp)) =
      fun xp : PhaseSpace =>
        Real.exp (-(1 / 4 : ℝ) * ((xp.1 - xp0.1) ^ 2 + (xp.2 - xp0.2) ^ 2)) / Real.sqrt (2 * Real.pi) := by
    ext xp
    rw [pureHusimi_coherent, Real.sqrt_div (by positivity)]
    congr 1
    rw [← Real.exp_half]
    congr 1
    ring
  rw [heq]
  refine ⟨(integrable_gaussian_2d (1 / 4) (by norm_num) xp0).div_const _, ?_⟩
  rw [integral_div, integral_gaussian_2d (1 / 4) (by norm_num) xp0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [div_eq_iff hsq]
  have hmul : 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 4 * Real.pi := by
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    ring
  rw [hmul]
  ring

private lemma husimi_summable {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) (xp : PhaseSpace) :
    Summable (fun i => weight i * pureHusimi (ψ i) xp) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hens.1 i) (pureHusimi_nonneg (ψ i) xp))
    (fun i => mul_le_mul_of_nonneg_left (pureHusimi_le (ψ i) (hens.2.2.2 i) xp) (hens.1 i))
    (hens.2.1.mul_right (2 * Real.pi)⁻¹)

private lemma wigner_summable {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) (xp : PhaseSpace) :
    Summable (fun i => weight i * pureWigner (ψ i) xp) := by
  refine Summable.of_norm_bounded (g := fun i => weight i * Real.pi⁻¹) (hens.2.1.mul_right _) ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hens.1 i)]
  exact mul_le_mul_of_nonneg_left (pureWigner_abs_le (ψ i) (hens.2.2.2 i) xp) (hens.1 i)

private lemma pureHusimi_sqrt_integrable_of_pos {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (husimi weight ψ xp)) volume)
    {i : ℕ} (hi : 0 < weight i) :
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi (ψ i) xp)) volume := by
  have hmeas : AEStronglyMeasurable (fun xp : PhaseSpace => Real.sqrt (pureHusimi (ψ i) xp)) volume :=
    (Real.continuous_sqrt.comp (pureHusimi_continuous (ψ i) (hens.2.2.2 i))).aestronglyMeasurable
  have hdom : Integrable (fun xp : PhaseSpace => (Real.sqrt (weight i))⁻¹ * Real.sqrt (husimi weight ψ xp)) volume :=
    hQ.const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun xp => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hterm : weight i * pureHusimi (ψ i) xp ≤ husimi weight ψ xp :=
    (husimi_summable hens xp).le_tsum i (fun j _ => mul_nonneg (hens.1 j) (pureHusimi_nonneg (ψ j) xp))
  have hsq : Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp) ≤ Real.sqrt (husimi weight ψ xp) := by
    rw [← Real.sqrt_mul (hens.1 i)]
    exact Real.sqrt_le_sqrt hterm
  have hpos : 0 < Real.sqrt (weight i) := Real.sqrt_pos.mpr hi
  calc
    Real.sqrt (pureHusimi (ψ i) xp)
        = (Real.sqrt (weight i))⁻¹ * (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (Real.sqrt (weight i))⁻¹ * Real.sqrt (husimi weight ψ xp) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma concavity_finset {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (husimi weight ψ xp)) volume)
    (F : Finset ℕ) :
    (∑ i ∈ F, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) ≤
      (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2 := by
  set S : ℝ := ∑ i ∈ F, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hens.1 i) (sq_nonneg _)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0]
    exact sq_nonneg _
  have hterm_int : ∀ i ∈ F,
      Integrable (fun xp : PhaseSpace =>
        weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
          Real.sqrt (pureHusimi (ψ i) xp)) volume := by
    intro i _
    rcases eq_or_lt_of_le (hens.1 i) with hw0 | hwpos
    · simp [← hw0]
    · exact (pureHusimi_sqrt_integrable_of_pos hens hQ hwpos).const_mul _
  have hpt : ∀ xp : PhaseSpace,
      (∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
          Real.sqrt (pureHusimi (ψ i) xp)) ≤
        Real.sqrt S * Real.sqrt (husimi weight ψ xp) := by
    intro xp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun i => Real.sqrt (weight i) * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)))
      (fun i => Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp))
    have hlhs : (∑ i ∈ F, (Real.sqrt (weight i) * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y))) *
        (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp))) =
        ∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
          Real.sqrt (pureHusimi (ψ i) xp) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        Real.sqrt (weight i) * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
            (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp))
            = (Real.sqrt (weight i) * Real.sqrt (weight i)) *
              (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
              Real.sqrt (pureHusimi (ψ i) xp) := by ring
        _ = weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
              Real.sqrt (pureHusimi (ψ i) xp) := by rw [Real.mul_self_sqrt (hens.1 i)]
    have hr1 : (∑ i ∈ F, (Real.sqrt (weight i) * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y))) ^ 2) = S := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hens.1 i)]
    have hr2 : (∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) ≤ husimi weight ψ xp := by
      calc
        (∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2)
            = ∑ i ∈ F, weight i * pureHusimi (ψ i) xp := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Real.sq_sqrt (hens.1 i), Real.sq_sqrt (pureHusimi_nonneg (ψ i) xp)]
        _ ≤ husimi weight ψ xp :=
              (husimi_summable hens xp).sum_le_tsum F (fun j _ => mul_nonneg (hens.1 j) (pureHusimi_nonneg (ψ j) xp))
    rw [hlhs, hr1] at hcs
    have hsq_le : (∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
        Real.sqrt (pureHusimi (ψ i) xp)) ^ 2 ≤ S * husimi weight ψ xp :=
      hcs.trans (mul_le_mul_of_nonneg_left hr2 hS_nonneg)
    have hsum_nonneg : 0 ≤ ∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
        Real.sqrt (pureHusimi (ψ i) xp) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hens.1 i) (integral_nonneg fun _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc
      (∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
          Real.sqrt (pureHusimi (ψ i) xp))
          = Real.sqrt ((∑ i ∈ F, weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
              Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
      _ ≤ Real.sqrt (S * husimi weight ψ xp) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt S * Real.sqrt (husimi weight ψ xp) := Real.sqrt_mul hS_nonneg _
  have hint_le := integral_mono (integrable_finsetSum F hterm_int) (hQ.const_mul (Real.sqrt S)) hpt
  rw [integral_finsetSum F hterm_int, integral_const_mul] at hint_le
  have hlhs_int : (∑ i ∈ F, ∫ xp : PhaseSpace,
      weight i * (∫ y : PhaseSpace, Real.sqrt (pureHusimi (ψ i) y)) *
        Real.sqrt (pureHusimi (ψ i) xp)) = S := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  rw [hlhs_int] at hint_le
  have hsqrtS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  have hle_M : Real.sqrt S ≤ ∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp) := by
    have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * ∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp) := by
      rwa [Real.mul_self_sqrt hS_nonneg]
    exact le_of_mul_le_mul_left this hsqrtS
  calc
    S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_nonneg).symm
    _ ≤ (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2 :=
      pow_le_pow_left₀ hsqrtS.le hle_M 2

private lemma husimi_continuous {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) :
    Continuous (husimi weight ψ) := by
  unfold husimi
  refine continuous_tsum
    (fun i => continuous_const.mul (pureHusimi_continuous (ψ i) (hens.2.2.2 i)))
    (hens.2.1.mul_right (2 * Real.pi)⁻¹) ?_
  intro i xp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hens.1 i), abs_of_nonneg (pureHusimi_nonneg (ψ i) xp)]
  exact mul_le_mul_of_nonneg_left (pureHusimi_le (ψ i) (hens.2.2.2 i) xp) (hens.1 i)

private lemma weighted_sqrt_husimi_continuous {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) :
    Continuous (fun xp : PhaseSpace => ∑' i, weight i * Real.sqrt (pureHusimi (ψ i) xp)) := by
  refine continuous_tsum
    (fun i => continuous_const.mul (Real.continuous_sqrt.comp (pureHusimi_continuous (ψ i) (hens.2.2.2 i))))
    (hens.2.1.mul_right (Real.sqrt (2 * Real.pi)⁻¹)) ?_
  intro i xp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hens.1 i), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pureHusimi_le (ψ i) (hens.2.2.2 i) xp)) (hens.1 i)

private lemma weighted_sqrt_husimi_summable {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) (xp : PhaseSpace) :
    Summable (fun i => weight i * Real.sqrt (pureHusimi (ψ i) xp)) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hens.1 i) (Real.sqrt_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pureHusimi_le (ψ i) (hens.2.2.2 i) xp)) (hens.1 i))
    (hens.2.1.mul_right (Real.sqrt (2 * Real.pi)⁻¹))

private lemma weighted_sqrt_le_sqrt_husimi {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) (xp : PhaseSpace) :
    (∑' i, weight i * Real.sqrt (pureHusimi (ψ i) xp)) ≤ Real.sqrt (husimi weight ψ xp) := by
  have hfin : ∀ F : Finset ℕ,
      (∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp)) ≤ Real.sqrt (husimi weight ψ xp) := by
    intro F
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun i => Real.sqrt (weight i))
      (fun i => Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp))
    have hlhs : (∑ i ∈ F, Real.sqrt (weight i) * (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp))) =
        ∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hens.1 i)]
    have hr1 : (∑ i ∈ F, (Real.sqrt (weight i)) ^ 2) ≤ 1 := by
      calc
        (∑ i ∈ F, (Real.sqrt (weight i)) ^ 2) = ∑ i ∈ F, weight i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hens.1 i)
        _ ≤ ∑' i, weight i := hens.2.1.sum_le_tsum F (fun j _ => hens.1 j)
        _ = 1 := hens.2.2.1
    have hr2 : (∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) ≤ husimi weight ψ xp := by
      calc
        (∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2)
            = ∑ i ∈ F, weight i * pureHusimi (ψ i) xp := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Real.sq_sqrt (hens.1 i), Real.sq_sqrt (pureHusimi_nonneg (ψ i) xp)]
        _ ≤ husimi weight ψ xp :=
              (husimi_summable hens xp).sum_le_tsum F (fun j _ => mul_nonneg (hens.1 j) (pureHusimi_nonneg (ψ j) xp))
    rw [hlhs] at hcs
    have hr2_nonneg : 0 ≤ ∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2 ≤ husimi weight ψ xp := by
      calc
        (∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2
            ≤ (∑ i ∈ F, (Real.sqrt (weight i)) ^ 2) *
              (∑ i ∈ F, (Real.sqrt (weight i) * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) := hcs
        _ ≤ 1 * husimi weight ψ xp := mul_le_mul hr1 hr2 hr2_nonneg zero_le_one
        _ = husimi weight ψ xp := one_mul _
    have hnn : 0 ≤ ∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hens.1 i) (Real.sqrt_nonneg _)
    calc
      (∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp))
          = Real.sqrt ((∑ i ∈ F, weight i * Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) :=
            (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (husimi weight ψ xp) := Real.sqrt_le_sqrt hsq
  exact (weighted_sqrt_husimi_summable hens xp).tsum_le_of_sum_le hfin

private lemma weighted_sqrt_strict_of_pair {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) {i j : ℕ} (hij : i ≠ j)
    (hi : 0 < weight i) (hj : 0 < weight j) (xp : PhaseSpace)
    (hdiff : pureHusimi (ψ i) xp ≠ pureHusimi (ψ j) xp) :
    (∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) < Real.sqrt (husimi weight ψ xp) := by
  have hlagrange : ∀ F : Finset ℕ, i ∈ F → j ∈ F →
      (∑ k ∈ F, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 +
        weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2 ≤
        husimi weight ψ xp := by
    intro F hiF hjF
    have hdouble :
        2 * ((∑ a ∈ F, weight a) * (∑ b ∈ F, weight b * pureHusimi (ψ b) xp) -
          (∑ a ∈ F, weight a * Real.sqrt (pureHusimi (ψ a) xp)) ^ 2) =
        ∑ a ∈ F, ∑ b ∈ F, weight a * weight b *
          (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 := by
      have hterm : ∀ a b : ℕ,
          weight a * weight b * (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 =
          weight a * (weight b * pureHusimi (ψ b) xp) + (weight a * pureHusimi (ψ a) xp) * weight b -
          2 * (weight a * Real.sqrt (pureHusimi (ψ a) xp)) * (weight b * Real.sqrt (pureHusimi (ψ b) xp)) := by
        intro a b
        set ua := Real.sqrt (pureHusimi (ψ a) xp)
        set ub := Real.sqrt (pureHusimi (ψ b) xp)
        have ha : pureHusimi (ψ a) xp = ua ^ 2 := (Real.sq_sqrt (pureHusimi_nonneg (ψ a) xp)).symm
        have hb : pureHusimi (ψ b) xp = ub ^ 2 := (Real.sq_sqrt (pureHusimi_nonneg (ψ b) xp)).symm
        rw [ha, hb]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : (∑ a ∈ F, ∑ b ∈ F, weight a * (weight b * pureHusimi (ψ b) xp)) =
          (∑ a ∈ F, weight a) * (∑ b ∈ F, weight b * pureHusimi (ψ b) xp) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
      have s2 : (∑ a ∈ F, ∑ b ∈ F, (weight a * pureHusimi (ψ a) xp) * weight b) =
          (∑ a ∈ F, weight a) * (∑ b ∈ F, weight b * pureHusimi (ψ b) xp) := by
        rw [Finset.sum_comm]
        have : (∑ b ∈ F, ∑ a ∈ F, (weight a * pureHusimi (ψ a) xp) * weight b) =
            ∑ b ∈ F, weight b * (∑ a ∈ F, weight a * pureHusimi (ψ a) xp) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [this, ← Finset.sum_mul]
      have s3 : (∑ a ∈ F, ∑ b ∈ F,
          2 * (weight a * Real.sqrt (pureHusimi (ψ a) xp)) *
            (weight b * Real.sqrt (pureHusimi (ψ b) xp))) =
          2 * (∑ a ∈ F, weight a * Real.sqrt (pureHusimi (ψ a) xp)) ^ 2 := by
        have : (∑ a ∈ F, ∑ b ∈ F,
            2 * (weight a * Real.sqrt (pureHusimi (ψ a) xp)) *
              (weight b * Real.sqrt (pureHusimi (ψ b) xp))) =
            2 * ∑ a ∈ F, (weight a * Real.sqrt (pureHusimi (ψ a) xp)) *
              (∑ b ∈ F, weight b * Real.sqrt (pureHusimi (ψ b) xp)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [this, ← Finset.sum_mul, sq]
      rw [s1, s2, s3]
      ring
    have hpair_le :
        2 * (weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2) ≤
        ∑ a ∈ F, ∑ b ∈ F, weight a * weight b *
          (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 := by
      have hnn : ∀ a ∈ F, ∀ b ∈ F,
          0 ≤ weight a * weight b * (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 :=
        fun a _ b _ => mul_nonneg (mul_nonneg (hens.1 a) (hens.1 b)) (sq_nonneg _)
      have h1 : weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2 ≤
          ∑ b ∈ F, weight i * weight b * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 :=
        Finset.single_le_sum (fun b hb => hnn i hiF b hb) hjF
      have h2 : weight j * weight i * (Real.sqrt (pureHusimi (ψ j) xp) - Real.sqrt (pureHusimi (ψ i) xp)) ^ 2 ≤
          ∑ b ∈ F, weight j * weight b * (Real.sqrt (pureHusimi (ψ j) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 :=
        Finset.single_le_sum (fun b hb => hnn j hjF b hb) hiF
      have hsym : weight j * weight i * (Real.sqrt (pureHusimi (ψ j) xp) - Real.sqrt (pureHusimi (ψ i) xp)) ^ 2 =
          weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2 := by ring
      have hsub : ({i, j} : Finset ℕ) ⊆ F := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum2 :
          (∑ a ∈ ({i, j} : Finset ℕ), ∑ b ∈ F, weight a * weight b *
            (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2) ≤
          ∑ a ∈ F, ∑ b ∈ F, weight a * weight b *
            (Real.sqrt (pureHusimi (ψ a) xp) - Real.sqrt (pureHusimi (ψ b) xp)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
          Finset.sum_nonneg fun b hb => hnn a ha b hb
      rw [Finset.sum_pair hij] at hsum2
      linarith
    have hw1 : (∑ a ∈ F, weight a) ≤ 1 := by
      calc
        (∑ a ∈ F, weight a) ≤ ∑' a, weight a := hens.2.1.sum_le_tsum F (fun k _ => hens.1 k)
        _ = 1 := hens.2.2.1
    have hq1 : (∑ b ∈ F, weight b * pureHusimi (ψ b) xp) ≤ husimi weight ψ xp :=
      (husimi_summable hens xp).sum_le_tsum F (fun k _ => mul_nonneg (hens.1 k) (pureHusimi_nonneg (ψ k) xp))
    have hq_nn : 0 ≤ ∑ b ∈ F, weight b * pureHusimi (ψ b) xp :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hens.1 b) (pureHusimi_nonneg (ψ b) xp)
    have hprod_le : (∑ a ∈ F, weight a) * (∑ b ∈ F, weight b * pureHusimi (ψ b) xp) ≤ husimi weight ψ xp := by
      calc
        (∑ a ∈ F, weight a) * (∑ b ∈ F, weight b * pureHusimi (ψ b) xp)
            ≤ 1 * husimi weight ψ xp := mul_le_mul hw1 hq1 hq_nn zero_le_one
        _ = husimi weight ψ xp := one_mul _
    linarith
  have hgap : 0 < weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2 := by
    apply mul_pos (mul_pos hi hj)
    apply sq_pos_of_ne_zero
    intro hsub
    have hsq_eq : Real.sqrt (pureHusimi (ψ i) xp) = Real.sqrt (pureHusimi (ψ j) xp) := sub_eq_zero.mp hsub
    apply hdiff
    have := congrArg (fun x => x ^ 2) hsq_eq
    simpa [Real.sq_sqrt (pureHusimi_nonneg (ψ i) xp), Real.sq_sqrt (pureHusimi_nonneg (ψ j) xp)] using this
  have htsum_sq : (∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 +
      weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2 ≤
      husimi weight ψ xp := by
    have hhas : Filter.Tendsto
        (fun F : Finset ℕ =>
          (∑ k ∈ F, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 +
            weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2)
        Filter.atTop
        (nhds ((∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 +
          weight i * weight j * (Real.sqrt (pureHusimi (ψ i) xp) - Real.sqrt (pureHusimi (ψ j) xp)) ^ 2)) :=
      ((weighted_sqrt_husimi_summable hens xp).hasSum.pow 2).add tendsto_const_nhds
    refine le_of_tendsto hhas ?_
    rw [Filter.eventually_atTop]
    refine ⟨{i, j}, fun F hF => hlagrange F (hF (by simp)) (hF (by simp))⟩
  have hlt_sq : (∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 < husimi weight ψ xp := by linarith
  have hnn : 0 ≤ ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp) :=
    tsum_nonneg fun k => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _)
  calc
    (∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp))
        = Real.sqrt ((∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ < Real.sqrt (husimi weight ψ xp) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq

private lemma coherent_husimi_injective {xp0 xpj : PhaseSpace}
    (h : pureHusimi (coherent xp0) xp0 = pureHusimi (coherent xpj) xp0) :
    xpj = xp0 := by
  rw [pureHusimi_coherent, pureHusimi_coherent] at h
  have hexp_eq : Real.exp (-((xp0.1 - xp0.1) ^ 2 + (xp0.2 - xp0.2) ^ 2) / 2) =
      Real.exp (-((xp0.1 - xpj.1) ^ 2 + (xp0.2 - xpj.2) ^ 2) / 2) :=
    (div_left_inj' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp h
  have harg := Real.exp_injective hexp_eq
  have hsq0 : (xp0.1 - xpj.1) ^ 2 + (xp0.2 - xpj.2) ^ 2 = 0 := by linarith
  have hx1 : xp0.1 = xpj.1 := by nlinarith [sq_nonneg (xp0.1 - xpj.1), sq_nonneg (xp0.2 - xpj.2)]
  have hx2 : xp0.2 = xpj.2 := by nlinarith [sq_nonneg (xp0.1 - xpj.1), sq_nonneg (xp0.2 - xpj.2)]
  exact Prod.ext hx1.symm hx2.symm

private lemma wigner_abs_aestronglyMeasurable {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) :
    AEStronglyMeasurable (fun xp : PhaseSpace => |wigner weight ψ xp|) volume := by
  have hpart : ∀ n : ℕ,
      AEStronglyMeasurable (fun xp : PhaseSpace => ∑ i ∈ Finset.range n, weight i * pureWigner (ψ i) xp) volume := by
    intro n
    exact Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ =>
      (stronglyMeasurable_const.mul (pureWigner_stronglyMeasurable (ψ i) (hens.2.2.2 i))).aestronglyMeasurable
  have hlim : AEStronglyMeasurable (wigner weight ψ) volume :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hpart
      (Filter.Eventually.of_forall fun xp => (wigner_summable hens xp).hasSum.tendsto_sum_nat)
  exact continuous_abs.comp_aestronglyMeasurable hlim

private lemma wigner_integrable_and_sum_le {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ)
    (hWi : ∀ i, 0 < weight i → Integrable (fun xp : PhaseSpace => |pureWigner (ψ i) xp|) volume)
    (hw_int_sum : Summable (fun i => weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|))) :
    Integrable (fun xp : PhaseSpace => |wigner weight ψ xp|) volume ∧
      (∫ xp : PhaseSpace, |wigner weight ψ xp|) ≤
        ∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) := by
  have hterm_nn : ∀ i, 0 ≤ weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) :=
    fun i => mul_nonneg (hens.1 i) (integral_nonneg fun _ => abs_nonneg _)
  have hpt : ∀ xp : PhaseSpace,
      ENNReal.ofReal |wigner weight ψ xp| ≤
        ∑' i, ENNReal.ofReal (weight i * |pureWigner (ψ i) xp|) := by
    intro xp
    have hsum_abs : Summable (fun i => weight i * |pureWigner (ψ i) xp|) :=
      Summable.of_nonneg_of_le
        (fun i => mul_nonneg (hens.1 i) (abs_nonneg _))
        (fun i => mul_le_mul_of_nonneg_left (pureWigner_abs_le (ψ i) (hens.2.2.2 i) xp) (hens.1 i))
        (hens.2.1.mul_right _)
    have hsum_norm : Summable (fun i => ‖weight i * pureWigner (ψ i) xp‖) := by
      have heq : (fun i => ‖weight i * pureWigner (ψ i) xp‖) =
          fun i => weight i * |pureWigner (ψ i) xp| := by
        ext i
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hens.1 i)]
      rwa [heq]
    have habs : |wigner weight ψ xp| ≤ ∑' i, weight i * |pureWigner (ψ i) xp| := by
      unfold wigner
      have hnorm := norm_tsum_le_tsum_norm hsum_norm
      have heq : (fun i => ‖weight i * pureWigner (ψ i) xp‖) =
          fun i => weight i * |pureWigner (ψ i) xp| := by
        ext i
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hens.1 i)]
      rwa [Real.norm_eq_abs, heq] at hnorm
    calc
      ENNReal.ofReal |wigner weight ψ xp|
          ≤ ENNReal.ofReal (∑' i, weight i * |pureWigner (ψ i) xp|) := ENNReal.ofReal_le_ofReal habs
      _ = ∑' i, ENNReal.ofReal (weight i * |pureWigner (ψ i) xp|) :=
          ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hens.1 i) (abs_nonneg _)) hsum_abs
  have hlint_le :
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |wigner weight ψ xp|) ≤
        ENNReal.ofReal (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) := by
    calc
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |wigner weight ψ xp|)
          ≤ ∫⁻ xp : PhaseSpace, ∑' i, ENNReal.ofReal (weight i * |pureWigner (ψ i) xp|) :=
            lintegral_mono hpt
      _ = ∑' i, ∫⁻ xp : PhaseSpace, ENNReal.ofReal (weight i * |pureWigner (ψ i) xp|) := by
            refine lintegral_tsum fun i => ?_
            have hm : Measurable (fun xp : PhaseSpace => weight i * |pureWigner (ψ i) xp|) :=
              (stronglyMeasurable_const.mul
                (continuous_abs.comp_stronglyMeasurable (pureWigner_stronglyMeasurable (ψ i) (hens.2.2.2 i)))).measurable
            exact hm.ennreal_ofReal.aemeasurable
      _ = ∑' i, ENNReal.ofReal (weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) := by
            refine tsum_congr fun i => ?_
            rcases eq_or_lt_of_le (hens.1 i) with hw0 | hwpos
            · simp [← hw0]
            · rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal ((hWi i hwpos).const_mul _)
                (Filter.Eventually.of_forall fun _ => mul_nonneg (hens.1 i) (abs_nonneg _))]
      _ = ENNReal.ofReal (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) :=
            (ENNReal.ofReal_tsum_of_nonneg hterm_nn hw_int_sum).symm
  have hW_int : Integrable (fun xp : PhaseSpace => |wigner weight ψ xp|) volume := by
    refine ⟨wigner_abs_aestronglyMeasurable hens, ?_⟩
    rw [HasFiniteIntegral]
    have hfin : (∫⁻ xp : PhaseSpace, ‖|wigner weight ψ xp|‖ₑ) =
        ∫⁻ xp : PhaseSpace, ENNReal.ofReal |wigner weight ψ xp| := by
      refine lintegral_congr fun xp => ?_
      rw [Real.enorm_eq_ofReal (abs_nonneg _)]
    rw [hfin]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hW_int, ?_⟩
  have hnn_sum : 0 ≤ ∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) :=
    tsum_nonneg hterm_nn
  have h1 := ofReal_integral_eq_lintegral_ofReal hW_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hnn_sum).mp hlint_le

private lemma weighted_sqrt_integral_of_all_coherent {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (husimi weight ψ xp)) volume)
    (hMi_val : ∀ k, 0 < weight k →
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ k) xp)) = 2 * Real.sqrt (2 * Real.pi)) :
    Integrable (fun xp : PhaseSpace => ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) volume ∧
      (∫ xp : PhaseSpace, ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) = 2 * Real.sqrt (2 * Real.pi) := by
  have hsum_int : Integrable (fun xp : PhaseSpace => ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) volume := by
    refine hQ.mono' (weighted_sqrt_husimi_continuous hens).aestronglyMeasurable
      (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _))]
    exact weighted_sqrt_le_sqrt_husimi hens xp
  refine ⟨hsum_int, ?_⟩
  have hl1 : ENNReal.ofReal (∫ xp : PhaseSpace, ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) =
      ∫⁻ xp : PhaseSpace, ∑' k, ENNReal.ofReal (weight k * Real.sqrt (pureHusimi (ψ k) xp)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int
      (Filter.Eventually.of_forall fun xp => tsum_nonneg fun k => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _))]
    refine lintegral_congr fun xp => ?_
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _))
      (weighted_sqrt_husimi_summable hens xp)
  have hl2 : (∫⁻ xp : PhaseSpace, ∑' k, ENNReal.ofReal (weight k * Real.sqrt (pureHusimi (ψ k) xp))) =
      ∑' k, ∫⁻ xp : PhaseSpace, ENNReal.ofReal (weight k * Real.sqrt (pureHusimi (ψ k) xp)) := by
    refine lintegral_tsum fun k => ?_
    have hm : Measurable (fun xp : PhaseSpace => weight k * Real.sqrt (pureHusimi (ψ k) xp)) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (pureHusimi_continuous (ψ k) (hens.2.2.2 k)))).measurable
    exact hm.ennreal_ofReal.aemeasurable
  have hl3 : (∑' k, ∫⁻ xp : PhaseSpace, ENNReal.ofReal (weight k * Real.sqrt (pureHusimi (ψ k) xp))) =
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi)) := by
    have hterm_eq : ∀ k,
        (∫⁻ xp : PhaseSpace, ENNReal.ofReal (weight k * Real.sqrt (pureHusimi (ψ k) xp))) =
          ENNReal.ofReal (weight k * (2 * Real.sqrt (2 * Real.pi))) := by
      intro k
      rcases eq_or_lt_of_le (hens.1 k) with hk0 | hkpos
      · simp [← hk0]
      · rw [← ofReal_integral_eq_lintegral_ofReal
            ((pureHusimi_sqrt_integrable_of_pos hens hQ hkpos).const_mul (weight k))
            (Filter.Eventually.of_forall fun _ => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _)),
          integral_const_mul, hMi_val k hkpos]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hens.1 k) (by positivity))
      (hens.2.1.mul_right _), tsum_mul_right, hens.2.2.1, one_mul]
  have hof : ENNReal.ofReal (∫ xp : PhaseSpace, ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) =
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi)) :=
    hl1.trans (hl2.trans hl3)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ =>
    tsum_nonneg fun k => mul_nonneg (hens.1 k) (Real.sqrt_nonneg _)) (by positivity)).mp hof

private lemma all_coherent_same_center {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (husimi weight ψ xp)) volume)
    (hchain2 : (∑' i, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) =
      (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2)
    (hcoh_each : ∀ i, 0 < weight i →
      ∃ (xp : PhaseSpace) (phase : ℂ), Complex.normSq phase = 1 ∧
        ψ i =ᵐ[volume] (fun t => phase * coherent xp t)) :
    IsCoherentDensity weight ψ := by
  have hexists_pos : ∃ i0, 0 < weight i0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i, weight i = 0 := fun i => le_antisymm (hnone i) (hens.1 i)
    have hsum0 : (∑' i, weight i) = 0 := by simp [hzero]
    linarith [hens.2.2.1]
  rcases hexists_pos with ⟨i0, hi0⟩
  rcases hcoh_each i0 hi0 with ⟨xp0, phase0, hph0, hae0⟩
  have hMi_val : ∀ k, 0 < weight k →
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ k) xp)) = 2 * Real.sqrt (2 * Real.pi) := by
    intro k hk
    rcases hcoh_each k hk with ⟨xpk, phasek, hphk, haek⟩
    have hq : pureHusimi (ψ k) = pureHusimi (coherent xpk) := by
      ext xp
      exact pureHusimi_congr_phase_ae hphk haek xp
    rw [hq]
    exact (pureHusimi_coherent_sqrt_integral xpk).2
  have hM_val : (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) = 2 * Real.sqrt (2 * Real.pi) := by
    have hsum8 : (∑' k, weight k * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ k) xp)) ^ 2) = 8 * Real.pi := by
      have hterm8 : ∀ k, weight k * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ k) xp)) ^ 2 =
          weight k * (8 * Real.pi) := by
        intro k
        rcases eq_or_lt_of_le (hens.1 k) with hk0 | hkpos
        · simp [← hk0]
        · rw [hMi_val k hkpos, mul_pow, Real.sq_sqrt (by positivity)]
          ring
      simp_rw [hterm8, tsum_mul_right, hens.2.2.1, one_mul]
    rw [hsum8] at hchain2
    have hM_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp) :=
      integral_nonneg fun _ => Real.sqrt_nonneg _
    have hsq_eq : (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2 = (2 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [← hchain2, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hpos_r : 0 ≤ 2 * Real.sqrt (2 * Real.pi) := by positivity
    nlinarith
  rcases weighted_sqrt_integral_of_all_coherent hens hQ hMi_val with ⟨hsum_int, hsum_integral_eq⟩
  have hgap_int :
      (∫ xp : PhaseSpace,
        (Real.sqrt (husimi weight ψ xp) - ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp))) = 0 := by
    rw [integral_sub hQ hsum_int, hM_val, hsum_integral_eq, sub_self]
  have hgap_cont : Continuous (fun xp : PhaseSpace =>
      Real.sqrt (husimi weight ψ xp) - ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) :=
    (Real.continuous_sqrt.comp (husimi_continuous hens)).sub (weighted_sqrt_husimi_continuous hens)
  have hgap_nn : ∀ xp : PhaseSpace,
      0 ≤ Real.sqrt (husimi weight ψ xp) - ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp) :=
    fun xp => sub_nonneg.mpr (weighted_sqrt_le_sqrt_husimi hens xp)
  have hae_zero :
      (fun xp : PhaseSpace =>
        Real.sqrt (husimi weight ψ xp) - ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hgap_nn (hQ.sub hsum_int)).mp hgap_int
  have hall_zero :
      (fun xp : PhaseSpace =>
        Real.sqrt (husimi weight ψ xp) - ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp)) = 0 :=
    (Continuous.ae_eq_iff_eq volume hgap_cont continuous_const).mp hae_zero
  have hzero_at_xp0 : Real.sqrt (husimi weight ψ xp0) = ∑' k, weight k * Real.sqrt (pureHusimi (ψ k) xp0) := by
    have h0 := congrFun hall_zero xp0
    simp only [Pi.zero_apply] at h0
    linarith
  refine ⟨xp0, fun j hj => ?_⟩
  rcases hcoh_each j hj with ⟨xpj, phasej, hphj, haej⟩
  suffices hxp_eq : xpj = xp0 by
    subst hxp_eq
    exact ⟨phasej, hphj, haej⟩
  by_contra hxp_ne
  have hne_idx : i0 ≠ j := by
    intro heq_idx
    subst heq_idx
    have hq_eq : pureHusimi (coherent xp0) xp0 = pureHusimi (coherent xpj) xp0 := by
      rw [← pureHusimi_congr_phase_ae hph0 hae0, pureHusimi_congr_phase_ae hphj haej]
    exact hxp_ne (coherent_husimi_injective hq_eq)
  have hdiff_at_xp0 : pureHusimi (ψ i0) xp0 ≠ pureHusimi (ψ j) xp0 := by
    rw [pureHusimi_congr_phase_ae hph0 hae0, pureHusimi_congr_phase_ae hphj haej]
    intro h
    exact hxp_ne (coherent_husimi_injective h)
  have hstrict := weighted_sqrt_strict_of_pair hens hne_idx hi0 hj xp0 hdiff_at_xp0
  linarith

private lemma coherent_density_gives_equality {weight : ℕ → ℝ} {ψ : ℕ → Wavefunction}
    (hens : IsDensityEnsemble weight ψ) (hcoh_dens : IsCoherentDensity weight ψ) :
    (∫ xp : PhaseSpace, |wigner weight ψ xp|) =
      ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) := by
  rcases hcoh_dens with ⟨xp0, hcoh⟩
  have hw_eq : wigner weight ψ = pureWigner (coherent xp0) := by
    ext xp
    unfold wigner
    have hterm : ∀ i, weight i * pureWigner (ψ i) xp = weight i * pureWigner (coherent xp0) xp := by
      intro i
      rcases eq_or_lt_of_le (hens.1 i) with hw0 | hwpos
      · simp [← hw0]
      · rcases hcoh i hwpos with ⟨phase, hph, hae⟩
        rw [pureWigner_congr_phase_ae hph hae xp]
    simp_rw [hterm, tsum_mul_right, hens.2.2.1, one_mul]
  have hq_eq : husimi weight ψ = pureHusimi (coherent xp0) := by
    ext xp
    unfold husimi
    have hterm : ∀ i, weight i * pureHusimi (ψ i) xp = weight i * pureHusimi (coherent xp0) xp := by
      intro i
      rcases eq_or_lt_of_le (hens.1 i) with hw0 | hwpos
      · simp [← hw0]
      · rcases hcoh i hwpos with ⟨phase, hph, hae⟩
        rw [pureHusimi_congr_phase_ae hph hae xp]
    simp_rw [hterm, tsum_mul_right, hens.2.2.1, one_mul]
  rw [hw_eq, hq_eq, (pureWigner_coherent_integral xp0).2, (pureHusimi_coherent_sqrt_integral xp0).2]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

def H1 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    Integrable (fun xp : PhaseSpace => |pureWigner ψ xp|) volume

def H2 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    (∫ xp : PhaseSpace, |pureWigner ψ xp|) ≤
      ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) ^ 2) / (8 * Real.pi)

def H3 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    (∫ xp : PhaseSpace, |pureWigner ψ xp|) =
      ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) ^ 2) / (8 * Real.pi) →
    ∃ (xp : PhaseSpace) (phase : ℂ), Complex.normSq phase = 1 ∧
      ψ =ᵐ[volume] (fun t => phase * coherent xp t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005.main := by
  intro hH1 hH2 hH3 weight ψ hens hQ
  have hconc_sum : Summable (fun i => weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) :=
    summable_of_sum_le
      (fun i => mul_nonneg (hens.1 i) (sq_nonneg _))
      (fun F => concavity_finset hens hQ F)
  have hconc_le :
      (∑' i, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) ≤
        (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2 :=
    hconc_sum.tsum_le_of_sum_le (fun F => concavity_finset hens hQ F)
  have hterm_le : ∀ i,
      weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) ≤
        weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) := by
    intro i
    rcases eq_or_lt_of_le (hens.1 i) with hw0 | hwpos
    · simp [← hw0]
    · have hQi := pureHusimi_sqrt_integrable_of_pos hens hQ hwpos
      have h2 := hH2 (ψ i) (hens.2.2.2 i) hQi
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (hens.1 i)
  have hterm_nn : ∀ i, 0 ≤ weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) :=
    fun i => mul_nonneg (hens.1 i) (integral_nonneg fun _ => abs_nonneg _)
  have hw_int_sum : Summable (fun i => weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le (hconc_sum.div_const (8 * Real.pi))
  have hw_sum_le :
      (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) ≤
        ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) := by
    calc
      (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|))
          ≤ ∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) :=
            hw_int_sum.tsum_le_tsum hterm_le (hconc_sum.div_const (8 * Real.pi))
      _ = (∑' i, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) :=
            tsum_div_const
      _ ≤ ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hconc_le (by positivity)
  have hWi : ∀ i, 0 < weight i → Integrable (fun xp : PhaseSpace => |pureWigner (ψ i) xp|) volume :=
    fun i hi => hH1 (ψ i) (hens.2.2.2 i) (pureHusimi_sqrt_integrable_of_pos hens hQ hi)
  rcases wigner_integrable_and_sum_le hens hWi hw_int_sum with ⟨hW_int, hW_le_sum⟩
  refine ⟨hW_int, hW_le_sum.trans hw_sum_le, ?_⟩
  constructor
  · intro heq
    have hchain1 :
        (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) =
          ∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) := by
      have h1 : (∑' i, weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|)) ≤
          ∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) :=
        hw_int_sum.tsum_le_tsum hterm_le (hconc_sum.div_const (8 * Real.pi))
      have h2 : (∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi)) ≤
          ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) := by
        rw [tsum_div_const]
        exact div_le_div_of_nonneg_right hconc_le (by positivity)
      linarith
    have hchain2 :
        (∑' i, weight i * (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) =
          (∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2 := by
      have h2 : (∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi)) =
          ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) := by
        have hle2 : (∑' i, weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi)) ≤
            ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi) := by
          rw [tsum_div_const]
          exact div_le_div_of_nonneg_right hconc_le (by positivity)
        linarith
      rw [tsum_div_const] at h2
      exact (div_left_inj' (by positivity : (8 * Real.pi : ℝ) ≠ 0)).mp h2
    have hcoh_each : ∀ i, 0 < weight i →
        ∃ (xp : PhaseSpace) (phase : ℂ), Complex.normSq phase = 1 ∧
          ψ i =ᵐ[volume] (fun t => phase * coherent xp t) := by
      intro i hi
      have hterm_eq : (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) =
          ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) := by
        by_contra hne
        have hlt : weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) <
            weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) := by
          have hneq_i : weight i * (∫ xp : PhaseSpace, |pureWigner (ψ i) xp|) ≠
              weight i * ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi (ψ i) xp)) ^ 2) / (8 * Real.pi) := by
            intro h
            rw [mul_div_assoc] at h
            exact hne (mul_left_cancel₀ hi.ne' h)
          exact lt_of_le_of_ne (hterm_le i) hneq_i
        have hstrict := hw_int_sum.tsum_lt_tsum hterm_le hlt (hconc_sum.div_const (8 * Real.pi))
        linarith
      exact hH3 (ψ i) (hens.2.2.2 i) (pureHusimi_sqrt_integrable_of_pos hens hQ hi) hterm_eq
    exact all_coherent_same_center hens hQ hchain2 hcoh_each
  · exact coherent_density_gives_equality hens

end OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1
