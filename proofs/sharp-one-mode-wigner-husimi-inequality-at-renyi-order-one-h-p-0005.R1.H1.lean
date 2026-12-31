import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Measure

-- Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H1
-- Proves Gagatsos Proposition 2 (arXiv:2611.30969): pure-state Wigner L1 integrability from Husimi L^(1/2) integrability.
-- Credit: @knewberg

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

private lemma h1_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma h1_coherent_normSq (xp : PhaseSpace) (t : ℝ) :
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
  rw [h1, h2, mul_one, ← sq, h1_rpow_neg_quarter_sq]

private lemma h1_coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma h1_isWavefunction_add_left {ψ : Wavefunction} (hψ : IsWavefunction ψ) (a : ℝ) :
    IsWavefunction (fun y : ℝ => ψ (a + y)) := by
  have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a
  refine ⟨hψ.1.comp_measurePreserving hmp, ?_⟩
  simpa [integral_add_left_eq_self (fun t => Complex.normSq (ψ t)) a] using hψ.2

private lemma h1_isWavefunction_sub_left {ψ : Wavefunction} (hψ : IsWavefunction ψ) (a : ℝ) :
    IsWavefunction (fun y : ℝ => ψ (a - y)) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) a
  refine ⟨hψ.1.comp_measurePreserving hmp, ?_⟩
  have h1 : (∫ y : ℝ, Complex.normSq (ψ (a - y))) = ∫ t : ℝ, Complex.normSq (ψ t) := by
    have hsub : (fun y : ℝ => Complex.normSq (ψ (a - y))) =
        fun y : ℝ => Complex.normSq (ψ (a + -y)) := by
      ext y; rw [sub_eq_add_neg]
    rw [hsub, integral_neg_eq_self (fun y : ℝ => Complex.normSq (ψ (a + y))),
      integral_add_left_eq_self (fun t => Complex.normSq (ψ t)) a]
  rw [h1]
  exact hψ.2

private lemma h1_pureHusimi_continuous (ψ : Wavefunction) (hψ : IsWavefunction ψ) :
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
          (h1_coherent_continuous xp).aestronglyMeasurable).mul hψ.1.aestronglyMeasurable
    · refine hnhds.mono fun xp hxp => Filter.Eventually.of_forall fun t => ?_
      simp only [norm_mul, Complex.norm_conj]
      have hsq : ‖coherent xp t‖ ^ 2 ≤
          (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, h1_coherent_normSq, mul_assoc, ← Real.exp_add]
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

private lemma h1_pureWigner_stronglyMeasurable (ψ : Wavefunction) (hψ : IsWavefunction ψ) :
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
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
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
  exact (continuous_id.div_const Real.pi).comp_stronglyMeasurable
    (Complex.continuous_re.comp_stronglyMeasurable hF.integral_prod_right')

private lemma h1_lintegral_add_sub_eq {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    (∫⁻ x : ℝ, ∫⁻ u : ℝ, F (x + u, x - u)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (a, b) := by
  have hstep1 : ∀ x : ℝ,
      (∫⁻ u : ℝ, F (x + u, x - u)) = ∫⁻ a : ℝ, F (a, 2 * x - a) := by
    intro x
    have heq : (fun u : ℝ => F (x + u, x - u)) = fun u : ℝ => F (x + u, 2 * x - (x + u)) := by
      ext u
      congr 2
      ring
    rw [heq]
    exact lintegral_add_left_eq_self (fun a => F (a, 2 * x - a)) x
  simp_rw [hstep1]
  have hm1 : AEMeasurable (Function.uncurry fun x a : ℝ => F (a, 2 * x - a)) (volume.prod volume) :=
    (hF.comp (measurable_snd.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd))).aemeasurable
  rw [lintegral_lintegral_swap hm1]
  have hstep2 : ∀ a : ℝ,
      (∫⁻ x : ℝ, F (a, 2 * x - a)) = ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ b : ℝ, F (a, b) := by
    intro a
    have hm_sub : Measurable (fun y : ℝ => F (a, y - a)) :=
      hF.comp (measurable_const.prodMk (measurable_id.sub measurable_const))
    have hmap : (∫⁻ x : ℝ, F (a, 2 * x - a)) =
        ∫⁻ y : ℝ, F (a, y - a) ∂(Measure.map (2 * ·) volume) :=
      (lintegral_map hm_sub (measurable_const_mul 2)).symm
    rw [hmap, Real.map_volume_mul_left two_ne_zero, lintegral_smul_measure, smul_eq_mul,
      lintegral_sub_right_eq_self (fun b => F (a, b)) a]
  simp_rw [hstep2]
  rw [lintegral_const_mul _ (hF.lintegral_prod_right')]

private lemma h1_lintegral_husimi_double (ψ : Wavefunction) (hψ : IsWavefunction ψ) :
    (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) =
      ENNReal.ofReal (1 / 4 : ℝ) *
        (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi ψ xp))) ^ 2 := by
  let q : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.sqrt (pureHusimi ψ z))
  have hq_meas : Measurable q :=
    (Real.continuous_sqrt.comp (h1_pureHusimi_continuous ψ hψ)).measurable.ennreal_ofReal
  have hprod_eq : ∀ xp uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) =
      q (xp.1 + uv.1, xp.2 + uv.2) * q (xp.1 - uv.1, xp.2 - uv.2) := by
    intro xp uv
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  simp_rw [hprod_eq]
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      q (xp.1 + uv.1, xp.2 + uv.2) * q (xp.1 - uv.1, xp.2 - uv.2)) := by
    have h4 : Measurable (fun z : PhaseSpace × PhaseSpace =>
        q (z.1.1 + z.2.1, z.1.2 + z.2.2) * q (z.1.1 - z.2.1, z.1.2 - z.2.2)) := by
      have m1 := hq_meas.comp (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
      have m2 := hq_meas.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
      exact m1.mul m2
    exact h4.lintegral_prod_right'
  change (∫⁻ xp : ℝ × ℝ, (∫⁻ uv : PhaseSpace,
      q (xp.1 + uv.1, xp.2 + uv.2) * q (xp.1 - uv.1, xp.2 - uv.2)) ∂(volume.prod volume)) = _
  rw [lintegral_prod _ houter_meas.aemeasurable]
  have hinner_prod : ∀ x p : ℝ,
      (∫⁻ uv : PhaseSpace, q (x + uv.1, p + uv.2) * q (x - uv.1, p - uv.2)) =
      ∫⁻ u : ℝ, ∫⁻ v : ℝ, q (x + u, p + v) * q (x - u, p - v) := by
    intro x p
    have hm : Measurable (fun uv : ℝ × ℝ => q (x + uv.1, p + uv.2) * q (x - uv.1, p - uv.2)) :=
      (hq_meas.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))).mul
        (hq_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
    exact lintegral_prod _ hm.aemeasurable
  simp_rw [hinner_prod]
  have hswap_pu : ∀ x : ℝ,
      (∫⁻ p : ℝ, ∫⁻ u : ℝ, ∫⁻ v : ℝ, q (x + u, p + v) * q (x - u, p - v)) =
      ∫⁻ u : ℝ, ∫⁻ p : ℝ, ∫⁻ v : ℝ, q (x + u, p + v) * q (x - u, p - v) := by
    intro x
    have hm : Measurable (fun pu : ℝ × ℝ => ∫⁻ v : ℝ, q (x + pu.2, pu.1 + v) * q (x - pu.2, pu.1 - v)) := by
      have hm3 : Measurable (fun puv : (ℝ × ℝ) × ℝ =>
          q (x + puv.1.2, puv.1.1 + puv.2) * q (x - puv.1.2, puv.1.1 - puv.2)) :=
        (hq_meas.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).add measurable_snd))).mul
        (hq_meas.comp ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd)))
      exact hm3.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [hswap_pu]
  have hpv_eq : ∀ x u : ℝ,
      (∫⁻ p : ℝ, ∫⁻ v : ℝ, q (x + u, p + v) * q (x - u, p - v)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q (x + u, c)) * (∫⁻ d : ℝ, q (x - u, d))) := by
    intro x u
    have hm : Measurable (fun cd : ℝ × ℝ => q (x + u, cd.1) * q (x - u, cd.2)) :=
      (hq_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hq_meas.comp (measurable_const.prodMk measurable_snd))
    rw [h1_lintegral_add_sub_eq hm]
    congr 1
    have hmul_inner : ∀ c : ℝ,
        (∫⁻ d : ℝ, q (x + u, c) * q (x - u, d)) = q (x + u, c) * ∫⁻ d : ℝ, q (x - u, d) :=
      fun c => lintegral_const_mul _ (hq_meas.comp (measurable_const.prodMk measurable_id))
    simp_rw [hmul_inner]
    exact lintegral_mul_const _ (hq_meas.comp (measurable_const.prodMk measurable_id))
  simp_rw [hpv_eq]
  have hpull1 : ∀ x : ℝ,
      (∫⁻ u : ℝ, ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q (x + u, c)) * (∫⁻ d : ℝ, q (x - u, d)))) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ u : ℝ, (∫⁻ c : ℝ, q (x + u, c)) * (∫⁻ d : ℝ, q (x - u, d)) := by
    intro x
    have hm_int : Measurable (fun a : ℝ => ∫⁻ c : ℝ, q (a, c)) := hq_meas.lintegral_prod_right'
    exact lintegral_const_mul _ ((hm_int.comp (measurable_const.add measurable_id)).mul
      (hm_int.comp (measurable_const.sub measurable_id)))
  simp_rw [hpull1]
  have hm_int : Measurable (fun a : ℝ => ∫⁻ c : ℝ, q (a, c)) := hq_meas.lintegral_prod_right'
  have hm_xu : Measurable (fun x : ℝ => ∫⁻ u : ℝ, (∫⁻ c : ℝ, q (x + u, c)) * (∫⁻ d : ℝ, q (x - u, d))) := by
    have hm2 : Measurable (fun xu : ℝ × ℝ => (∫⁻ c : ℝ, q (xu.1 + xu.2, c)) * (∫⁻ d : ℝ, q (xu.1 - xu.2, d))) :=
      (hm_int.comp (measurable_fst.add measurable_snd)).mul (hm_int.comp (measurable_fst.sub measurable_snd))
    exact hm2.lintegral_prod_right'
  rw [lintegral_const_mul _ hm_xu]
  have hm_ab : Measurable (fun ab : ℝ × ℝ => (∫⁻ c : ℝ, q (ab.1, c)) * (∫⁻ d : ℝ, q (ab.2, d))) :=
    (hm_int.comp measurable_fst).mul (hm_int.comp measurable_snd)
  rw [h1_lintegral_add_sub_eq hm_ab]
  have hfactor_ab : (∫⁻ a : ℝ, ∫⁻ b : ℝ, (∫⁻ c : ℝ, q (a, c)) * (∫⁻ d : ℝ, q (b, d))) =
      (∫⁻ xp : PhaseSpace, q xp) ^ 2 := by
    have h1 : ∀ a : ℝ, (∫⁻ b : ℝ, (∫⁻ c : ℝ, q (a, c)) * (∫⁻ d : ℝ, q (b, d))) =
        (∫⁻ c : ℝ, q (a, c)) * ∫⁻ b : ℝ, ∫⁻ d : ℝ, q (b, d) :=
      fun a => lintegral_const_mul _ hm_int
    simp_rw [h1]
    rw [lintegral_mul_const _ hm_int, sq]
    have hq_prod : (∫⁻ xp : PhaseSpace, q xp) = ∫⁻ a : ℝ, ∫⁻ c : ℝ, q (a, c) :=
      lintegral_prod q hq_meas.aemeasurable
    rw [hq_prod]
  rw [hfactor_ab, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  norm_num

private noncomputable def shiftWigner (ψ : Wavefunction) (xp : PhaseSpace) (s : ℝ) : ℂ :=
  (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ)) *
    ∫ y : ℝ, conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))

private lemma shiftWigner_zero_re_div_pi (ψ : Wavefunction) (xp : PhaseSpace) :
    (shiftWigner ψ xp 0).re / Real.pi = pureWigner ψ xp := by
  unfold shiftWigner pureWigner
  simp

private lemma norm_shiftWigner_le (ψ : Wavefunction) (hψ : IsWavefunction ψ)
    (xp : PhaseSpace) (s : ℝ) :
    ‖shiftWigner ψ xp s‖ ≤ Real.exp (-(s ^ 2) / 4) := by
  unfold shiftWigner
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hph : ‖Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hph, mul_one]
  have hadd : IsWavefunction (fun y : ℝ => ψ (xp.1 + y + s)) := by
    have h := h1_isWavefunction_add_left hψ (xp.1 + s)
    have heq : (fun y : ℝ => ψ (xp.1 + s + y)) = (fun y : ℝ => ψ (xp.1 + y + s)) := by
      ext y; congr 1; ring
    rwa [heq] at h
  have hsub := h1_isWavefunction_sub_left hψ xp.1
  have hf2 : Integrable (fun y : ℝ => ‖ψ (xp.1 + y + s)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.1.aestronglyMeasurable).1 hadd.1
  have hg2 : Integrable (fun y : ℝ => ‖ψ (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.1.aestronglyMeasurable).1 hsub.1
  have hdom : Integrable (fun y : ℝ => (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2) volume :=
    (hf2.add hg2).div_const 2
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.1.aestronglyMeasurable).mul
      hsub.1.aestronglyMeasurable).mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
  have hbd : ∀ y : ℝ,
      ‖conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
        (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 := by
    intro y
    simp only [norm_mul, Complex.norm_conj]
    have hp : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hp, mul_one]
    nlinarith [sq_nonneg (‖ψ (xp.1 + y + s)‖ - ‖ψ (xp.1 - y)‖)]
  have hint : Integrable
      (fun y : ℝ => conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    hdom.mono' hmeas (Filter.Eventually.of_forall hbd)
  have hle1 : ‖∫ y : ℝ, conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤ 1 := by
    calc
      ‖∫ y : ℝ, conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖
          ≤ ∫ y : ℝ, ‖conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 :=
        integral_mono hint.norm hdom hbd
      _ = ((∫ y : ℝ, ‖ψ (xp.1 + y + s)‖ ^ 2) + (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2)) / 2 := by
        rw [integral_div, integral_add hf2 hg2]
      _ = 1 := by
        have h1 : (∫ y : ℝ, ‖ψ (xp.1 + y + s)‖ ^ 2) = 1 := by
          simpa [Complex.normSq_eq_norm_sq] using hadd.2
        have h2 : (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2) = 1 := by
          simpa [Complex.normSq_eq_norm_sq] using hsub.2
        rw [h1, h2]
        norm_num
  have hexp_pos : 0 ≤ Real.exp (-(s ^ 2) / 4) := (Real.exp_pos _).le
  nlinarith

private lemma continuous_l2_shift_integral {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hg1 : (∫ y : ℝ, ‖g y‖ ^ 2) = 1) :
    Continuous (fun s : ℝ => ∫ y : ℝ, f (y + s) * g y) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  set t : ℝ := ε / 3
  have ht : 0 < t := by positivity
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  rcases hf_r.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos ht) with
    ⟨f0, hf0_supp, hf0_err, hf0_cont, hf0_mem⟩
  have hf0_mem2 : MemLp f0 2 volume := by simpa using hf0_mem
  have hg2 : Integrable (fun y : ℝ => ‖g y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hdiff_bound : ∀ s : ℝ,
      ‖(∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)‖ ≤ t := by
    intro s
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) s
    have hfs : MemLp (fun y : ℝ => f (y + s)) 2 volume := hf.comp_measurePreserving hmp
    have hf0s : MemLp (fun y : ℝ => f0 (y + s)) 2 volume := hf0_mem2.comp_measurePreserving hmp
    have hfs2 : Integrable (fun y : ℝ => ‖f (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hfs.aestronglyMeasurable).1 hfs
    have hf0s2 : Integrable (fun y : ℝ => ‖f0 (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf0s.aestronglyMeasurable).1 hf0s
    have hint_fg : Integrable (fun y : ℝ => f (y + s) * g y) volume := by
      refine ((hfs2.add hg2).div_const 2).mono'
        (hfs.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [Pi.add_apply]
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f (y + s)‖ - ‖g y‖)]
    have hint_f0g : Integrable (fun y : ℝ => f0 (y + s) * g y) volume := by
      refine ((hf0s2.add hg2).div_const 2).mono'
        (hf0s.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [Pi.add_apply]
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f0 (y + s)‖ - ‖g y‖)]
    have hsub_mem : MemLp (fun y : ℝ => f (y + s) - f0 (y + s)) 2 volume := hfs.sub hf0s
    have hsub2 : Integrable (fun y : ℝ => ‖f (y + s) - f0 (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).1 hsub_mem
    have hdom : Integrable (fun y : ℝ => (‖f (y + s) - f0 (y + s)‖ ^ 2 / t + t * ‖g y‖ ^ 2) / 2) volume :=
      ((hsub2.div_const t).add (hg2.const_mul t)).div_const 2
    have hbd : ∀ y : ℝ,
        ‖(f (y + s) - f0 (y + s)) * g y‖ ≤ (‖f (y + s) - f0 (y + s)‖ ^ 2 / t + t * ‖g y‖ ^ 2) / 2 := by
      intro y
      rw [norm_mul]
      have hsq : 0 ≤ (‖f (y + s) - f0 (y + s)‖ - t * ‖g y‖) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) ≤
          ‖f (y + s) - f0 (y + s)‖ ^ 2 + t ^ 2 * ‖g y‖ ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * t)
      have hl : 2 * t * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) / (2 * t) =
          ‖f (y + s) - f0 (y + s)‖ * ‖g y‖ := by field_simp
      have hr : (‖f (y + s) - f0 (y + s)‖ ^ 2 + t ^ 2 * ‖g y‖ ^ 2) / (2 * t) =
          (‖f (y + s) - f0 (y + s)‖ ^ 2 / t + t * ‖g y‖ ^ 2) / 2 := by field_simp
      linarith
    have hsub_int_eq : (∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y) =
        ∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y := by
      rw [← integral_sub hint_fg hint_f0g]
      congr 1; ext y; ring
    rw [hsub_int_eq]
    have hsub_err : (∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) ≤ t ^ 2 := by
      rw [integral_add_right_eq_self (fun y : ℝ => ‖f y - f0 y‖ ^ 2) s]
      simpa [Real.rpow_two] using hf0_err
    calc
      ‖∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y‖
          ≤ ∫ y : ℝ, ‖(f (y + s) - f0 (y + s)) * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖f (y + s) - f0 (y + s)‖ ^ 2 / t + t * ‖g y‖ ^ 2) / 2 :=
        integral_mono (hint_fg.sub hint_f0g |>.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring)).norm hdom hbd
      _ = ((∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) / t + t * (∫ y : ℝ, ‖g y‖ ^ 2)) / 2 := by
        rw [integral_div, integral_add (hsub2.div_const t) (hg2.const_mul t), integral_div, integral_const_mul]
      _ ≤ (t ^ 2 / t + t * 1) / 2 := by
        rw [hg1]
        gcongr
      _ = t := by field_simp; ring
  have hf0_cont_int : ContinuousAt (fun s : ℝ => ∫ y : ℝ, f0 (y + s) * g y) s0 := by
    rcases hf0_supp.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    rcases hf0_cont.bounded_above_of_compact_support hf0_supp with ⟨M, hM⟩
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (f0 0)) (hM 0)
    set K : Set ℝ := Set.Icc (-(|R| + |s0| + 1)) (|R| + |s0| + 1)
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have hdom_K : Integrable (K.indicator fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) volume := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
        integrableOn_const (by simp [K])
      have h2 : IntegrableOn (fun y : ℝ => ‖g y‖ ^ 2) K volume := hg2.integrableOn
      have h3 : IntegrableOn (fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) K volume :=
        ((h1.add h2).div_const 2).const_mul M
      exact (integrable_indicator_iff hK_meas).2 h3
    have hnhds : ∀ᶠ s : ℝ in nhds s0, |s - s0| < 1 := by
      have hopen : IsOpen {s : ℝ | |s - s0| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated (bound := K.indicator fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) ?_ ?_ hdom_K ?_
    · exact Filter.Eventually.of_forall fun s =>
        (hf0_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · refine hnhds.mono fun s hs => Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y + s ∈ tsupport f0
      · have hyR : |y + s| ≤ |R| := by
          have hmem := hR hy
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
          exact hmem.trans (le_abs_self R)
        have hyK : y ∈ K := by
          have hys : |y| ≤ |R| + |s0| + 1 := by
            have htri1 : |y| = |(y + s) - s| := by congr 1; ring
            have htri2 : |s| = |(s - s0) + s0| := by congr 1; ring
            have h1 : |y| ≤ |y + s| + |s| := by
              rw [htri1]; exact abs_sub _ _
            have h2 : |s| ≤ |s - s0| + |s0| := by
              rw [htri2]; exact abs_add_le _ _
            linarith
          exact abs_le.mp hys
        rw [Set.indicator_of_mem hyK, norm_mul]
        have hgy : ‖g y‖ ≤ (1 + ‖g y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖g y‖ - 1)]
        exact mul_le_mul (hM (y + s)) hgy (norm_nonneg _) hM0
      · have hf0z : f0 (y + s) = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [hf0z, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun z _ => mul_nonneg hM0 (by positivity)) y
    · exact Filter.Eventually.of_forall fun y =>
        ((hf0_cont.comp (continuous_const.add continuous_id)).mul continuous_const).continuousAt
  rcases Metric.continuousAt_iff.mp hf0_cont_int t ht with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have h1 := hdiff_bound s
  have h2 := hdiff_bound s0
  have h3 : ‖(∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)‖ < t := by
    simpa [dist_eq_norm] using hδ_prop hs
  have htri :
      (∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f (y + s0) * g y) =
      ((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)) +
      ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)) -
      ((∫ y : ℝ, f (y + s0) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)) := by ring
  rw [htri]
  have hb := norm_sub_le
    (((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)) +
      ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)))
    ((∫ y : ℝ, f (y + s0) * g y) - (∫ y : ℝ, f0 (y + s0) * g y))
  have hb2 := norm_add_le
    ((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y))
    ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y))
  have h3t : 3 * t = ε := by dsimp only [t]; ring
  linarith

private lemma shiftWigner_continuous (ψ : Wavefunction) (hψ : IsWavefunction ψ) (xp : PhaseSpace) :
    Continuous (shiftWigner ψ xp) := by
  unfold shiftWigner
  have hpre : Continuous (fun s : ℝ => (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))) := by
    fun_prop
  have hf : MemLp (fun y : ℝ => conj (ψ (xp.1 + y))) 2 volume := by
    have hadd := (h1_isWavefunction_add_left hψ xp.1).1
    have h2 : Integrable (fun y : ℝ => ‖conj (ψ (xp.1 + y))‖ ^ 2) volume := by
      simp only [Complex.norm_conj]
      exact (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
    exact (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable)).2 h2
  have hg : MemLp (fun y : ℝ => ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) 2 volume := by
    have hsub := (h1_isWavefunction_sub_left hψ xp.1).1
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ => ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
      hsub.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
    have h2 : Integrable (fun y : ℝ => ‖ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) volume := by
      have heq : (fun y : ℝ => ‖ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) =
          fun y : ℝ => ‖ψ (xp.1 - y)‖ ^ 2 := by
        ext y
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq]
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 h2
  have hg1 : (∫ y : ℝ, ‖ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) = 1 := by
    have heq : (fun y : ℝ => ‖ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) =
        fun y : ℝ => Complex.normSq (ψ (xp.1 - y)) := by
      ext y
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.normSq_eq_norm_sq]
    rw [heq]
    exact (h1_isWavefunction_sub_left hψ xp.1).2
  have hint_cont : Continuous (fun s : ℝ =>
      ∫ y : ℝ, conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    have h := continuous_l2_shift_integral hf hg hg1
    have heq : (fun s : ℝ => ∫ y : ℝ, conj (ψ (xp.1 + (y + s))) *
        (ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)))) =
        fun s : ℝ => ∫ y : ℝ, conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by
      ext s
      congr 1; ext y
      rw [add_assoc]
      ring
    rwa [heq] at h
  exact hpre.mul hint_cont

private lemma shiftWigner_integrable (ψ : Wavefunction) (hψ : IsWavefunction ψ) (xp : PhaseSpace) :
    Integrable (shiftWigner ψ xp) volume := by
  have hdom : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hdom.mono' (shiftWigner_continuous ψ hψ xp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have h := norm_shiftWigner_le ψ hψ xp s
  have heq : -(s ^ 2) / 4 = -(1 / 4 : ℝ) * s ^ 2 := by ring
  rwa [heq] at h

private lemma integral_gauss_coherent_eq (ψ : Wavefunction) (hψ : IsWavefunction ψ)
    (xp : PhaseSpace) (c : ℝ) (hc : 0 < c) :
    (∫ u : ℝ, ∫ v : ℝ,
      Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
        conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
        (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t)) =
    (2 * Real.pi : ℂ) *
      ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s) := by
  set ε : ℝ := 1 / (4 * Real.pi ^ 2 * c)
  have hε : 0 < ε := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hψ_add := h1_isWavefunction_add_left hψ xp.1
  have hψ_sub := h1_isWavefunction_sub_left hψ xp.1
  have hψ_add_sq : Integrable (fun y : ℝ => ‖ψ (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψ_add.1.aestronglyMeasurable).1 hψ_add.1
  have hψ_sub_sq : Integrable (fun y : ℝ => ‖ψ (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψ_sub.1.aestronglyMeasurable).1 hψ_sub.1
  have hg_y : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖ψ (xp.1 + y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hψ_add_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hψ_add.1.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖ψ (xp.1 + y)‖)]
  have hg_y2 : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖ψ (xp.1 - y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hψ_sub_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hψ_sub.1.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖ψ (xp.1 - y)‖)]
  -- Step A: For fixed u, evaluate the v-integral via Fubini + fourierIntegral_gaussian.
  have hinner_v : ∀ u : ℝ,
      (∫ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t)) =
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
        ∫ y1 : ℝ, ∫ y2 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by
    intro u
    have hrewrite : ∀ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t) =
        ∫ y : ℝ × ℝ,
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) := by
      intro v
      have hc1 : conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) =
          ∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (ψ (xp.1 + y1)) := by
        rw [← integral_add_left_eq_self (fun t => conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) xp.1,
          ← integral_conj]
        congr 1; ext y1
        simp [map_mul]
      have hc2 : (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t) =
          ∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * ψ (xp.1 - y2) := by
        have hsub : (fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * ψ (xp.1 - y2)) =
            fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + -y2)) * ψ (xp.1 + -y2) := by
          ext y2
          have harg : xp.1 - y2 = xp.1 + -y2 := sub_eq_add_neg xp.1 y2
          rw [harg]
        rw [hsub, integral_neg_eq_self (fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + y2)) * ψ (xp.1 + y2)),
          integral_add_left_eq_self (fun t => conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t) xp.1]
      rw [hc1, hc2]
      have hmul : (∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (ψ (xp.1 + y1))) *
          (∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * ψ (xp.1 - y2)) =
          ∫ y : ℝ × ℝ,
            (coherent (xp.1 + u, xp.2 + v) (xp.1 + y.1) * conj (ψ (xp.1 + y.1))) *
            (conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y.2)) * ψ (xp.1 - y.2)) :=
        (integral_prod_mul (f := fun y1 => coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (ψ (xp.1 + y1)))
          (g := fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * ψ (xp.1 - y2))).symm
      rw [mul_assoc, hmul, ← integral_const_mul]
      congr 1; ext ⟨y1, y2⟩
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hre1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, h1_rpow_neg_quarter_sq]
      have hexp :
          Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
          Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
            Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp]
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
              conj (ψ (xp.1 + y1)) *
              (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ)) *
                ψ (xp.1 - y2)))
            = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
              (Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ))) *
              conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) := by ring
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) *
              conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) := by rw [hre1, hexp]
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by ring
    simp_rw [hrewrite]
    -- Joint integrability on ℝ × (ℝ × ℝ) for Fubini swap of v and (y1, y2)
    have hdom_vy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-ε * z.1 ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2) * ‖ψ (xp.1 + z.2.1)‖) *
           (Real.exp (-((z.2.2 - u) ^ 2) / 2) * ‖ψ (xp.1 - z.2.2)‖))) volume :=
      ((integrable_exp_neg_mul_sq hε).const_mul _).mul_prod ((hg_y u).mul_prod (hg_y2 u))
    have hmeas_vy : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          conj (ψ (xp.1 + z.2.1)) * ψ (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) volume := by
      have m_c1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (ψ (xp.1 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hψ_add.1.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have m_c2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => ψ (xp.1 - z.2.2)) volume :=
        hψ_sub.1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have m_cont1 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
              Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
            ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ)) := by fun_prop
      have m_cont2 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) := by fun_prop
      exact ((m_cont1.aestronglyMeasurable.mul m_c1).mul m_c2).mul m_cont2.aestronglyMeasurable
    have hint_vy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          conj (ψ (xp.1 + z.2.1)) * ψ (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) volume := by
      refine hdom_vy.mono' hmeas_vy (Filter.Eventually.of_forall fun z => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi))]
      have hp1 : ‖Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ))‖ = 1 := by
        have : Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ) = (((z.2.1 - z.2.2) * z.1 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hp2 : ‖Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)‖ = Real.exp (-ε * z.1 ^ 2) := by
        have : -(ε : ℂ) * (z.1 : ℂ) ^ 2 = ((-ε * z.1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp1, hp2, hp3, one_mul, mul_one]
      have hexp_split : Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) =
          Real.exp (-((z.2.1 - u) ^ 2) / 2) * Real.exp (-((z.2.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      exact le_of_eq (by ring)
    rw [integral_integral_swap hint_vy]
    have hgauss_v : ∀ y : ℝ × ℝ,
        (∫ v : ℝ,
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
          (((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by
      intro y
      have hfactor : (fun v : ℝ =>
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
          fun v : ℝ =>
            ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
              Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) := by
        ext v; ring
      rw [hfactor, integral_const_mul,
        fourierIntegral_gaussian (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)]
      have hcexp : Complex.exp (-((y.1 - y.2 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) =
          ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hcexp]
      have hexp_comb : ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) =
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      calc
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) *
            ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) * ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ))
            = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
              ((((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
                ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ)) *
                conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
                Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp_comb]
    simp_rw [hgauss_v]
    rw [integral_const_mul]
    congr 1
    have hint_y : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom : Integrable (fun y : ℝ × ℝ =>
          (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖ψ (xp.1 + y.1)‖) *
          (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖ψ (xp.1 - y.2)‖)) volume :=
        (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (ψ (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hψ_add.1.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => ψ (xp.1 - y.2)) volume :=
          hψ_sub.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have mc1 : Continuous (fun y : ℝ × ℝ =>
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
        have mc2 : Continuous (fun y : ℝ × ℝ =>
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by fun_prop
        exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have hle_exp : Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) ≤
          Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (y.1 - y.2) ^ 2 / (4 * ε) := by positivity
        linarith
      have hprod_nn : 0 ≤ ‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖ := by positivity
      calc
        Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
            ‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp hprod_nn
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖ψ (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖ψ (xp.1 - y.2)‖) := by ring
    exact integral_prod _ hint_y
  simp_rw [hinner_v]
  rw [integral_const_mul]
  -- Step B: Shift y1 = s + y2, swap u inside (s, y2), and evaluate the u-Gaussian!
  have hshift_y1 : ∀ u : ℝ,
      (∫ y1 : ℝ, ∫ y2 : ℝ,
        ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) *
          Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
      ∫ sy : ℝ × ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) := by
    intro u
    -- Swap (y1, y2) -> (y2, y1), shift y1 = s + y2, then swap (y2, s) -> (s, y2)
    have hint_y12 : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom := (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y.1)) * ψ (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (ψ (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hψ_add.1.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => ψ (xp.1 - y.2)) volume :=
          hψ_sub.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have mc1 : Continuous (fun y : ℝ × ℝ =>
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
        have mc2 : Continuous (fun y : ℝ × ℝ =>
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by fun_prop
        exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have hle_exp : Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) ≤
          Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (y.1 - y.2) ^ 2 / (4 * ε) := by positivity
        linarith
      calc
        Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
            ‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖ψ (xp.1 + y.1)‖ * ‖ψ (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp (by positivity)
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖ψ (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖ψ (xp.1 - y.2)‖) := by ring
    rw [integral_integral_swap hint_y12]
    have hshift : ∀ y2 : ℝ,
        (∫ y1 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y1)) * ψ (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
        ∫ s : ℝ,
          ((Real.exp (-((u - (y2 + s / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y2 + s)) * ψ (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * y2 + s) : ℝ) : ℂ)) := by
      intro y2
      rw [← integral_add_right_eq_self _ y2]
      congr 1; ext s
      have hexp :
          Real.exp (-((s + y2 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (s + y2 - y2) ^ 2 / (4 * ε)) =
          Real.exp (-((u - (y2 + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      have harg1 : xp.1 + (s + y2) = xp.1 + y2 + s := by ring
      have harg2 : s + y2 + y2 = 2 * y2 + s := by ring
      rw [hexp, harg1, harg2, Complex.ofReal_mul]
    simp_rw [hshift]
    -- Show joint integrability on (y2, s) -> swap to (s, y2) -> pack as integral over ℝ × ℝ!
    let φ := hψ.1.aestronglyMeasurable.mk ψ
    have hφ : StronglyMeasurable φ := hψ.1.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : ψ =ᵐ[volume] φ := hψ.1.aestronglyMeasurable.ae_eq_mk
    have hmp_sy : MeasurePreserving (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2))
        (volume.prod volume) (volume.prod volume) := by
      have hf : Measurable (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) :=
        (measurable_fst.add measurable_snd).prodMk measurable_snd
      refine ⟨hf, ?_⟩
      ext s hs
      rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hs.preimage hf), Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => ?_
      have hy_meas : Measurable (fun x : ℝ => (x, y)) := measurable_id.prodMk measurable_const
      have hset : (fun x : ℝ => (x, y)) ⁻¹' ((fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ⁻¹' s) =
          (· + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
      rw [hset]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) y).measure_preimage
        ((hs.preimage hy_meas).nullMeasurableSet)
    have hmeas_sy : AEStronglyMeasurable (fun sy : ℝ × ℝ =>
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      have hae_comp : (fun sy : ℝ × ℝ => ψ (xp.1 + sy.2 + sy.1)) =ᵐ[volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEStronglyMeasurable (fun sy : ℝ × ℝ => conj (ψ (xp.1 + sy.2 + sy.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add measurable_snd).add measurable_fst))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun sy : ℝ × ℝ => ψ (xp.1 - sy.2)) volume :=
        hψ_sub.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have mc1 : Continuous (fun sy : ℝ × ℝ =>
          ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
      have mc2 : Continuous (fun sy : ℝ × ℝ =>
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by fun_prop
      exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
    have hint_sy : Integrable (fun sy : ℝ × ℝ =>
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      refine ⟨hmeas_sy, ?_⟩
      rw [HasFiniteIntegral]
      have hle_enorm : ∀ sy : ℝ × ℝ,
          ‖((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))‖ₑ ≤
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2) := by
        intro ⟨s, y⟩
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          abs_of_pos (Real.exp_pos _)]
        have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [hp3, mul_one]
        have he1 : Real.exp (-((u - (y + s / 2)) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u - (y + s / 2))])
        have he2 : Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤ Real.exp (-(s ^ 2) / 4) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ s ^ 2 / (4 * ε) := by positivity
          linarith
        have ham : ‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖ ≤ (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖ψ (xp.1 + y + s)‖ - ‖ψ (xp.1 - y)‖)]
        have heprod : Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤
            Real.exp (-(s ^ 2) / 4) := by
          calc
            Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))
                ≤ 1 * Real.exp (-(s ^ 2) / 4) := mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-(s ^ 2) / 4) := one_mul _
        calc
          Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
              ‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖
              = (Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))) *
                (‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖) := by ring
          _ ≤ Real.exp (-(s ^ 2) / 4) * ((‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2) :=
                mul_le_mul heprod ham (by positivity) (Real.exp_pos _).le
      refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
      have hmeas_rhs : AEMeasurable (fun sy : ℝ × ℝ =>
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
        have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) := by
          have hae_comp : (fun sy : ℝ × ℝ => ψ (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
              fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
            have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
              have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
                  (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
                ext ⟨s, y⟩; simp; ring
              rw [h1]
              exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
                (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
            exact hqmp.ae_eq_comp hae
          exact ((hφ.comp_measurable (by fun_prop : Measurable fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1)).norm.measurable.pow_const 2).aemeasurable.congr
            (hae_comp.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
        have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖ψ (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
          (hψ_sub.1.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal)
      change (∫⁻ sy : ℝ × ℝ,
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2) ∂(volume.prod volume)) < ⊤
      rw [lintegral_prod _ hmeas_rhs]
      have hinner_1 : ∀ s : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2)) =
          ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) := by
        intro s
        have hadd_s : IsWavefunction (fun y : ℝ => ψ (xp.1 + y + s)) := by
          have h := h1_isWavefunction_add_left hψ (xp.1 + s)
          have heq : (fun y : ℝ => ψ (xp.1 + s + y)) = (fun y : ℝ => ψ (xp.1 + y + s)) := by
            ext y; congr 1; ring
          rwa [heq] at h
        have h1s : Integrable (fun y : ℝ => ‖ψ (xp.1 + y + s)‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hadd_s.1.aestronglyMeasurable).1 hadd_s.1
        have hsum_int : Integrable (fun y : ℝ => (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2) volume :=
          (h1s.add hψ_sub_sq).div_const 2
        rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
          integral_div, integral_add h1s hψ_sub_sq]
        have heq1 : (∫ y : ℝ, ‖ψ (xp.1 + y + s)‖ ^ 2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hadd_s.2
        have heq2 : (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hψ_sub.2
        rw [heq1, heq2]
        norm_num
      simp_rw [hinner_1]
      have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
        have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        refine h0.congr (Filter.Eventually.of_forall fun s => ?_); congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    exact (integral_prod_symm _ hint_sy).symm
  simp_rw [hshift_y1]
  -- Now swap u inside sy = (s, y2)!
  let φ := hψ.1.aestronglyMeasurable.mk ψ
  have hφ : StronglyMeasurable φ := hψ.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : ψ =ᵐ[volume] φ := hψ.1.aestronglyMeasurable.ae_eq_mk
  have hmp_sy : MeasurePreserving (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2))
      (volume.prod volume) (volume.prod volume) := by
    have hf : Measurable (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) :=
      (measurable_fst.add measurable_snd).prodMk measurable_snd
    refine ⟨hf, ?_⟩
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hs.preimage hf), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y => ?_
    have hy_meas : Measurable (fun x : ℝ => (x, y)) := measurable_id.prodMk measurable_const
    have hset : (fun x : ℝ => (x, y)) ⁻¹' ((fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ⁻¹' s) =
        (· + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
    rw [hset]
    exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) y).measure_preimage
      ((hs.preimage hy_meas).nullMeasurableSet)
  have hint_usy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
      ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
        ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
        conj (ψ (xp.1 + z.2.2 + z.2.1)) * ψ (xp.1 - z.2.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
    have hae_comp : (fun z : ℝ × (ℝ × ℝ) => ψ (xp.1 + z.2.2 + z.2.1)) =ᵐ[volume]
        fun z : ℝ × (ℝ × ℝ) => φ (xp.1 + z.2.2 + z.2.1) := by
      have hqmp : Measure.QuasiMeasurePreserving (fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1)
          (volume.prod (volume.prod volume)) volume := by
        have h1 : (fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1) =
            (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ∘ Prod.snd := by
          ext ⟨u, s, y⟩; simp; ring
        rw [h1]
        exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_fst.comp (hmp_sy.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd))
      exact hqmp.ae_eq_comp hae
    have hmeas_usy : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + z.2.2 + z.2.1)) * ψ (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
      have m1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (ψ (xp.1 + z.2.2 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add (measurable_snd.comp measurable_snd)).add
            (measurable_fst.comp measurable_snd)))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => ψ (xp.1 - z.2.2)) volume :=
        hψ_sub.1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have mc1 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
      have mc2 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) := by fun_prop
      exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
    refine ⟨hmeas_usy, ?_⟩
    rw [HasFiniteIntegral]
    have hle_enorm : ∀ z : ℝ × (ℝ × ℝ),
        ‖((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + z.2.2 + z.2.1)) * ψ (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))‖ₑ ≤
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖ψ (xp.1 - z.2.2)‖ ^ 2) / 2)) := by
      intro ⟨u, s, y⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have he2 : Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤ Real.exp (-(s ^ 2) / 4) := by
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ s ^ 2 / (4 * ε) := by positivity
        linarith
      have ham : ‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖ ≤ (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖ψ (xp.1 + y + s)‖ - ‖ψ (xp.1 - y)‖)]
      calc
        Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
            ‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖
            = Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) * (‖ψ (xp.1 + y + s)‖ * ‖ψ (xp.1 - y)‖)) := by ring
        _ ≤ Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4) * ((‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul he2 ham (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
    have hm_rhs : AEMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖ψ (xp.1 - z.2.2)‖ ^ 2) / 2)))
        (volume.prod (volume.prod volume)) := by
      have m0 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)))
          (volume.prod (volume.prod volume)) :=
        (by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))).measurable.aemeasurable
      have m1 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖ψ (xp.1 + z.2.2 + z.2.1)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_comp.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖ψ (xp.1 - z.2.2)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        (hψ_sub.1.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      exact m0.ennreal_ofReal.mul
        (((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-(z.2.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal))
    change (∫⁻ z : ℝ × (ℝ × ℝ), _ ∂(volume.prod (volume.prod volume))) < ⊤
    rw [lintegral_prod_symm _ hm_rhs]
    have hu_int : ∀ sy : ℝ × ℝ,
        (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2))) =
        ENNReal.ofReal (Real.sqrt Real.pi) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2)) := by
      intro ⟨s, y⟩
      rw [lintegral_mul_const _ (by fun_prop : Continuous fun u : ℝ =>
        Real.exp (-((u - (y + s / 2)) ^ 2))).measurable.ennreal_ofReal]
      congr 1
      have hg : Integrable (fun u : ℝ => Real.exp (-((u - (y + s / 2)) ^ 2))) volume := by
        have h0 : Integrable (fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2)) volume :=
          integrable_exp_neg_mul_sq zero_lt_one
        have h1 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by simpa using h0
        simpa [sub_eq_add_neg] using h1.comp_sub_right (y + s / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(u ^ 2))) (y + s / 2)]
      have hg1 := integral_gaussian (1 : ℝ)
      congr 1
      simpa using hg1
    simp_rw [hu_int]
    have hm_sy2 : AEMeasurable (fun sy : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
          ENNReal.ofReal ((‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖ψ (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
      have hae_sy : (fun sy : ℝ × ℝ => ψ (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖ψ (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_sy.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖ψ (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
        (hψ_sub.1.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
        (((m1.add m2).div_const 2).ennreal_ofReal)
    rw [lintegral_const_mul'' _ hm_sy2, lintegral_prod _ hm_sy2]
    have hinner_1 : ∀ s : ℝ,
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
          ENNReal.ofReal ((‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2)) =
        ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) := by
      intro s
      have hadd_s : IsWavefunction (fun y : ℝ => ψ (xp.1 + y + s)) := by
        have h := h1_isWavefunction_add_left hψ (xp.1 + s)
        have heq : (fun y : ℝ => ψ (xp.1 + s + y)) = (fun y : ℝ => ψ (xp.1 + y + s)) := by
          ext y; congr 1; ring
        rwa [heq] at h
      have h1s : Integrable (fun y : ℝ => ‖ψ (xp.1 + y + s)‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hadd_s.1.aestronglyMeasurable).1 hadd_s.1
      have hsum_int : Integrable (fun y : ℝ => (‖ψ (xp.1 + y + s)‖ ^ 2 + ‖ψ (xp.1 - y)‖ ^ 2) / 2) volume :=
        (h1s.add hψ_sub_sq).div_const 2
      rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
        integral_div, integral_add h1s hψ_sub_sq]
      have heq1 : (∫ y : ℝ, ‖ψ (xp.1 + y + s)‖ ^ 2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hadd_s.2
      have heq2 : (∫ y : ℝ, ‖ψ (xp.1 - y)‖ ^ 2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hψ_sub.2
      rw [heq1, heq2]; norm_num
    simp_rw [hinner_1]
    have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
      have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine h0.congr (Filter.Eventually.of_forall fun s => ?_); congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_integral_swap hint_usy]
  have hgauss_u : ∀ sy : ℝ × ℝ,
      (∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
      (Real.sqrt Real.pi : ℂ) *
        (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by
    intro ⟨s, y⟩
    have hfac : (fun u : ℝ =>
        ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
        fun u : ℝ =>
          ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
            Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) := by
      ext u; ring
    rw [hfac, integral_mul_const]
    congr 1
    rw [integral_complex_ofReal, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(u ^ 2))) (y + s / 2)]
    have hg1 := integral_gaussian (1 : ℝ)
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hg1
  simp_rw [hgauss_u]
  rw [integral_const_mul]
  have hint_sy_final : Integrable (fun sy : ℝ × ℝ =>
      ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
        conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
    have h1 := hint_usy.integral_prod_right
    have h2 : (fun sy : ℝ × ℝ => ∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
        fun sy : ℝ × ℝ => (Real.sqrt Real.pi : ℂ) *
          (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) :=
      funext hgauss_u
    rw [h2] at h1
    have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpi)
    simpa [hne] using h1.const_mul (Real.sqrt Real.pi : ℂ)⁻¹
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hint_sy_final
  have hprod_sy := integral_prod _ hint_sy_final
  change (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
      ((Real.sqrt Real.pi : ℂ) *
        ∫ sy : ℝ × ℝ,
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (ψ (xp.1 + sy.2 + sy.1)) * ψ (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) ∂(volume.prod volume)) = _
  rw [hprod_sy]
  have hinner_s : ∀ s : ℝ,
      (∫ y : ℝ,
        ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftWigner ψ xp s := by
    intro s
    unfold shiftWigner
    rw [← mul_assoc, ← integral_const_mul]
    congr 1; ext y
    have hexp1 :
        ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ)) =
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) *
          (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [ε]
      push_cast
      field_simp
      ring
    calc
      ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))
          = (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) *
            conj (ψ (xp.1 + y + s)) * ψ (xp.1 - y) := by ring
      _ = _ := by rw [hexp1]; ring
  simp_rw [hinner_s]
  -- Simplify constants: (√π)⁻¹ * (π / ε)^(1/2) * √π = 2 * π * (π * c)^(1/2)
  have hconst :
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ) =
      (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := by
    have hsqrt : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), Complex.ofReal_one]
    have hcpow : (Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) = (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have hpe : (Real.pi / ε : ℂ) = ((Real.pi / ε : ℝ) : ℂ) := by push_cast; rfl
      have hpc : (Real.pi * c : ℂ) = ((Real.pi * c : ℝ) : ℂ) := by push_cast; rfl
      have h2pi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hpe, hpc, h2pi, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hval : Real.pi / ε = (2 * Real.pi) ^ 2 * (Real.pi * c) := by
        dsimp only [ε]
        field_simp
        ring
      rw [hval, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ)
          = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = (Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) := by rw [hsqrt, one_mul]
      _ = (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := hcpow
  calc
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftWigner ψ xp s)
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftWigner ψ xp s := by ring
    _ = (2 * Real.pi : ℂ) * (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftWigner ψ xp s) := by
          rw [hconst]; ring
    _ = (2 * Real.pi : ℂ) *
          ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s) := by
          congr 1
          rw [← integral_const_mul]
          congr 1; ext s
          simp [smul_eq_mul, mul_assoc]

private lemma pureWigner_pointwise_bound_of_integrable (ψ : Wavefunction) (hψ : IsWavefunction ψ)
    (xp : PhaseSpace)
    (huv_int : Integrable (fun uv : PhaseSpace =>
      Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) volume) :
    |pureWigner ψ xp| ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim : Filter.Tendsto
      (fun c : ℝ =>
        ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s))
      Filter.atTop (nhds (shiftWigner ψ xp 0)) := by
    have h0 := Real.tendsto_integral_gaussian_smul'
      (shiftWigner_integrable ψ hψ xp) (shiftWigner_continuous ψ hψ xp).continuousAt (v := (0 : ℝ))
    refine h0.congr fun c => ?_
    congr 1; ext s
    simp only [Module.finrank_self, Nat.cast_one, zero_sub, norm_neg, Real.norm_eq_abs]
    congr 2
    rw [show ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 by rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]]
  have hlim_norm : Filter.Tendsto
      (fun c : ℝ =>
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s)‖ / Real.pi)
      Filter.atTop (nhds (‖shiftWigner ψ xp 0‖ / Real.pi)) :=
    (hlim.norm).div_const Real.pi
  have hle_eventually : ∀ᶠ c : ℝ in Filter.atTop,
      ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s)‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) := by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c hc
    have hc' : 0 < c := hc
    have hEq := integral_gauss_coherent_eq ψ hψ xp c hc'
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hnorm_eq :
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftWigner ψ xp s)‖ =
        ‖∫ u : ℝ, ∫ v : ℝ,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t)‖ / (2 * Real.pi) := by
      have h2pi_c : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi_c] at hEq
      have hn := congrArg norm hEq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos] at hn
      rw [hn, mul_div_cancel_left₀ _ h2pi_pos.ne']
    rw [hnorm_eq]
    have huv_bound :
        ‖∫ u : ℝ, ∫ v : ℝ,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t)‖ ≤
        (2 * Real.pi) *
          ∫ uv : PhaseSpace,
            Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) := by
      have hc_cont : Continuous (fun z : PhaseSpace => ∫ t : ℝ, conj (coherent z t) * ψ t) := by
        rw [continuous_iff_continuousAt]
        intro z0
        have hψ2 : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hψ.1.aestronglyMeasurable).1 hψ.1
        have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2)) volume := by
          have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
            integrable_exp_neg_mul_sq (by norm_num)
          simpa [sub_eq_add_neg] using h0.comp_sub_right z0.1
        have hbound_int : Integrable
            (fun t : ℝ =>
              ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
                ‖ψ t‖ ^ 2) / 2) volume :=
          ((hg.const_mul _).add hψ2).div_const 2
        have hnhds : ∀ᶠ z : PhaseSpace in nhds z0, |z.1 - z0.1| < 1 := by
          have hopen : IsOpen {z : PhaseSpace | |z.1 - z0.1| < 1} :=
            isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
          exact hopen.mem_nhds (by simp)
        refine continuousAt_of_dominated
          (bound := fun t : ℝ =>
            ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
              ‖ψ t‖ ^ 2) / 2)
          ?_ ?_ hbound_int ?_
        · exact Filter.Eventually.of_forall fun z =>
            (Complex.continuous_conj.comp_aestronglyMeasurable
              (h1_coherent_continuous z).aestronglyMeasurable).mul hψ.1.aestronglyMeasurable
        · refine hnhds.mono fun z hz => Filter.Eventually.of_forall fun t => ?_
          simp only [norm_mul, Complex.norm_conj]
          have hsq : ‖coherent z t‖ ^ 2 ≤
              (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) := by
            rw [← Complex.normSq_eq_norm_sq, h1_coherent_normSq, mul_assoc, ← Real.exp_add]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hdx : (z.1 - z0.1) ^ 2 ≤ 1 := by
              have h1 : |z.1 - z0.1| ≤ 1 := le_of_lt hz
              rw [← sq_abs]
              nlinarith [abs_nonneg (z.1 - z0.1)]
            have hsplit : (t - z0.1) ^ 2 ≤ 2 * (t - z.1) ^ 2 + 2 * (z.1 - z0.1) ^ 2 := by
              nlinarith [sq_nonneg ((t - z.1) - (z.1 - z0.1))]
            nlinarith
          nlinarith [sq_nonneg (‖coherent z t‖ - ‖ψ t‖)]
        · refine Filter.Eventually.of_forall fun t => ?_
          have hc : Continuous (fun z : PhaseSpace => conj (coherent z t) * ψ t) := by
            unfold coherent; fun_prop
          exact hc.continuousAt
      have hbd_uv : ∀ uv : PhaseSpace,
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t)‖ ≤
          (2 * Real.pi) *
            (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by
        intro uv
        simp only [norm_mul, Complex.norm_conj]
        have he1 : ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
          have : 0 ≤ 1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 := by positivity
          linarith
        have he2 : ‖Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [he2, mul_one]
        have hq_norm : ∀ z : PhaseSpace,
            ‖∫ t : ℝ, conj (coherent z t) * ψ t‖ = Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ z) := by
          intro z
          unfold pureHusimi
          rw [Real.sqrt_div (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
            Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2pi_pos)]
        rw [hq_norm, hq_norm]
        have h2pi_eq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt h2pi_pos.le
        have hprod_eq :
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) =
            (2 * Real.pi) *
              (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by
          calc
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))
                = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                  (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by ring
            _ = _ := by rw [h2pi_eq]
        calc
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2))) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))
              = ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
                ((2 * Real.pi) *
                  (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) := by
                    rw [mul_assoc, hprod_eq]
          _ ≤ 1 * ((2 * Real.pi) *
                (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) :=
                mul_le_mul_of_nonneg_right he1 (by positivity)
          _ = _ := one_mul _
      have hint_2d : Integrable (fun uv : PhaseSpace =>
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t)) volume := by
        have hcont : Continuous (fun uv : PhaseSpace =>
            Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t) *
              (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t)) := by
          have hc1 : Continuous (fun uv : PhaseSpace =>
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t)) :=
            Complex.continuous_conj.comp (hc_cont.comp ((continuous_const.add continuous_fst).prodMk
              (continuous_const.add continuous_snd)))
          have hc2 : Continuous (fun uv : PhaseSpace =>
              ∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t) :=
            hc_cont.comp ((continuous_const.sub continuous_fst).prodMk
              (continuous_const.sub continuous_snd))
          exact (((by fun_prop : Continuous fun uv : PhaseSpace =>
            Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ))).mul hc1).mul hc2)
        exact (huv_int.const_mul (2 * Real.pi)).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall hbd_uv)
      rw [← integral_prod _ hint_2d]
      calc
        ‖∫ uv : PhaseSpace,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t)‖
            ≤ ∫ uv : PhaseSpace,
                ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
                  conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * ψ t) *
                  (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * ψ t)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ uv : PhaseSpace, (2 * Real.pi) *
              (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) :=
              integral_mono hint_2d.norm (huv_int.const_mul _) hbd_uv
        _ = (2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) :=
              integral_const_mul _ _
    calc
      ‖∫ u : ℝ, ∫ v : ℝ,
        Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * ψ t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * ψ t)‖ / (2 * Real.pi) / Real.pi
          ≤ ((2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) / (2 * Real.pi) / Real.pi := by
            gcongr
      _ = (1 / Real.pi) *
            ∫ uv : PhaseSpace,
              Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) := by
            field_simp
  have hlim_le : ‖shiftWigner ψ xp 0‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)) :=
    le_of_tendsto hlim_norm hle_eventually
  have habs_le : |pureWigner ψ xp| ≤ ‖shiftWigner ψ xp 0‖ / Real.pi := by
    rw [← shiftWigner_zero_re_div_pi ψ xp, abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpi.le
  exact habs_le.trans hlim_le

theorem OMA.solution : OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1.H1 := by
  intro ψ hψ hQ
  have hQ_fin : (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi ψ xp))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQ (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hdouble_fin :
      (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ := by
    rw [h1_lintegral_husimi_double ψ hψ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hQ_fin)
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) := by
    have hq_cont := Real.continuous_sqrt.comp (h1_pureHusimi_continuous ψ hψ)
    have h4 : Continuous (fun z : PhaseSpace × PhaseSpace =>
        Real.sqrt (pureHusimi ψ (z.1.1 + z.2.1, z.1.2 + z.2.2)) *
          Real.sqrt (pureHusimi ψ (z.1.1 - z.2.1, z.1.2 - z.2.2))) :=
      (hq_cont.comp (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)))).mul
      (hq_cont.comp (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))
    exact h4.measurable.ennreal_ofReal.lintegral_prod_right'
  have hae_fin : ∀ᵐ xp : PhaseSpace ∂volume,
      (∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ :=
    ae_lt_top houter_meas hdouble_fin.ne
  have hae_le : ∀ᵐ xp : PhaseSpace ∂volume,
      ‖|pureWigner ψ xp|‖ₑ ≤
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by
    filter_upwards [hae_fin] with xp hxp_fin
    have huv_cont : Continuous (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by
      have hq_cont := Real.continuous_sqrt.comp (h1_pureHusimi_continuous ψ hψ)
      exact (hq_cont.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))).mul
        (hq_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    have huv_int : Integrable (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) volume := by
      refine ⟨huv_cont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ uv : PhaseSpace,
          ‖Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))‖ₑ) =
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi ψ (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi ψ (xp.1 - uv.1, xp.2 - uv.2))) := by
        refine lintegral_congr fun uv => ?_
        rw [Real.enorm_eq_ofReal (by positivity)]
      rwa [heq]
    have hpt := pureWigner_pointwise_bound_of_integrable ψ hψ xp huv_int
    rw [Real.enorm_eq_ofReal (abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal huv_int (Filter.Eventually.of_forall fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpt
  refine ⟨(continuous_abs.comp_stronglyMeasurable (h1_pureWigner_stronglyMeasurable ψ hψ)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
  rw [lintegral_const_mul _ houter_meas]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdouble_fin
