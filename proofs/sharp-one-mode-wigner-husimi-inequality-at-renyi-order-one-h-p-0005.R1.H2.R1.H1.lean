import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Measure

-- Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1.H1
-- Proves bilinear Wigner L^1 continuity in the Bargmann-Fock F^1 (Husimi L^{1/2}) norm:
--   ∫ |W_ψ - W_φ| ≤ (M(ψ - φ) * (M(ψ) + M(φ))) / (4 * π)
-- Credit: @knewberg

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

private lemma b_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma b_coherent_normSq (xp : PhaseSpace) (t : ℝ) :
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
  rw [h1, h2, mul_one, ← sq, b_rpow_neg_quarter_sq]

private lemma b_coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma b_coherent_memLp (xp : PhaseSpace) : MemLp (coherent xp) 2 volume := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  exact (memLp_two_iff_integrable_sq_norm (b_coherent_continuous xp).aestronglyMeasurable).2 hint_sq

private lemma b_integrable_conj_coherent_mul {f : Wavefunction} (hf : MemLp f 2 volume)
    (xp : PhaseSpace) :
    Integrable (fun t : ℝ => conj (coherent xp t) * f t) volume := by
  have hc2 : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (b_coherent_continuous xp).aestronglyMeasurable).1 (b_coherent_memLp xp)
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine ((hc2.add hf2).div_const 2).mono'
    ((Complex.continuous_conj.comp_aestronglyMeasurable
      (b_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]
  simp only [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]

private lemma b_memLp_add_left {f : Wavefunction} (hf : MemLp f 2 volume) (a : ℝ) :
    MemLp (fun y : ℝ => f (a + y)) 2 volume :=
  hf.comp_measurePreserving (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a)

private lemma b_memLp_sub_left {f : Wavefunction} (hf : MemLp f 2 volume) (a : ℝ) :
    MemLp (fun y : ℝ => f (a - y)) 2 volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) a)

private lemma b_norm_sq_integral_add_left (f : Wavefunction) (a : ℝ) :
    (∫ y : ℝ, ‖f (a + y)‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 :=
  integral_add_left_eq_self (fun t => ‖f t‖ ^ 2) a

private lemma b_norm_sq_integral_sub_left (f : Wavefunction) (a : ℝ) :
    (∫ y : ℝ, ‖f (a - y)‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hsub : (fun y : ℝ => ‖f (a - y)‖ ^ 2) = fun y : ℝ => ‖f (a + -y)‖ ^ 2 := by
    ext y; rw [sub_eq_add_neg]
  rw [hsub, integral_neg_eq_self (fun y : ℝ => ‖f (a + y)‖ ^ 2),
    integral_add_left_eq_self (fun t => ‖f t‖ ^ 2) a]

private lemma b_pureHusimi_continuous (f : Wavefunction) (hf : MemLp f 2 volume) :
    Continuous (pureHusimi f) := by
  unfold pureHusimi
  have hinner : Continuous (fun xp : PhaseSpace => ∫ t : ℝ, conj (coherent xp t) * f t) := by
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
    have hnhds : ∀ᶠ xp : PhaseSpace in nhds xp0, |xp.1 - xp0.1| < 1 := by
      have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated
      (bound := fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2)
      ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun xp =>
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (b_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · refine hnhds.mono fun xp hxp => Filter.Eventually.of_forall fun t => ?_
      simp only [norm_mul, Complex.norm_conj]
      have hsq : ‖coherent xp t‖ ^ 2 ≤
          (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq, mul_assoc, ← Real.exp_add]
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
    · refine Filter.Eventually.of_forall fun t => ?_
      have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * f t) := by
        unfold coherent
        fun_prop
      exact hc.continuousAt
  exact (Complex.continuous_normSq.comp hinner).div_const _

private lemma b_pureWigner_stronglyMeasurable (f : Wavefunction) (hf : MemLp f 2 volume) :
    StronglyMeasurable (pureWigner f) := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have heq : pureWigner f = pureWigner g := by
    ext xp
    unfold pureWigner
    congr 2
    apply integral_congr_ae
    have h1 : (fun y : ℝ => f (xp.1 + y)) =ᵐ[volume] (fun y : ℝ => g (xp.1 + y)) :=
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
    have h2 : (fun y : ℝ => f (xp.1 - y)) =ᵐ[volume] (fun y : ℝ => g (xp.1 - y)) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
  rw [heq]
  unfold pureWigner
  have hF : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
      conj (g (xpy.1.1 + xpy.2)) * g (xpy.1.1 - xpy.2) *
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
    have h1 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => conj (g (xpy.1.1 + xpy.2))) :=
      Complex.continuous_conj.comp_stronglyMeasurable
        (hg.comp_measurable ((measurable_fst.comp measurable_fst).add measurable_snd))
    have h2 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => g (xpy.1.1 - xpy.2)) :=
      hg.comp_measurable ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have h3 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
      have hc : Continuous (fun xpy : PhaseSpace × ℝ =>
          Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by fun_prop
      exact hc.stronglyMeasurable
    exact (h1.mul h2).mul h3
  exact (continuous_id.div_const Real.pi).comp_stronglyMeasurable
    (Complex.continuous_re.comp_stronglyMeasurable hF.integral_prod_right')

private lemma b_lintegral_add_sub_eq {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    (∫⁻ x : ℝ, ∫⁻ u : ℝ, F (x + u, x - u)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (a, b) := by
  have hstep1 : ∀ x : ℝ,
      (∫⁻ u : ℝ, F (x + u, x - u)) = ∫⁻ a : ℝ, F (a, 2 * x - a) := by
    intro x
    have heq : (fun u : ℝ => F (x + u, x - u)) = fun u : ℝ => F (x + u, 2 * x - (x + u)) := by
      ext u; congr 2; ring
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

private lemma b_lintegral_husimi_double_pair (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) =
      ENNReal.ofReal (1 / 4 : ℝ) *
        ((∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) *
         (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp)))) := by
  let q1 : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.sqrt (pureHusimi u z))
  let q2 : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.sqrt (pureHusimi v z))
  have hq1_meas : Measurable q1 :=
    (Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)).measurable.ennreal_ofReal
  have hq2_meas : Measurable q2 :=
    (Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)).measurable.ennreal_ofReal
  have hprod_eq : ∀ xp uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) =
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2) := by
    intro xp uv
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  simp_rw [hprod_eq]
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2)) := by
    have h4 : Measurable (fun z : PhaseSpace × PhaseSpace =>
        q1 (z.1.1 + z.2.1, z.1.2 + z.2.2) * q2 (z.1.1 - z.2.1, z.1.2 - z.2.2)) := by
      have m1 := hq1_meas.comp (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
      have m2 := hq2_meas.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
      exact m1.mul m2
    exact h4.lintegral_prod_right'
  change (∫⁻ xp : ℝ × ℝ, (∫⁻ uv : PhaseSpace,
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2)) ∂(volume.prod volume)) = _
  rw [lintegral_prod _ houter_meas.aemeasurable]
  have hinner_prod : ∀ x p : ℝ,
      (∫⁻ uv : PhaseSpace, q1 (x + uv.1, p + uv.2) * q2 (x - uv.1, p - uv.2)) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b) := by
    intro x p
    have hm : Measurable (fun uv : ℝ × ℝ => q1 (x + uv.1, p + uv.2) * q2 (x - uv.1, p - uv.2)) :=
      (hq1_meas.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))).mul
        (hq2_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
    exact lintegral_prod _ hm.aemeasurable
  simp_rw [hinner_prod]
  have hswap_pu : ∀ x : ℝ,
      (∫⁻ p : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b)) =
      ∫⁻ a : ℝ, ∫⁻ p : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b) := by
    intro x
    have hm : Measurable (fun pa : ℝ × ℝ => ∫⁻ b : ℝ, q1 (x + pa.2, pa.1 + b) * q2 (x - pa.2, pa.1 - b)) := by
      have hm3 : Measurable (fun pab : (ℝ × ℝ) × ℝ =>
          q1 (x + pab.1.2, pab.1.1 + pab.2) * q2 (x - pab.1.2, pab.1.1 - pab.2)) :=
        (hq1_meas.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).add measurable_snd))).mul
        (hq2_meas.comp ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd)))
      exact hm3.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [hswap_pu]
  have hpv_eq : ∀ x a : ℝ,
      (∫⁻ p : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d))) := by
    intro x a
    have hm : Measurable (fun cd : ℝ × ℝ => q1 (x + a, cd.1) * q2 (x - a, cd.2)) :=
      (hq1_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hq2_meas.comp (measurable_const.prodMk measurable_snd))
    rw [b_lintegral_add_sub_eq hm]
    congr 1
    have hmul_inner : ∀ c : ℝ,
        (∫⁻ d : ℝ, q1 (x + a, c) * q2 (x - a, d)) = q1 (x + a, c) * ∫⁻ d : ℝ, q2 (x - a, d) :=
      fun c => lintegral_const_mul _ (hq2_meas.comp (measurable_const.prodMk measurable_id))
    simp_rw [hmul_inner]
    exact lintegral_mul_const _ (hq1_meas.comp (measurable_const.prodMk measurable_id))
  simp_rw [hpv_eq]
  have hm_int1 : Measurable (fun a : ℝ => ∫⁻ c : ℝ, q1 (a, c)) := hq1_meas.lintegral_prod_right'
  have hm_int2 : Measurable (fun a : ℝ => ∫⁻ d : ℝ, q2 (a, d)) := hq2_meas.lintegral_prod_right'
  have hpull1 : ∀ x : ℝ,
      (∫⁻ a : ℝ, ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d)))) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ a : ℝ, (∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d)) := by
    intro x
    exact lintegral_const_mul _ ((hm_int1.comp (measurable_const.add measurable_id)).mul
      (hm_int2.comp (measurable_const.sub measurable_id)))
  simp_rw [hpull1]
  have hm_xa : Measurable (fun x : ℝ => ∫⁻ a : ℝ, (∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d))) := by
    have hm2 : Measurable (fun xa : ℝ × ℝ => (∫⁻ c : ℝ, q1 (xa.1 + xa.2, c)) * (∫⁻ d : ℝ, q2 (xa.1 - xa.2, d))) :=
      (hm_int1.comp (measurable_fst.add measurable_snd)).mul (hm_int2.comp (measurable_fst.sub measurable_snd))
    exact hm2.lintegral_prod_right'
  rw [lintegral_const_mul _ hm_xa]
  have hm_ab : Measurable (fun ab : ℝ × ℝ => (∫⁻ c : ℝ, q1 (ab.1, c)) * (∫⁻ d : ℝ, q2 (ab.2, d))) :=
    (hm_int1.comp measurable_fst).mul (hm_int2.comp measurable_snd)
  rw [b_lintegral_add_sub_eq hm_ab]
  have hfactor_ab : (∫⁻ a : ℝ, ∫⁻ b : ℝ, (∫⁻ c : ℝ, q1 (a, c)) * (∫⁻ d : ℝ, q2 (b, d))) =
      (∫⁻ xp : PhaseSpace, q1 xp) * (∫⁻ xp : PhaseSpace, q2 xp) := by
    have h1 : ∀ a : ℝ, (∫⁻ b : ℝ, (∫⁻ c : ℝ, q1 (a, c)) * (∫⁻ d : ℝ, q2 (b, d))) =
        (∫⁻ c : ℝ, q1 (a, c)) * ∫⁻ b : ℝ, ∫⁻ d : ℝ, q2 (b, d) :=
      fun a => lintegral_const_mul _ hm_int2
    simp_rw [h1]
    rw [lintegral_mul_const _ hm_int1]
    have hq1_prod : (∫⁻ xp : PhaseSpace, q1 xp) = ∫⁻ a : ℝ, ∫⁻ c : ℝ, q1 (a, c) :=
      lintegral_prod q1 hq1_meas.aemeasurable
    have hq2_prod : (∫⁻ xp : PhaseSpace, q2 xp) = ∫⁻ b : ℝ, ∫⁻ d : ℝ, q2 (b, d) :=
      lintegral_prod q2 hq2_meas.aemeasurable
    rw [hq1_prod, hq2_prod]
  rw [hfactor_ab, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  norm_num

private noncomputable def shiftCrossWigner (u v : Wavefunction) (xp : PhaseSpace) (s : ℝ) : ℂ :=
  (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ)) *
    ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))

private lemma integrable_wigner_integrand {u v : Wavefunction}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Integrable (fun y : ℝ => conj (u (xp.1 + y)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume := by
  have hadd := b_memLp_add_left hu xp.1
  have hsub := b_memLp_sub_left hv xp.1
  have hu2 : Integrable (fun y : ℝ => ‖u (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
  have hv2 : Integrable (fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hmeas : AEStronglyMeasurable (fun y : ℝ => conj (u (xp.1 + y)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable).mul
      hsub.aestronglyMeasurable).mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
  refine ((hu2.add hv2).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]
  simp only [norm_mul, Complex.norm_conj]
  have hp : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hp, mul_one]
  nlinarith [sq_nonneg (‖u (xp.1 + y)‖ - ‖v (xp.1 - y)‖)]

private lemma pureWigner_sub_eq_cross (ψ φ : Wavefunction)
    (hψ : MemLp ψ 2 volume) (hφ : MemLp φ 2 volume) (xp : PhaseSpace) :
    pureWigner ψ xp - pureWigner φ xp =
      (shiftCrossWigner (fun t => ψ t - φ t) (fun t => ψ t + φ t) xp 0).re / Real.pi := by
  unfold pureWigner shiftCrossWigner
  simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
    mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul, add_zero]
  rw [← sub_div]
  congr 1
  have h1 := integrable_wigner_integrand hψ hψ xp
  have h2 := integrable_wigner_integrand hφ hφ xp
  have h3 := integrable_wigner_integrand hψ hφ xp
  have h4 := integrable_wigner_integrand hφ hψ xp
  have hsplit : (fun y : ℝ =>
      conj (ψ (xp.1 + y) - φ (xp.1 + y)) * (ψ (xp.1 - y) + φ (xp.1 - y)) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) =
      fun y : ℝ =>
        (conj (ψ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
         conj (φ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) +
        (conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
         conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    ext y
    simp only [map_sub]
    ring
  have h12 : Integrable (fun y : ℝ =>
      conj (ψ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
      conj (φ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    h1.sub h2
  have h34 : Integrable (fun y : ℝ =>
      conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
      conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    h3.sub h4
  rw [hsplit, integral_add h12 h34, integral_sub h1 h2, integral_sub h3 h4]
  simp only [Complex.add_re, Complex.sub_re]
  have hcross_conj :
      (∫ y : ℝ, conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) =
      conj (∫ y : ℝ, conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    congr 1; ext y
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]
    have harg1 : xp.1 + -y = xp.1 - y := by ring
    have harg2 : xp.1 - -y = xp.1 + y := by ring
    have harg3 : Complex.I * ((2 * xp.2 * (-y) : ℝ) : ℂ) = -Complex.I * ((2 * xp.2 * y : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg1, harg2, harg3]
    ring
  rw [hcross_conj, Complex.conj_re, sub_self, add_zero]

private lemma norm_shiftCrossWigner_le (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) (s : ℝ) :
    ‖shiftCrossWigner u v xp s‖ ≤
      (((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2) * Real.exp (-(s ^ 2) / 4) := by
  unfold shiftCrossWigner
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hph : ‖Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hph, mul_one]
  have hadd : MemLp (fun y : ℝ => u (xp.1 + y + s)) 2 volume := by
    have h := b_memLp_add_left hu (xp.1 + s)
    have heq : (fun y : ℝ => u (xp.1 + s + y)) = (fun y : ℝ => u (xp.1 + y + s)) := by
      ext y; congr 1; ring
    rwa [heq] at h
  have hsub := b_memLp_sub_left hv xp.1
  have hu2 : Integrable (fun y : ℝ => ‖u (xp.1 + y + s)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
  have hv2 : Integrable (fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hdom : Integrable (fun y : ℝ => (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2) volume :=
    (hu2.add hv2).div_const 2
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable).mul
      hsub.aestronglyMeasurable).mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
  have hbd : ∀ y : ℝ,
      ‖conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
        (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2 := by
    intro y
    simp only [norm_mul, Complex.norm_conj]
    have hp : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hp, mul_one]
    nlinarith [sq_nonneg (‖u (xp.1 + y + s)‖ - ‖v (xp.1 - y)‖)]
  have hint : Integrable
      (fun y : ℝ => conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    hdom.mono' hmeas (Filter.Eventually.of_forall hbd)
  have hleC : ‖∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
      ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2 := by
    calc
      ‖∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖
          ≤ ∫ y : ℝ, ‖conj (u (xp.1 + y + s)) * v (xp.1 - y) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2 :=
        integral_mono hint.norm hdom hbd
      _ = ((∫ y : ℝ, ‖u (xp.1 + y + s)‖ ^ 2) + (∫ y : ℝ, ‖v (xp.1 - y)‖ ^ 2)) / 2 := by
        rw [integral_div, integral_add hu2 hv2]
      _ = ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2 := by
        have h1 : (∫ y : ℝ, ‖u (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖u t‖ ^ 2 := by
          have heq : (fun y : ℝ => ‖u (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖u ((xp.1 + s) + y)‖ ^ 2 := by
            ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
          rw [heq, b_norm_sq_integral_add_left u (xp.1 + s)]
        rw [h1, b_norm_sq_integral_sub_left v xp.1]
  have hexp_pos : 0 ≤ Real.exp (-(s ^ 2) / 4) := (Real.exp_pos _).le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hleC hexp_pos

private lemma b_continuous_l2_shift_integral {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (fun s : ℝ => ∫ y : ℝ, f (y + s) * g y) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  set t : ℝ := ε / 3
  have ht : 0 < t := by positivity
  set G2 : ℝ := ∫ y : ℝ, ‖g y‖ ^ 2
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ => sq_nonneg _
  set r : ℝ := t / (G2 + 1)
  have hr : 0 < r := by positivity
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  rcases hf_r.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hr) with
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
    have hdom : Integrable (fun y : ℝ => (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2) volume :=
      ((hsub2.div_const r).add (hg2.const_mul r)).div_const 2
    have hbd : ∀ y : ℝ,
        ‖(f (y + s) - f0 (y + s)) * g y‖ ≤ (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 := by
      intro y
      rw [norm_mul]
      have hsq : 0 ≤ (‖f (y + s) - f0 (y + s)‖ - r * ‖g y‖) ^ 2 := sq_nonneg _
      have hmul : 2 * r * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) ≤
          ‖f (y + s) - f0 (y + s)‖ ^ 2 + r ^ 2 * ‖g y‖ ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * r)
      have hl : 2 * r * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) / (2 * r) =
          ‖f (y + s) - f0 (y + s)‖ * ‖g y‖ := by field_simp
      have hrr : (‖f (y + s) - f0 (y + s)‖ ^ 2 + r ^ 2 * ‖g y‖ ^ 2) / (2 * r) =
          (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 := by field_simp
      linarith
    have hsub_int_eq : (∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y) =
        ∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y := by
      rw [← integral_sub hint_fg hint_f0g]
      congr 1; ext y; ring
    rw [hsub_int_eq]
    have hsub_err : (∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) ≤ r ^ 2 := by
      rw [integral_add_right_eq_self (fun y : ℝ => ‖f y - f0 y‖ ^ 2) s]
      simpa [Real.rpow_two] using hf0_err
    calc
      ‖∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y‖
          ≤ ∫ y : ℝ, ‖(f (y + s) - f0 (y + s)) * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 :=
        integral_mono (hint_fg.sub hint_f0g |>.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring)).norm hdom hbd
      _ = ((∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) / r + r * G2) / 2 := by
        rw [integral_div, integral_add (hsub2.div_const r) (hg2.const_mul r), integral_div, integral_const_mul]
      _ ≤ (r ^ 2 / r + r * G2) / 2 := by gcongr
      _ = t / 2 := by
        dsimp only [r]
        have hG1 : G2 + 1 ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ t := by linarith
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
            have h1 : |y| ≤ |y + s| + |s| := by rw [htri1]; exact abs_sub _ _
            have h2 : |s| ≤ |s - s0| + |s0| := by rw [htri2]; exact abs_add_le _ _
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

private lemma shiftCrossWigner_continuous (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Continuous (shiftCrossWigner u v xp) := by
  unfold shiftCrossWigner
  have hpre : Continuous (fun s : ℝ => (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))) := by
    fun_prop
  have hf : MemLp (fun y : ℝ => conj (u (xp.1 + y))) 2 volume := by
    have hadd := b_memLp_add_left hu xp.1
    have h2 : Integrable (fun y : ℝ => ‖conj (u (xp.1 + y))‖ ^ 2) volume := by
      simp only [Complex.norm_conj]
      exact (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
    exact (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable)).2 h2
  have hg : MemLp (fun y : ℝ => v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) 2 volume := by
    have hsub := b_memLp_sub_left hv xp.1
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ => v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
      hsub.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
    have h2 : Integrable (fun y : ℝ => ‖v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) volume := by
      have heq : (fun y : ℝ => ‖v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) =
          fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2 := by
        ext y
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq]
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 h2
  have hint_cont : Continuous (fun s : ℝ =>
      ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    have h := b_continuous_l2_shift_integral hf hg
    have heq : (fun s : ℝ => ∫ y : ℝ, conj (u (xp.1 + (y + s))) *
        (v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)))) =
        fun s : ℝ => ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by
      ext s
      congr 1; ext y
      rw [add_assoc]
      ring
    rwa [heq] at h
  exact hpre.mul hint_cont

private lemma shiftCrossWigner_integrable (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Integrable (shiftCrossWigner u v xp) volume := by
  set C : ℝ := ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2
  have hdom : Integrable (fun s : ℝ => C * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul C
  refine hdom.mono' (shiftCrossWigner_continuous u v hu hv xp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have h := norm_shiftCrossWigner_le u v hu hv xp s
  have heq : -(s ^ 2) / 4 = -(1 / 4 : ℝ) * s ^ 2 := by ring
  rwa [heq] at h

private lemma integral_gauss_coherent_cross_eq (f1 f2 : Wavefunction) (hf1 : MemLp f1 2 volume) (hf2 : MemLp f2 2 volume)
    (xp : PhaseSpace) (c : ℝ) (hc : 0 < c) :
    (∫ u : ℝ, ∫ v : ℝ,
      Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
        conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
        (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)) =
    (2 * Real.pi : ℂ) *
      ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s) := by
  set ε : ℝ := 1 / (4 * Real.pi ^ 2 * c)
  have hε : 0 < ε := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf_add := b_memLp_add_left hf1 xp.1
  have hf_sub := b_memLp_sub_left hf2 xp.1
  have hf_add_sq : Integrable (fun y : ℝ => ‖f1 (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_add.aestronglyMeasurable).1 hf_add
  have hf_sub_sq : Integrable (fun y : ℝ => ‖f2 (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_sub.aestronglyMeasurable).1 hf_sub
  have hg_y : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖f1 (xp.1 + y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hf_add_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hf_add.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖f1 (xp.1 + y)‖)]
  have hg_y2 : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖f2 (xp.1 - y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hf_sub_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hf_sub.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖f2 (xp.1 - y)‖)]
  -- Step A: For fixed u, evaluate the v-integral via Fubini + fourierIntegral_gaussian.
  have hinner_v : ∀ u : ℝ,
      (∫ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)) =
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
        ∫ y1 : ℝ, ∫ y2 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by
    intro u
    have hrewrite : ∀ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) =
        ∫ y : ℝ × ℝ,
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) := by
      intro v
      have hc1 : conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) =
          ∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1)) := by
        rw [← integral_add_left_eq_self (fun t => conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) xp.1,
          ← integral_conj]
        congr 1; ext y1
        simp [map_mul]
      have hc2 : (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) =
          ∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2) := by
        have hsub : (fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2)) =
            fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + -y2)) * f2 (xp.1 + -y2) := by
          ext y2
          have harg : xp.1 - y2 = xp.1 + -y2 := sub_eq_add_neg xp.1 y2
          rw [harg]
        rw [hsub, integral_neg_eq_self (fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + y2)) * f2 (xp.1 + y2)),
          integral_add_left_eq_self (fun t => conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) xp.1]
      rw [hc1, hc2]
      have hmul : (∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1))) *
          (∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2)) =
          ∫ y : ℝ × ℝ,
            (coherent (xp.1 + u, xp.2 + v) (xp.1 + y.1) * conj (f1 (xp.1 + y.1))) *
            (conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y.2)) * f2 (xp.1 - y.2)) :=
        (integral_prod_mul (f := fun y1 => coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1)))
          (g := fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2))).symm
      rw [mul_assoc, hmul, ← integral_const_mul]
      congr 1; ext ⟨y1, y2⟩
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hre1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, b_rpow_neg_quarter_sq]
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
              conj (f1 (xp.1 + y1)) *
              (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ)) *
                f2 (xp.1 - y2)))
            = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
              (Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ))) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) := by ring
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) := by rw [hre1, hexp]
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by ring
    simp_rw [hrewrite]
    -- Joint integrability on ℝ × (ℝ × ℝ) for Fubini swap of v and (y1, y2)
    have hdom_vy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-ε * z.1 ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + z.2.1)‖) *
           (Real.exp (-((z.2.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - z.2.2)‖))) volume :=
      ((integrable_exp_neg_mul_sq hε).const_mul _).mul_prod ((hg_y u).mul_prod (hg_y2 u))
    have hmeas_vy : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          conj (f1 (xp.1 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) volume := by
      have m_c1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (f1 (xp.1 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have m_c2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => f2 (xp.1 - z.2.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving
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
          conj (f1 (xp.1 + z.2.1)) * f2 (xp.1 - z.2.2) *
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
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
          (((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by
      intro y
      have hfactor : (fun v : ℝ =>
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
          fun v : ℝ =>
            ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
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
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) *
            ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) * ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ))
            = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
              ((((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
                ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ)) *
                conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
                Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp_comb]
    simp_rw [hgauss_v]
    rw [integral_const_mul]
    congr 1
    have hint_y : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom : Integrable (fun y : ℝ × ℝ =>
          (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
          (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖)) volume :=
        (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (f1 (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => f2 (xp.1 - y.2)) volume :=
          hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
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
      have hprod_nn : 0 ≤ ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖ := by positivity
      calc
        Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
            ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp hprod_nn
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖) := by ring
    exact integral_prod _ hint_y
  simp_rw [hinner_v]
  rw [integral_const_mul]
  -- Step B: Shift y1 = s + y2, swap u inside (s, y2), and evaluate the u-Gaussian!
  have hshift_y1 : ∀ u : ℝ,
      (∫ y1 : ℝ, ∫ y2 : ℝ,
        ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
          Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
      ∫ sy : ℝ × ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) := by
    intro u
    -- Swap (y1, y2) -> (y2, y1), shift y1 = s + y2, then swap (y2, s) -> (s, y2)
    have hint_y12 : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom := (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (f1 (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => f2 (xp.1 - y.2)) volume :=
          hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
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
            ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp (by positivity)
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖) := by ring
    rw [integral_integral_swap hint_y12]
    have hshift : ∀ y2 : ℝ,
        (∫ y1 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
        ∫ s : ℝ,
          ((Real.exp (-((u - (y2 + s / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y2 + s)) * f2 (xp.1 - y2) *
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
    let φ := hf1.aestronglyMeasurable.mk f1
    have hφ : StronglyMeasurable φ := hf1.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : f1 =ᵐ[volume] φ := hf1.aestronglyMeasurable.ae_eq_mk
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
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      have hae_comp : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEStronglyMeasurable (fun sy : ℝ × ℝ => conj (f1 (xp.1 + sy.2 + sy.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add measurable_snd).add measurable_fst))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun sy : ℝ × ℝ => f2 (xp.1 - sy.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have mc1 : Continuous (fun sy : ℝ × ℝ =>
          ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
      have mc2 : Continuous (fun sy : ℝ × ℝ =>
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by fun_prop
      exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
    have hint_sy : Integrable (fun sy : ℝ × ℝ =>
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      refine ⟨hmeas_sy, ?_⟩
      rw [HasFiniteIntegral]
      have hle_enorm : ∀ sy : ℝ × ℝ,
          ‖((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))‖ₑ ≤
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2) := by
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
        have ham : ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖ ≤ (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖f1 (xp.1 + y + s)‖ - ‖f2 (xp.1 - y)‖)]
        have heprod : Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤
            Real.exp (-(s ^ 2) / 4) := by
          calc
            Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))
                ≤ 1 * Real.exp (-(s ^ 2) / 4) := mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-(s ^ 2) / 4) := one_mul _
        calc
          Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
              ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖
              = (Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))) *
                (‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖) := by ring
          _ ≤ Real.exp (-(s ^ 2) / 4) * ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) :=
                mul_le_mul heprod ham (by positivity) (Real.exp_pos _).le
      refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
      have hmeas_rhs : AEMeasurable (fun sy : ℝ × ℝ =>
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
        have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) := by
          have hae_comp : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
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
        have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖f2 (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
          (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal)
      change (∫⁻ sy : ℝ × ℝ,
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2) ∂(volume.prod volume)) < ⊤
      rw [lintegral_prod _ hmeas_rhs]
      set C12 : ℝ := ((∫ t : ℝ, ‖f1 t‖ ^ 2) + (∫ t : ℝ, ‖f2 t‖ ^ 2)) / 2
      have hinner_1 : ∀ s : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) =
          ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) * ENNReal.ofReal C12 := by
        intro s
        have hadd_s : MemLp (fun y : ℝ => f1 (xp.1 + y + s)) 2 volume := by
          have h := b_memLp_add_left hf1 (xp.1 + s)
          have heq : (fun y : ℝ => f1 (xp.1 + s + y)) = (fun y : ℝ => f1 (xp.1 + y + s)) := by
            ext y; congr 1; ring
          rwa [heq] at h
        have h1s : Integrable (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hadd_s.aestronglyMeasurable).1 hadd_s
        have hsum_int : Integrable (fun y : ℝ => (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) volume :=
          (h1s.add hf_sub_sq).div_const 2
        rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
          integral_div, integral_add h1s hf_sub_sq]
        have heq1 : (∫ y : ℝ, ‖f1 (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖f1 t‖ ^ 2 := by
          have heq : (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖f1 ((xp.1 + s) + y)‖ ^ 2 := by
            ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
          rw [heq, b_norm_sq_integral_add_left f1 (xp.1 + s)]
        rw [heq1, b_norm_sq_integral_sub_left f2 xp.1]
      simp_rw [hinner_1]
      rw [lintegral_mul_const _ (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 4)).measurable.ennreal_ofReal]
      have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
        have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        refine h0.congr (Filter.Eventually.of_forall fun s => ?_); dsimp only; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact (integral_prod_symm _ hint_sy).symm
  simp_rw [hshift_y1]
  -- Now swap u inside sy = (s, y2)!
  let φ := hf1.aestronglyMeasurable.mk f1
  have hφ : StronglyMeasurable φ := hf1.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f1 =ᵐ[volume] φ := hf1.aestronglyMeasurable.ae_eq_mk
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
        conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
    have hae_comp : (fun z : ℝ × (ℝ × ℝ) => f1 (xp.1 + z.2.2 + z.2.1)) =ᵐ[volume]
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
          conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
      have m1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (f1 (xp.1 + z.2.2 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add (measurable_snd.comp measurable_snd)).add
            (measurable_fst.comp measurable_snd)))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => f2 (xp.1 - z.2.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving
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
          conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))‖ₑ ≤
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖f2 (xp.1 - z.2.2)‖ ^ 2) / 2)) := by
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
      have ham : ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖ ≤ (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖f1 (xp.1 + y + s)‖ - ‖f2 (xp.1 - y)‖)]
      calc
        Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
            ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖
            = Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) * (‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖)) := by ring
        _ ≤ Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4) * ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul he2 ham (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
    have hm_rhs : AEMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖f2 (xp.1 - z.2.2)‖ ^ 2) / 2)))
        (volume.prod (volume.prod volume)) := by
      have m0 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)))
          (volume.prod (volume.prod volume)) :=
        (by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))).measurable.aemeasurable
      have m1 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_comp.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖f2 (xp.1 - z.2.2)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      exact m0.ennreal_ofReal.mul
        (((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-(z.2.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal))
    change (∫⁻ z : ℝ × (ℝ × ℝ), _ ∂(volume.prod (volume.prod volume))) < ⊤
    rw [lintegral_prod_symm _ hm_rhs]
    have hu_int : ∀ sy : ℝ × ℝ,
        (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2))) =
        ENNReal.ofReal (Real.sqrt Real.pi) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) := by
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
          ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
      have hae_sy : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_sy.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖f2 (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
        (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
        (((m1.add m2).div_const 2).ennreal_ofReal)
    rw [lintegral_const_mul'' _ hm_sy2, lintegral_prod _ hm_sy2]
    set C12 : ℝ := ((∫ t : ℝ, ‖f1 t‖ ^ 2) + (∫ t : ℝ, ‖f2 t‖ ^ 2)) / 2
    have hinner_1 : ∀ s : ℝ,
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
          ENNReal.ofReal ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) =
        ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) * ENNReal.ofReal C12 := by
      intro s
      have hadd_s : MemLp (fun y : ℝ => f1 (xp.1 + y + s)) 2 volume := by
        have h := b_memLp_add_left hf1 (xp.1 + s)
        have heq : (fun y : ℝ => f1 (xp.1 + s + y)) = (fun y : ℝ => f1 (xp.1 + y + s)) := by
          ext y; congr 1; ring
        rwa [heq] at h
      have h1s : Integrable (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hadd_s.aestronglyMeasurable).1 hadd_s
      have hsum_int : Integrable (fun y : ℝ => (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) volume :=
        (h1s.add hf_sub_sq).div_const 2
      rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
        integral_div, integral_add h1s hf_sub_sq]
      have heq1 : (∫ y : ℝ, ‖f1 (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖f1 t‖ ^ 2 := by
        have heq : (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖f1 ((xp.1 + s) + y)‖ ^ 2 := by
          ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
        rw [heq, b_norm_sq_integral_add_left f1 (xp.1 + s)]
      rw [heq1, b_norm_sq_integral_sub_left f2 xp.1]
    simp_rw [hinner_1]
    rw [lintegral_mul_const _ (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 4)).measurable.ennreal_ofReal]
    have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
      have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine h0.congr (Filter.Eventually.of_forall fun s => ?_); dsimp only; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [integral_integral_swap hint_usy]
  have hgauss_u : ∀ sy : ℝ × ℝ,
      (∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
      (Real.sqrt Real.pi : ℂ) *
        (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by
    intro ⟨s, y⟩
    have hfac : (fun u : ℝ =>
        ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
        fun u : ℝ =>
          ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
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
        conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
    have h1 := hint_usy.integral_prod_right
    have h2 : (fun sy : ℝ × ℝ => ∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
        fun sy : ℝ × ℝ => (Real.sqrt Real.pi : ℂ) *
          (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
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
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) ∂(volume.prod volume)) = _
  rw [hprod_sy]
  have hinner_s : ∀ s : ℝ,
      (∫ y : ℝ,
        ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s := by
    intro s
    unfold shiftCrossWigner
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
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))
          = (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) *
            conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) := by ring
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
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s)
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s := by ring
    _ = (2 * Real.pi : ℂ) * (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s) := by
          rw [hconst]; ring
    _ = (2 * Real.pi : ℂ) *
          ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s) := by
          congr 1
          rw [← integral_const_mul]
          congr 1; ext s
          simp [smul_eq_mul, mul_assoc]


private lemma b_inner_coherent_continuous (f : Wavefunction) (hf : MemLp f 2 volume) :
    Continuous (fun z : PhaseSpace => ∫ t : ℝ, conj (coherent z t) * f t) := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2)) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [sub_eq_add_neg] using h0.comp_sub_right z0.1
  have hbound_int : Integrable
      (fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2) volume :=
    ((hg.const_mul _).add hf2).div_const 2
  have hnhds : ∀ᶠ z : PhaseSpace in nhds z0, |z.1 - z0.1| < 1 := by
    have hopen : IsOpen {z : PhaseSpace | |z.1 - z0.1| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simp)
  refine continuousAt_of_dominated
    (bound := fun t : ℝ =>
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
        ‖f t‖ ^ 2) / 2)
    ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun z =>
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (b_coherent_continuous z).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · refine hnhds.mono fun z hz => Filter.Eventually.of_forall fun t => ?_
    simp only [norm_mul, Complex.norm_conj]
    have hsq : ‖coherent z t‖ ^ 2 ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hdx : (z.1 - z0.1) ^ 2 ≤ 1 := by
        have h1 : |z.1 - z0.1| ≤ 1 := le_of_lt hz
        rw [← sq_abs]
        nlinarith [abs_nonneg (z.1 - z0.1)]
      have hsplit : (t - z0.1) ^ 2 ≤ 2 * (t - z.1) ^ 2 + 2 * (z.1 - z0.1) ^ 2 := by
        nlinarith [sq_nonneg ((t - z.1) - (z.1 - z0.1))]
      nlinarith
    nlinarith [sq_nonneg (‖coherent z t‖ - ‖f t‖)]
  · refine Filter.Eventually.of_forall fun t => ?_
    have hc : Continuous (fun z : PhaseSpace => conj (coherent z t) * f t) := by
      unfold coherent; fun_prop
    exact hc.continuousAt

private lemma crossWigner_pointwise_bound_of_integrable (f1 f2 : Wavefunction)
    (hf1 : MemLp f1 2 volume) (hf2 : MemLp f2 2 volume) (xp : PhaseSpace)
    (huv_int : Integrable (fun uv : PhaseSpace =>
      Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) volume) :
    ‖shiftCrossWigner f1 f2 xp 0‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim : Filter.Tendsto
      (fun c : ℝ =>
        ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s))
      Filter.atTop (nhds (shiftCrossWigner f1 f2 xp 0)) := by
    have h0 := Real.tendsto_integral_gaussian_smul'
      (shiftCrossWigner_integrable f1 f2 hf1 hf2 xp)
      (shiftCrossWigner_continuous f1 f2 hf1 hf2 xp).continuousAt (v := (0 : ℝ))
    refine h0.congr fun c => ?_
    congr 1; ext s
    simp only [Module.finrank_self, Nat.cast_one, zero_sub, norm_neg, Real.norm_eq_abs]
    congr 2
    rw [show ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 by rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]]
  have hlim_norm : Filter.Tendsto
      (fun c : ℝ =>
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ / Real.pi)
      Filter.atTop (nhds (‖shiftCrossWigner f1 f2 xp 0‖ / Real.pi)) :=
    (hlim.norm).div_const Real.pi
  have hle_eventually : ∀ᶠ c : ℝ in Filter.atTop,
      ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c hc
    have hc' : 0 < c := hc
    have hEq := integral_gauss_coherent_cross_eq f1 f2 hf1 hf2 xp c hc'
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hnorm_eq :
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ =
        ‖∫ u : ℝ, ∫ v : ℝ,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ / (2 * Real.pi) := by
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
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ ≤
        (2 * Real.pi) *
          ∫ uv : PhaseSpace,
            Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
      have hc1_cont := b_inner_coherent_continuous f1 hf1
      have hc2_cont := b_inner_coherent_continuous f2 hf2
      have hbd_uv : ∀ uv : PhaseSpace,
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖ ≤
          (2 * Real.pi) *
            (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by
        intro uv
        simp only [norm_mul, Complex.norm_conj]
        have he1 : ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
          have : 0 ≤ 1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 := by positivity
          linarith
        have he2 : ‖Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [he2, mul_one]
        have hq_norm : ∀ (f : Wavefunction) (z : PhaseSpace),
            ‖∫ t : ℝ, conj (coherent z t) * f t‖ = Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f z) := by
          intro f z
          unfold pureHusimi
          rw [Real.sqrt_div (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
            Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2pi_pos)]
        rw [hq_norm f1, hq_norm f2]
        have h2pi_eq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt h2pi_pos.le
        have hprod_eq :
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) =
            (2 * Real.pi) *
              (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by
          calc
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))
                = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                  (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by ring
            _ = _ := by rw [h2pi_eq]
        calc
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2))) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))
              = ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
                ((2 * Real.pi) *
                  (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))) := by
                    rw [mul_assoc, hprod_eq]
          _ ≤ 1 * ((2 * Real.pi) *
                (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))) :=
                mul_le_mul_of_nonneg_right he1 (by positivity)
          _ = _ := one_mul _
      have hint_2d : Integrable (fun uv : PhaseSpace =>
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)) volume := by
        have hcont : Continuous (fun uv : PhaseSpace =>
            Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
              (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)) := by
          have hc1 : Continuous (fun uv : PhaseSpace =>
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t)) :=
            Complex.continuous_conj.comp (hc1_cont.comp ((continuous_const.add continuous_fst).prodMk
              (continuous_const.add continuous_snd)))
          have hc2 : Continuous (fun uv : PhaseSpace =>
              ∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t) :=
            hc2_cont.comp ((continuous_const.sub continuous_fst).prodMk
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
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖
            ≤ ∫ uv : PhaseSpace,
                ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
                  conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
                  (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ uv : PhaseSpace, (2 * Real.pi) *
              (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) :=
              integral_mono hint_2d.norm (huv_int.const_mul _) hbd_uv
        _ = (2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) :=
              integral_const_mul _ _
    calc
      ‖∫ u : ℝ, ∫ v : ℝ,
        Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ / (2 * Real.pi) / Real.pi
          ≤ ((2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) / (2 * Real.pi) / Real.pi := by
            gcongr
      _ = (1 / Real.pi) *
            ∫ uv : PhaseSpace,
              Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
            field_simp
  exact le_of_tendsto hlim_norm hle_eventually

private lemma b_sqrt_pureHusimi_eq (f : Wavefunction) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) =
      ‖∫ t : ℝ, conj (coherent xp t) * f t‖ / Real.sqrt (2 * Real.pi) := by
  unfold pureHusimi
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma b_sqrt_pureHusimi_sub_le {f g : Wavefunction}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t => f t - g t) xp) ≤
      Real.sqrt (pureHusimi f xp) + Real.sqrt (pureHusimi g xp) := by
  rw [b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have heq : (∫ t : ℝ, conj (coherent xp t) * (f t - g t)) =
      (∫ t : ℝ, conj (coherent xp t) * f t) - (∫ t : ℝ, conj (coherent xp t) * g t) := by
    have hmul : (fun t : ℝ => conj (coherent xp t) * (f t - g t)) =
        (fun t : ℝ => conj (coherent xp t) * f t - conj (coherent xp t) * g t) := by
      ext t; ring
    rw [hmul, integral_sub (b_integrable_conj_coherent_mul hf xp) (b_integrable_conj_coherent_mul hg xp)]
  rw [heq]
  exact norm_sub_le _ _

private lemma b_sqrt_pureHusimi_add_le {f g : Wavefunction}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t => f t + g t) xp) ≤
      Real.sqrt (pureHusimi f xp) + Real.sqrt (pureHusimi g xp) := by
  rw [b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have heq : (∫ t : ℝ, conj (coherent xp t) * (f t + g t)) =
      (∫ t : ℝ, conj (coherent xp t) * f t) + (∫ t : ℝ, conj (coherent xp t) * g t) := by
    have hmul : (fun t : ℝ => conj (coherent xp t) * (f t + g t)) =
        (fun t : ℝ => conj (coherent xp t) * f t + conj (coherent xp t) * g t) := by
      ext t; ring
    rw [hmul, integral_add (b_integrable_conj_coherent_mul hf xp) (b_integrable_conj_coherent_mul hg xp)]
  rw [heq]
  exact norm_add_le _ _

theorem OMA.solution :
    OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1.H1 := by
  intro ψ φ hψ hφ hQψ hQφ
  let u : Wavefunction := fun t => ψ t - φ t
  let v : Wavefunction := fun t => ψ t + φ t
  have hu : MemLp u 2 volume := hψ.sub hφ
  have hv : MemLp v 2 volume := hψ.add hφ
  have hQu : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi u xp)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace => Real.sqrt (pureHusimi u xp)) :=
      Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
    refine (hQψ.add hQφ).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact b_sqrt_pureHusimi_sub_le hψ hφ xp
  have hQv : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi v xp)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace => Real.sqrt (pureHusimi v xp)) :=
      Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
    refine (hQψ.add hQφ).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact b_sqrt_pureHusimi_add_le hψ hφ xp
  have hQu_fin : (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQu (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hQv_fin : (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQv (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hdouble_eq := b_lintegral_husimi_double_pair u v hu hv
  have hdouble_fin :
      (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ := by
    rw [hdouble_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hQu_fin hQv_fin)
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) := by
    have hqu_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
    have hqv_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
    have h4 : Continuous (fun z : PhaseSpace × PhaseSpace =>
        Real.sqrt (pureHusimi u (z.1.1 + z.2.1, z.1.2 + z.2.2)) *
          Real.sqrt (pureHusimi v (z.1.1 - z.2.1, z.1.2 - z.2.2))) :=
      (hqu_cont.comp (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)))).mul
      (hqv_cont.comp (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))
    exact h4.measurable.ennreal_ofReal.lintegral_prod_right'
  have hae_fin : ∀ᵐ xp : PhaseSpace ∂volume,
      (∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ :=
    ae_lt_top houter_meas hdouble_fin.ne
  have hpi : 0 < Real.pi := Real.pi_pos
  have hae_le : ∀ᵐ xp : PhaseSpace ∂volume,
      ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp| ≤
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
    filter_upwards [hae_fin] with xp hxp_fin
    have huv_cont : Continuous (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
      have hqu_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
      have hqv_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
      exact (hqu_cont.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))).mul
        (hqv_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    have huv_int : Integrable (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) volume := by
      refine ⟨huv_cont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ uv : PhaseSpace,
          ‖Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))‖ₑ) =
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
        refine lintegral_congr fun uv => ?_
        rw [Real.enorm_eq_ofReal (by positivity)]
      rwa [heq]
    have hpt1 : |pureWigner ψ xp - pureWigner φ xp| ≤ ‖shiftCrossWigner u v xp 0‖ / Real.pi := by
      rw [pureWigner_sub_eq_cross ψ φ hψ hφ xp, abs_div, abs_of_pos hpi]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpi.le
    have hpt := hpt1.trans (crossWigner_pointwise_bound_of_integrable u v hu hv xp huv_int)
    rw [← ofReal_integral_eq_lintegral_ofReal huv_int (Filter.Eventually.of_forall fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hlint_le :
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp|) ≤
        ENNReal.ofReal ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
          (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi)) := by
    calc
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp|)
          ≤ ∫⁻ xp : PhaseSpace,
              ENNReal.ofReal (1 / Real.pi) *
                ∫⁻ uv : PhaseSpace,
                  ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) :=
            lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (1 / Real.pi) *
            (ENNReal.ofReal (1 / 4 : ℝ) *
              ((∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) *
               (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp))))) := by
            rw [lintegral_const_mul _ houter_meas, hdouble_eq]
      _ = ENNReal.ofReal (1 / Real.pi) *
            (ENNReal.ofReal (1 / 4 : ℝ) *
              (ENNReal.ofReal (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
               ENNReal.ofReal (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hQu (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _),
              ← ofReal_integral_eq_lintegral_ofReal hQv (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
            (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi)) := by
            have hMu_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp) :=
              integral_nonneg fun _ => Real.sqrt_nonneg _
            have hMv_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp) :=
              integral_nonneg fun _ => Real.sqrt_nonneg _
            rw [← ENNReal.ofReal_mul hMu_nn, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 4),
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
            congr 1
            ring
  have hdiff_meas : AEStronglyMeasurable (fun xp : PhaseSpace => |pureWigner ψ xp - pureWigner φ xp|) volume :=
    (continuous_abs.comp_stronglyMeasurable
      ((b_pureWigner_stronglyMeasurable ψ hψ).sub (b_pureWigner_stronglyMeasurable φ hφ))).aestronglyMeasurable
  have hdiff_int : Integrable (fun xp : PhaseSpace => |pureWigner ψ xp - pureWigner φ xp|) volume := by
    refine ⟨hdiff_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hfin : (∫⁻ xp : PhaseSpace, ‖|pureWigner ψ xp - pureWigner φ xp|‖ₑ) =
        ∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp| := by
      refine lintegral_congr fun xp => ?_
      rw [Real.enorm_eq_ofReal (abs_nonneg _)]
    rw [hfin]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hdiff_int, ?_⟩
  have hMu_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have hMv_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have h1 : (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|) ≤
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
        (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hMv_le : (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) ≤
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) + (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)) := by
    calc
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp))
          ≤ ∫ xp : PhaseSpace, (Real.sqrt (pureHusimi ψ xp) + Real.sqrt (pureHusimi φ xp)) :=
            integral_mono hQv (hQψ.add hQφ) (fun xp => b_sqrt_pureHusimi_add_le hψ hφ xp)
      _ = (∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) + (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)) :=
            integral_add hQψ hQφ
  calc
    (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|)
        ≤ (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
            (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi) := h1
    _ ≤ (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
          ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) +
           (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp))) / (4 * Real.pi) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hMv_le hMu_nn
