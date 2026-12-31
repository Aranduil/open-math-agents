import OMAStatements.S_mo_298920_c2

namespace OMA.P_mo_298920_c2

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology

private noncomputable abbrev stdNorm : Measure ℝ := gaussianReal 0 1

private lemma stdNormPDF_eq (t : ℝ) :
    OMA.S_mo_298920_c2.stdNormPDF t = (√(2 * π))⁻¹ * exp (-(t ^ 2 / 2)) := by
  simp only [OMA.S_mo_298920_c2.stdNormPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    neg_div]

private lemma stdNormPDF_neg (t : ℝ) :
    OMA.S_mo_298920_c2.stdNormPDF (-t) = OMA.S_mo_298920_c2.stdNormPDF t := by
  simp [stdNormPDF_eq]

private lemma stdNormPDF_nonneg (t : ℝ) : 0 ≤ OMA.S_mo_298920_c2.stdNormPDF t := by
  rw [stdNormPDF_eq]; positivity

private lemma integrable_stdNormPDF : Integrable OMA.S_mo_298920_c2.stdNormPDF volume :=
  integrable_gaussianPDFReal 0 1

private lemma integral_stdNormPDF : ∫ t, OMA.S_mo_298920_c2.stdNormPDF t = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma hasDerivAt_neg_stdNormPDF (t : ℝ) :
    HasDerivAt (fun x => -OMA.S_mo_298920_c2.stdNormPDF x)
      (t * OMA.S_mo_298920_c2.stdNormPDF t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hq : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-(2 * t / 2)) t := (hp.div_const 2).neg
    convert hq using 1
    ring
  have h2 : HasDerivAt (fun x => -((√(2 * π))⁻¹ * exp (-(x ^ 2 / 2))))
      (-((√(2 * π))⁻¹ * (exp (-(t ^ 2 / 2)) * (-t)))) t :=
    (((hasDerivAt_exp _).comp t h1).const_mul _).neg
  convert h2 using 1
  · funext x; rw [stdNormPDF_eq]
  · rw [stdNormPDF_eq]; ring

private lemma hasDerivAt_neg_mul_stdNormPDF (t : ℝ) :
    HasDerivAt (fun x => -x * OMA.S_mo_298920_c2.stdNormPDF x)
      ((t ^ 2 - 1) * OMA.S_mo_298920_c2.stdNormPDF t) t := by
  have hφ : HasDerivAt OMA.S_mo_298920_c2.stdNormPDF
      (-(t * OMA.S_mo_298920_c2.stdNormPDF t)) t := by
    have h0 : HasDerivAt (fun x => -(-OMA.S_mo_298920_c2.stdNormPDF x))
        (-(t * OMA.S_mo_298920_c2.stdNormPDF t)) t := (hasDerivAt_neg_stdNormPDF t).neg
    have hfn : (fun x => -(-OMA.S_mo_298920_c2.stdNormPDF x)) = OMA.S_mo_298920_c2.stdNormPDF :=
      funext fun x => neg_neg _
    rw [hfn] at h0
    exact h0
  have h : HasDerivAt (fun x => -x * OMA.S_mo_298920_c2.stdNormPDF x)
      (-1 * OMA.S_mo_298920_c2.stdNormPDF t + -t * -(t * OMA.S_mo_298920_c2.stdNormPDF t)) t :=
    (hasDerivAt_id t).neg.mul hφ
  convert h using 1
  ring

private lemma tendsto_stdNormPDF_atTop :
    Tendsto OMA.S_mo_298920_c2.stdNormPDF atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun t : ℝ => (√(2 * π))⁻¹ * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹
  exact h2.congr fun t => (stdNormPDF_eq t).symm

private lemma tendsto_stdNormPDF_atBot :
    Tendsto OMA.S_mo_298920_c2.stdNormPDF atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => OMA.S_mo_298920_c2.stdNormPDF (-t)) atBot (𝓝 0) :=
    tendsto_stdNormPDF_atTop.comp tendsto_neg_atBot_atTop
  simpa [stdNormPDF_neg] using h

private lemma tendsto_mul_stdNormPDF_atTop :
    Tendsto (fun t : ℝ => t * OMA.S_mo_298920_c2.stdNormPDF t) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun t : ℝ => (t ^ 2 / 2) * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hcomp := h.comp hs
    exact hcomp.congr fun t => by simp [pow_one]
  have hbnd : ∀ᶠ t : ℝ in atTop,
      ‖t * OMA.S_mo_298920_c2.stdNormPDF t‖ ≤
        (2 * (√(2 * π))⁻¹) * ((t ^ 2 / 2) * exp (-(t ^ 2 / 2))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have hnn : 0 ≤ t * OMA.S_mo_298920_c2.stdNormPDF t := mul_nonneg ht0 (stdNormPDF_nonneg t)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, stdNormPDF_eq]
    have hle : t ≤ t ^ 2 := by nlinarith
    have he : 0 ≤ exp (-(t ^ 2 / 2)) := (exp_pos _).le
    have hc : 0 ≤ (√(2 * π))⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hc he)]
  refine squeeze_zero_norm' hbnd ?_
  simpa only [mul_zero] using h2.const_mul (2 * (√(2 * π))⁻¹)

private lemma tendsto_mul_stdNormPDF_atBot :
    Tendsto (fun t : ℝ => t * OMA.S_mo_298920_c2.stdNormPDF t) atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -((-t) * OMA.S_mo_298920_c2.stdNormPDF (-t))) atBot (𝓝 0) := by
    simpa using (tendsto_mul_stdNormPDF_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun t => ?_
  rw [stdNormPDF_neg]; ring

private lemma integrable_mul_stdNormPDF :
    Integrable (fun t : ℝ => t * OMA.S_mo_298920_c2.stdNormPDF t) volume := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := hmem.integrable one_le_two
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun x => by simp [gaussianPDF])] at hi
  refine hi.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [OMA.S_mo_298920_c2.stdNormPDF, gaussianPDF,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]

private lemma integrable_sq_stdNormPDF :
    Integrable (fun t : ℝ => t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t) volume := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    simpa [id_eq] using hmem.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun x => by simp [gaussianPDF])] at hi
  refine hi.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [OMA.S_mo_298920_c2.stdNormPDF, gaussianPDF,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]

private lemma integral_Ioi_mul_stdNormPDF (a : ℝ) :
    ∫ t in Set.Ioi a, t * OMA.S_mo_298920_c2.stdNormPDF t = OMA.S_mo_298920_c2.stdNormPDF a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
    (fun t _ => hasDerivAt_neg_stdNormPDF t)
    integrable_mul_stdNormPDF.integrableOn
    (by simpa using tendsto_stdNormPDF_atTop.neg)
  linarith

private lemma integral_Iic_mul_stdNormPDF (a : ℝ) :
    ∫ t in Set.Iic a, t * OMA.S_mo_298920_c2.stdNormPDF t = -OMA.S_mo_298920_c2.stdNormPDF a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := a)
    (fun t _ => hasDerivAt_neg_stdNormPDF t)
    integrable_mul_stdNormPDF.integrableOn
    (by simpa using tendsto_stdNormPDF_atBot.neg)
  linarith

private lemma integral_Ioi_stdNormPDF (a : ℝ) :
    ∫ t in Set.Ioi a, OMA.S_mo_298920_c2.stdNormPDF t = OMA.S_mo_298920_c2.stdNormCDF (-a) := by
  have h := integral_comp_neg_Iic (-a) OMA.S_mo_298920_c2.stdNormPDF
  simp only [neg_neg, stdNormPDF_neg] at h
  exact h.symm

private lemma stdNormCDF_add_neg (a : ℝ) :
    OMA.S_mo_298920_c2.stdNormCDF a + OMA.S_mo_298920_c2.stdNormCDF (-a) = 1 := by
  rw [← integral_Ioi_stdNormPDF a]
  rw [OMA.S_mo_298920_c2.stdNormCDF,
      ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          integrable_stdNormPDF.integrableOn integrable_stdNormPDF.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, integral_stdNormPDF]

private lemma integral_Ioi_sq_stdNormPDF (a : ℝ) :
    ∫ t in Set.Ioi a, t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t =
      a * OMA.S_mo_298920_c2.stdNormPDF a + OMA.S_mo_298920_c2.stdNormCDF (-a) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
    (fun t _ => hasDerivAt_neg_mul_stdNormPDF t)
    ((integrable_sq_stdNormPDF.sub integrable_stdNormPDF).integrableOn.congr_fun
      (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (by simpa using tendsto_mul_stdNormPDF_atTop.neg)
  have hsub : ∫ t in Set.Ioi a, (t ^ 2 - 1) * OMA.S_mo_298920_c2.stdNormPDF t =
      (∫ t in Set.Ioi a, t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t) -
      (∫ t in Set.Ioi a, OMA.S_mo_298920_c2.stdNormPDF t) := by
    rw [show (fun t : ℝ => (t ^ 2 - 1) * OMA.S_mo_298920_c2.stdNormPDF t) =
          (fun t => t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t - OMA.S_mo_298920_c2.stdNormPDF t)
          by funext t; ring]
    exact integral_sub integrable_sq_stdNormPDF.integrableOn integrable_stdNormPDF.integrableOn
  rw [hsub, integral_Ioi_stdNormPDF] at h
  linarith

private lemma integral_Iic_sq_stdNormPDF (a : ℝ) :
    ∫ t in Set.Iic a, t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t =
      -a * OMA.S_mo_298920_c2.stdNormPDF a + OMA.S_mo_298920_c2.stdNormCDF a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := a)
    (fun t _ => hasDerivAt_neg_mul_stdNormPDF t)
    ((integrable_sq_stdNormPDF.sub integrable_stdNormPDF).integrableOn.congr_fun
      (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Iic)
    (by simpa using tendsto_mul_stdNormPDF_atBot.neg)
  have hsub : ∫ t in Set.Iic a, (t ^ 2 - 1) * OMA.S_mo_298920_c2.stdNormPDF t =
      (∫ t in Set.Iic a, t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t) -
      (∫ t in Set.Iic a, OMA.S_mo_298920_c2.stdNormPDF t) := by
    rw [show (fun t : ℝ => (t ^ 2 - 1) * OMA.S_mo_298920_c2.stdNormPDF t) =
          (fun t => t ^ 2 * OMA.S_mo_298920_c2.stdNormPDF t - OMA.S_mo_298920_c2.stdNormPDF t)
          by funext t; ring]
    exact integral_sub integrable_sq_stdNormPDF.integrableOn integrable_stdNormPDF.integrableOn
  rw [hsub] at h
  rw [OMA.S_mo_298920_c2.stdNormCDF]
  linarith

private lemma integral_stdNorm_eq (f : ℝ → ℝ) :
    ∫ t, f t ∂stdNorm = ∫ t, f t * OMA.S_mo_298920_c2.stdNormPDF t := by
  rw [stdNorm, integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1; funext t; rw [smul_eq_mul, mul_comm]; rfl

private lemma stdNorm_abs_add (α : ℝ) :
    ∫ w, |w + α| ∂stdNorm =
      α * (OMA.S_mo_298920_c2.stdNormCDF α - OMA.S_mo_298920_c2.stdNormCDF (-α)) +
      2 * OMA.S_mo_298920_c2.stdNormPDF α := by
  rw [integral_stdNorm_eq]
  have hi : Integrable (fun w : ℝ => |w + α| * OMA.S_mo_298920_c2.stdNormPDF w) volume := by
    refine ((integrable_mul_stdNormPDF.norm).add (integrable_stdNormPDF.const_mul |α|)).mono' ?_ ?_
    · exact ((continuous_abs.comp (continuous_id.add continuous_const)).measurable.mul
        (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
    · filter_upwards with w
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (stdNormPDF_nonneg w)),
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormPDF_nonneg w)]
      calc |w + α| * OMA.S_mo_298920_c2.stdNormPDF w
          ≤ (|w| + |α|) * OMA.S_mo_298920_c2.stdNormPDF w :=
            mul_le_mul_of_nonneg_right (abs_add_le w α) (stdNormPDF_nonneg w)
        _ = |w| * OMA.S_mo_298920_c2.stdNormPDF w + |α| * OMA.S_mo_298920_c2.stdNormPDF w := by ring
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := -α),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hL : ∫ w in Set.Iic (-α), |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
      OMA.S_mo_298920_c2.stdNormPDF α - α * OMA.S_mo_298920_c2.stdNormCDF (-α) := by
    have hcon : ∫ w in Set.Iic (-α), |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
        ∫ w in Set.Iic (-α),
          (-(w * OMA.S_mo_298920_c2.stdNormPDF w) - α * OMA.S_mo_298920_c2.stdNormPDF w) := by
      refine setIntegral_congr_fun measurableSet_Iic fun w hw => ?_
      have hle : w + α ≤ 0 := by linarith [Set.mem_Iic.mp hw]
      rw [abs_of_nonpos hle]; ring
    have hs1 : IntegrableOn (fun w : ℝ => -(w * OMA.S_mo_298920_c2.stdNormPDF w)) (Set.Iic (-α)) volume :=
      integrable_mul_stdNormPDF.neg.integrableOn
    have hs2 : IntegrableOn (fun w : ℝ => α * OMA.S_mo_298920_c2.stdNormPDF w) (Set.Iic (-α)) volume :=
      (integrable_stdNormPDF.const_mul α).integrableOn
    rw [hcon, integral_sub hs1 hs2,
        integral_neg, integral_const_mul, integral_Iic_mul_stdNormPDF, stdNormPDF_neg]
    rw [OMA.S_mo_298920_c2.stdNormCDF]; ring
  have hR : ∫ w in Set.Ioi (-α), |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
      OMA.S_mo_298920_c2.stdNormPDF α + α * OMA.S_mo_298920_c2.stdNormCDF α := by
    have hcon : ∫ w in Set.Ioi (-α), |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
        ∫ w in Set.Ioi (-α),
          (w * OMA.S_mo_298920_c2.stdNormPDF w + α * OMA.S_mo_298920_c2.stdNormPDF w) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hge : 0 ≤ w + α := by linarith [Set.mem_Ioi.mp hw]
      rw [abs_of_nonneg hge]; ring
    rw [hcon, integral_add integrable_mul_stdNormPDF.integrableOn
          (integrable_stdNormPDF.const_mul α).integrableOn,
        integral_const_mul, integral_Ioi_mul_stdNormPDF, integral_Ioi_stdNormPDF,
        neg_neg, stdNormPDF_neg]
  rw [hL, hR]; ring

private lemma stdNorm_mul_abs_add (α : ℝ) :
    ∫ w, w * |w + α| ∂stdNorm =
      OMA.S_mo_298920_c2.stdNormCDF α - OMA.S_mo_298920_c2.stdNormCDF (-α) := by
  rw [integral_stdNorm_eq]
  have hi : Integrable (fun w : ℝ => w * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w) volume := by
    refine (integrable_sq_stdNormPDF.add (integrable_mul_stdNormPDF.norm.const_mul |α|)).mono' ?_ ?_
    · exact ((continuous_id.mul (continuous_abs.comp (continuous_id.add continuous_const))).measurable.mul
        (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
    · filter_upwards with w
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (stdNormPDF_nonneg w),
          abs_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormPDF_nonneg w)]
      calc |w| * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w
          ≤ |w| * (|w| + |α|) * OMA.S_mo_298920_c2.stdNormPDF w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le w α) (abs_nonneg w))
              (stdNormPDF_nonneg w)
        _ = w ^ 2 * OMA.S_mo_298920_c2.stdNormPDF w +
              |α| * (|w| * OMA.S_mo_298920_c2.stdNormPDF w) := by
            have : |w| * |w| = w ^ 2 := by rw [← sq, sq_abs]
            nlinarith [stdNormPDF_nonneg w]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := -α),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hL : ∫ w in Set.Iic (-α), w * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
      -OMA.S_mo_298920_c2.stdNormCDF (-α) := by
    have hcon : ∫ w in Set.Iic (-α), w * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
        ∫ w in Set.Iic (-α),
          (-(w ^ 2 * OMA.S_mo_298920_c2.stdNormPDF w) -
            α * (w * OMA.S_mo_298920_c2.stdNormPDF w)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun w hw => ?_
      have hle : w + α ≤ 0 := by linarith [Set.mem_Iic.mp hw]
      rw [abs_of_nonpos hle]; ring
    have hs1 : IntegrableOn (fun w : ℝ => -(w ^ 2 * OMA.S_mo_298920_c2.stdNormPDF w)) (Set.Iic (-α)) volume :=
      integrable_sq_stdNormPDF.neg.integrableOn
    have hs2 : IntegrableOn (fun w : ℝ => α * (w * OMA.S_mo_298920_c2.stdNormPDF w)) (Set.Iic (-α)) volume :=
      (integrable_mul_stdNormPDF.const_mul α).integrableOn
    rw [hcon, integral_sub hs1 hs2,
        integral_neg, integral_const_mul, integral_Iic_sq_stdNormPDF, integral_Iic_mul_stdNormPDF,
        stdNormPDF_neg]
    ring
  have hR : ∫ w in Set.Ioi (-α), w * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
      OMA.S_mo_298920_c2.stdNormCDF α := by
    have hcon : ∫ w in Set.Ioi (-α), w * |w + α| * OMA.S_mo_298920_c2.stdNormPDF w =
        ∫ w in Set.Ioi (-α),
          (w ^ 2 * OMA.S_mo_298920_c2.stdNormPDF w +
            α * (w * OMA.S_mo_298920_c2.stdNormPDF w)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hge : 0 ≤ w + α := by linarith [Set.mem_Ioi.mp hw]
      rw [abs_of_nonneg hge]; ring
    rw [hcon, integral_add integrable_sq_stdNormPDF.integrableOn
          (integrable_mul_stdNormPDF.const_mul α).integrableOn,
        integral_const_mul, integral_Ioi_sq_stdNormPDF, integral_Ioi_mul_stdNormPDF,
        neg_neg, stdNormPDF_neg]
    ring
  rw [hL, hR]; ring

private lemma memLp_stdNorm_id : MemLp (id : ℝ → ℝ) 2 stdNorm := memLp_id_gaussianReal 2

private lemma integral_stdNorm_id : ∫ w, w ∂stdNorm = 0 := by
  simp [stdNorm, integral_id_gaussianReal]

private lemma map_pair_rot (m₀ m₁ : ℝ) (v₀ v₁ : ℝ≥0) (hv : (v₀ : ℝ) + v₁ ≠ 0) :
    let θ := √((v₀ : ℝ) + v₁)
    let c := √(v₀ : ℝ) / θ
    let s := √(v₁ : ℝ) / θ
    let T : ℝ × ℝ → ℝ × ℝ := fun p =>
      (m₀ + √(v₀ : ℝ) * (c * p.1 - s * p.2), m₁ + √(v₁ : ℝ) * (-s * p.1 - c * p.2))
    (stdNorm.prod stdNorm).map T = (gaussianReal m₀ v₀).prod (gaussianReal m₁ v₁) := by
  intro θ c s T
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s, θ]
    rw [div_pow, div_pow, sq_sqrt (NNReal.coe_nonneg v₀), sq_sqrt (NNReal.coe_nonneg v₁),
        sq_sqrt (by positivity : (0 : ℝ) ≤ (v₀ : ℝ) + v₁)]
    field_simp [hv]
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1 - s * p.2, -s * p.1 - c * p.2)
  have hR_map : (stdNorm.prod stdNorm).map R = stdNorm.prod stdNorm := by
    have hR_meas : Measurable R := by fun_prop
    have hinv : ∀ p, R (R p) = p := fun p => by
      apply Prod.ext
      · calc c * (c * p.1 - s * p.2) - s * (-s * p.1 - c * p.2)
            = (c ^ 2 + s ^ 2) * p.1 := by ring
          _ = p.1 := by rw [hcs, one_mul]
      · calc -s * (c * p.1 - s * p.2) - c * (-s * p.1 - c * p.2)
            = (c ^ 2 + s ^ 2) * p.2 := by ring
          _ = p.2 := by rw [hcs, one_mul]
    have hpdf_eq : stdNorm.prod stdNorm =
        (volume.prod volume).withDensity (fun p =>
          ENNReal.ofReal (OMA.S_mo_298920_c2.stdNormPDF p.1 * OMA.S_mo_298920_c2.stdNormPDF p.2)) := by
      rw [stdNorm, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
      congr 1; funext p
      simp [gaussianPDF, OMA.S_mo_298920_c2.stdNormPDF,
            ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)]
    let LR : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := R
        map_add' := fun p q => by ext <;> dsimp [R] <;> ring
        map_smul' := fun r p => by ext <;> dsimp [R] <;> ring }
    have hmp : MeasurePreserving R (volume.prod volume) (volume.prod volume) := by
      refine ⟨hR_meas, ?_⟩
      ext A hA
      rw [Measure.map_apply hR_meas hA]
      have hpre : R ⁻¹' A = LR '' A := by
        ext p; constructor
        · intro hp; exact ⟨R p, hp, hinv p⟩
        · rintro ⟨q, hq, rfl⟩; simpa [LR, hinv q] using hq
      rw [hpre, ← Measure.volume_eq_prod ℝ ℝ, Measure.addHaar_image_linearMap]
      have hd : LinearMap.det LR = -1 := by
        let B := Module.Basis.finTwoProd ℝ
        rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
        simp [B, LinearMap.toMatrix_apply, LR, R]
        linarith
      rw [hd]; simp
    have hpdf : ∀ p : ℝ × ℝ,
        OMA.S_mo_298920_c2.stdNormPDF (R p).1 * OMA.S_mo_298920_c2.stdNormPDF (R p).2 =
        OMA.S_mo_298920_c2.stdNormPDF p.1 * OMA.S_mo_298920_c2.stdNormPDF p.2 := fun p => by
      simp only [stdNormPDF_eq, R]
      have hl : (√(2 * π))⁻¹ * exp (-((c * p.1 - s * p.2) ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * exp (-((-s * p.1 - c * p.2) ^ 2 / 2))) =
            ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            exp (-(((c * p.1 - s * p.2) ^ 2 + (-s * p.1 - c * p.2) ^ 2) / 2)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      have hr : (√(2 * π))⁻¹ * exp (-(p.1 ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * exp (-(p.2 ^ 2 / 2))) =
            ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      rw [hl, hr]
      have hquad : (c * p.1 - s * p.2) ^ 2 + (-s * p.1 - c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        calc (c * p.1 - s * p.2) ^ 2 + (-s * p.1 - c * p.2) ^ 2
            = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
          _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]
      rw [hquad]
    ext A hA
    rw [Measure.map_apply hR_meas hA, hpdf_eq,
        withDensity_apply _ (hR_meas hA), withDensity_apply _ hA]
    rw [← lintegral_indicator (hR_meas hA), ← lintegral_indicator hA]
    have hcomp := hmp.lintegral_comp (f := A.indicator fun p =>
      ENNReal.ofReal (OMA.S_mo_298920_c2.stdNormPDF p.1 * OMA.S_mo_298920_c2.stdNormPDF p.2))
      ((ENNReal.measurable_ofReal.comp ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
        ((measurable_gaussianPDFReal 0 1).comp measurable_snd))).indicator hA)
    rw [← hcomp]
    congr 1; funext p
    by_cases hp : R p ∈ A
    · simp [Set.indicator_of_mem, hp, hpdf p]
    · simp [Set.indicator_of_notMem, hp]
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map (fun z => m₀ + √(v₀ : ℝ) * z) (fun z => m₁ + √(v₁ : ℝ) * z)
  have hT : T = S ∘ R := rfl
  rw [hT, ← Measure.map_map (by fun_prop) (by fun_prop), hR_map]
  rw [← Measure.map_prod_map stdNorm stdNorm (by fun_prop) (by fun_prop)]
  congr 1
  · have hf : (fun z : ℝ => m₀ + √(v₀ : ℝ) * z) = (fun x => m₀ + x) ∘ (fun z => √(v₀ : ℝ) * z) := rfl
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), stdNorm,
        gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [sq_sqrt (NNReal.coe_nonneg v₀)]
  · have hf : (fun z : ℝ => m₁ + √(v₁ : ℝ) * z) = (fun x => m₁ + x) ∘ (fun z => √(v₁ : ℝ) * z) := rfl
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), stdNorm,
        gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [sq_sqrt (NNReal.coe_nonneg v₁)]

private lemma max_eq_half (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma clark_two (m₀ m₁ : ℝ) (v₀ v₁ : ℝ≥0) :
    let μ := (gaussianReal m₀ v₀).prod (gaussianReal m₁ v₁)
    (∫ p, max p.1 p.2 ∂μ = OMA.S_mo_298920_c2.clarkMean m₀ m₁ v₀ v₁) ∧
    (variance (fun p : ℝ × ℝ => max p.1 p.2) μ = OMA.S_mo_298920_c2.clarkVar m₀ m₁ v₀ v₁) := by
  intro μ
  by_cases hv : (v₀ : ℝ) + v₁ = 0
  · have hv0 : v₀ = 0 :=
      NNReal.coe_eq_zero.mp (le_antisymm (by linarith [NNReal.coe_nonneg v₁]) (NNReal.coe_nonneg v₀))
    have hv1 : v₁ = 0 :=
      NNReal.coe_eq_zero.mp (le_antisymm (by linarith [NNReal.coe_nonneg v₀]) (NNReal.coe_nonneg v₁))
    subst hv0; subst hv1
    have hμ : μ = Measure.dirac (m₀, m₁) := by
      simp [μ, gaussianReal_zero_var, Measure.dirac_prod_dirac]
    rw [hμ, integral_dirac, variance_dirac]
    simp [OMA.S_mo_298920_c2.clarkMean, OMA.S_mo_298920_c2.clarkVar]
  · set θ := √((v₀ : ℝ) + v₁)
    set α := (m₀ - m₁) / θ
    set c := √(v₀ : ℝ) / θ
    set s := √(v₁ : ℝ) / θ
    have hθp : 0 < θ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hv))
    have hθne : θ ≠ 0 := hθp.ne'
    have hθsq : θ ^ 2 = (v₀ : ℝ) + v₁ := sq_sqrt (by positivity)
    set T : ℝ × ℝ → ℝ × ℝ := fun p =>
      (m₀ + √(v₀ : ℝ) * (c * p.1 - s * p.2), m₁ + √(v₁ : ℝ) * (-s * p.1 - c * p.2))
    have hmap : (stdNorm.prod stdNorm).map T = μ := map_pair_rot m₀ m₁ v₀ v₁ hv
    set g : ℝ × ℝ → ℝ := fun p => max (T p).1 (T p).2
    set γ : ℝ := √((v₀ : ℝ) * v₁) / θ
    have hdiff : ∀ p : ℝ × ℝ, (T p).1 - (T p).2 = θ * (p.1 + α) := fun p => by
      dsimp only [T, c, s, α]
      have h1 : √(v₀ : ℝ) * (√(v₀ : ℝ) / θ) = (v₀ : ℝ) / θ := by
        rw [← mul_div_assoc, mul_self_sqrt (NNReal.coe_nonneg v₀)]
      have h2 : √(v₁ : ℝ) * (√(v₁ : ℝ) / θ) = (v₁ : ℝ) / θ := by
        rw [← mul_div_assoc, mul_self_sqrt (NNReal.coe_nonneg v₁)]
      have h4 : (v₀ : ℝ) / θ + (v₁ : ℝ) / θ = θ := by
        rw [← add_div, div_eq_iff hθne, ← sq]; exact hθsq.symm
      calc m₀ + √(v₀ : ℝ) * (√(v₀ : ℝ) / θ * p.1 - √(v₁ : ℝ) / θ * p.2) -
            (m₁ + √(v₁ : ℝ) * (-(√(v₁ : ℝ) / θ) * p.1 - √(v₀ : ℝ) / θ * p.2))
          = (m₀ - m₁) +
            (√(v₀ : ℝ) * (√(v₀ : ℝ) / θ) + √(v₁ : ℝ) * (√(v₁ : ℝ) / θ)) * p.1 := by ring
        _ = (m₀ - m₁) + θ * p.1 := by rw [h1, h2, h4]
        _ = θ * (p.1 + (m₀ - m₁) / θ) := by field_simp [hθne]; ring
    have hsum_xy : ∀ p : ℝ × ℝ, (T p).1 + (T p).2 =
        (m₀ + m₁) + (((v₀ : ℝ) - v₁) / θ) * p.1 - 2 * γ * p.2 := fun p => by
      dsimp only [T, c, s, γ]
      have h1 : √(v₀ : ℝ) * (√(v₀ : ℝ) / θ) = (v₀ : ℝ) / θ := by
        rw [← mul_div_assoc, mul_self_sqrt (NNReal.coe_nonneg v₀)]
      have h2 : √(v₁ : ℝ) * (√(v₁ : ℝ) / θ) = (v₁ : ℝ) / θ := by
        rw [← mul_div_assoc, mul_self_sqrt (NNReal.coe_nonneg v₁)]
      have h3 : √(v₀ : ℝ) * √(v₁ : ℝ) = √((v₀ : ℝ) * v₁) :=
        (Real.sqrt_mul (NNReal.coe_nonneg v₀) _).symm
      calc m₀ + √(v₀ : ℝ) * (√(v₀ : ℝ) / θ * p.1 - √(v₁ : ℝ) / θ * p.2) +
            (m₁ + √(v₁ : ℝ) * (-(√(v₁ : ℝ) / θ) * p.1 - √(v₀ : ℝ) / θ * p.2))
          = (m₀ + m₁) + (√(v₀ : ℝ) * (√(v₀ : ℝ) / θ) - √(v₁ : ℝ) * (√(v₁ : ℝ) / θ)) * p.1 -
            2 * (√(v₀ : ℝ) * √(v₁ : ℝ) / θ) * p.2 := by ring
        _ = (m₀ + m₁) + ((v₀ : ℝ) - v₁) / θ * p.1 - 2 * (√((v₀ : ℝ) * v₁) / θ) * p.2 := by
            rw [h1, h2, h3, sub_div]
    have hg_eq : ∀ p : ℝ × ℝ, g p =
        (m₀ + m₁) / 2 + (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1 - γ * p.2 + (θ / 2) * |p.1 + α| :=
      fun p => by
        dsimp only [g]
        rw [max_eq_half, hsum_xy p, hdiff p, abs_mul, abs_of_pos hθp]; ring
    have hP1 : ∀ f : ℝ → ℝ, Integrable f stdNorm →
        Integrable (fun p : ℝ × ℝ => f p.1) (stdNorm.prod stdNorm) :=
      fun f hf => hf.comp_fst stdNorm
    have hP2 : ∀ f : ℝ → ℝ, Integrable f stdNorm →
        Integrable (fun p : ℝ × ℝ => f p.2) (stdNorm.prod stdNorm) :=
      fun f hf => hf.comp_snd stdNorm
    have hI_w : Integrable (fun w : ℝ => w) stdNorm := memLp_stdNorm_id.integrable one_le_two
    have hI_w2 : Integrable (fun w : ℝ => w ^ 2) stdNorm := memLp_stdNorm_id.integrable_sq
    have hI_abs : Integrable (fun w : ℝ => |w + α|) stdNorm :=
      (hI_w.add (integrable_const α)).abs
    have hI_wabs : Integrable (fun w : ℝ => w * |w + α|) stdNorm := by
      refine (hI_w2.add (hI_w.norm.const_mul |α|)).mono' (by fun_prop) ?_
      filter_upwards with w
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
      nlinarith [abs_add_le w α, abs_nonneg w, sq_abs w]
    have hT_meas : Measurable T := by fun_prop
    have hmax_meas : Measurable (fun p : ℝ × ℝ => max p.1 p.2) := by fun_prop
    have hmean : ∫ p, max p.1 p.2 ∂μ = OMA.S_mo_298920_c2.clarkMean m₀ m₁ v₀ v₁ := by
      rw [← hmap, integral_map hT_meas.aemeasurable hmax_meas.aestronglyMeasurable]
      change ∫ p, g p ∂(stdNorm.prod stdNorm) = _
      have heq : ∫ p, g p ∂(stdNorm.prod stdNorm) =
          ∫ p, (((m₀ + m₁) / 2 + (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1) - γ * p.2 +
            (θ / 2) * |p.1 + α|) ∂(stdNorm.prod stdNorm) := by
        congr 1; funext p; exact hg_eq p
      have hI1 : Integrable (fun p : ℝ × ℝ => (m₀ + m₁) / 2) (stdNorm.prod stdNorm) :=
        integrable_const _
      have hI2 : Integrable (fun p : ℝ × ℝ => (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1)
          (stdNorm.prod stdNorm) := (hP1 _ hI_w).const_mul _
      have hI3 : Integrable (fun p : ℝ × ℝ => γ * p.2) (stdNorm.prod stdNorm) :=
        (hP2 _ hI_w).const_mul _
      have hI4 : Integrable (fun p : ℝ × ℝ => (θ / 2) * |p.1 + α|) (stdNorm.prod stdNorm) :=
        (hP1 _ hI_abs).const_mul _
      have hI12 : Integrable (fun p : ℝ × ℝ => (m₀ + m₁) / 2 + (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1)
          (stdNorm.prod stdNorm) := hI1.add hI2
      have hI123 : Integrable (fun p : ℝ × ℝ => (m₀ + m₁) / 2 + (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1 - γ * p.2)
          (stdNorm.prod stdNorm) := hI12.sub hI3
      rw [heq, integral_add hI123 hI4, integral_sub hI12 hI3, integral_add hI1 hI2]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
                 integral_prod _ (hP1 _ hI_w), integral_prod _ (hP2 _ hI_w),
                 integral_prod _ (hP1 _ hI_abs), integral_stdNorm_id, stdNorm_abs_add α,
                 mul_zero, add_zero, sub_zero]
      have hcdf := stdNormCDF_add_neg α
      simp only [OMA.S_mo_298920_c2.clarkMean, if_neg hv]
      have hθα : θ * α = m₀ - m₁ := by dsimp [α]; field_simp [hθne]
      linear_combination -(m₀ + m₁) / 2 * hcdf +
        (OMA.S_mo_298920_c2.stdNormCDF α - OMA.S_mo_298920_c2.stdNormCDF (-α)) / 2 * hθα
    have hE2_X : ∀ (m : ℝ) (v : ℝ≥0), ∫ x, x ^ 2 ∂(gaussianReal m v) = m ^ 2 + v := fun m v => by
      have hv' := variance_id_gaussianReal (μ := m) (v := v)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv'
      simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hv'
      linarith
    have hmem_max : MemLp (fun p : ℝ × ℝ => max p.1 p.2) 2 μ := by
      rw [← hmap, memLp_map_measure_iff hmax_meas.aestronglyMeasurable hT_meas.aemeasurable]
      change MemLp g 2 (stdNorm.prod stdNorm)
      have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 (stdNorm.prod stdNorm) :=
        memLp_stdNorm_id.comp_fst stdNorm
      have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (stdNorm.prod stdNorm) :=
        memLp_stdNorm_id.comp_snd stdNorm
      have h3 : MemLp (fun p : ℝ × ℝ => |p.1 + α|) 2 (stdNorm.prod stdNorm) :=
        (h1.add (memLp_const α)).abs
      have he : g = fun p => (m₀ + m₁) / 2 + (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1 - γ * p.2 +
          (θ / 2) * |p.1 + α| := funext hg_eq
      rw [he]
      have hm1 : MemLp (fun _ : ℝ × ℝ => (m₀ + m₁) / 2) 2 (stdNorm.prod stdNorm) :=
        memLp_const ((m₀ + m₁) / 2)
      have hm2 : MemLp (fun p : ℝ × ℝ => (((v₀ : ℝ) - v₁) / (2 * θ)) * p.1) 2
          (stdNorm.prod stdNorm) := h1.const_mul (((v₀ : ℝ) - v₁) / (2 * θ))
      have hm3 : MemLp (fun p : ℝ × ℝ => γ * p.2) 2 (stdNorm.prod stdNorm) :=
        h2.const_mul γ
      have hm4 : MemLp (fun p : ℝ × ℝ => (θ / 2) * |p.1 + α|) 2 (stdNorm.prod stdNorm) :=
        h3.const_mul (θ / 2)
      exact ((hm1.add hm2).sub hm3).add hm4
    have hsq_int : ∫ p, (max p.1 p.2) ^ 2 ∂μ =
        (m₀ ^ 2 + (v₀ : ℝ)) * OMA.S_mo_298920_c2.stdNormCDF α +
        (m₁ ^ 2 + (v₁ : ℝ)) * OMA.S_mo_298920_c2.stdNormCDF (-α) +
        (m₀ + m₁) * θ * OMA.S_mo_298920_c2.stdNormPDF α := by
      have h_xy2 : ∫ p, ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂μ = (m₀ ^ 2 + v₀ + m₁ ^ 2 + v₁) / 2 := by
        have hix : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ :=
          (memLp_id_gaussianReal 2).integrable_sq.comp_fst _
        have hiy : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ :=
          (memLp_id_gaussianReal 2).integrable_sq.comp_snd _
        rw [integral_div, integral_add hix hiy, integral_prod _ hix, integral_prod _ hiy]
        simp only [integral_const, probReal_univ, one_smul, hE2_X]; ring
      have h_cross : ∫ p, (p.1 + p.2) * |p.1 - p.2| / 2 ∂μ =
          ((m₀ ^ 2 - m₁ ^ 2 + (v₀ : ℝ) - v₁) *
            (OMA.S_mo_298920_c2.stdNormCDF α - OMA.S_mo_298920_c2.stdNormCDF (-α)) +
           2 * (m₀ + m₁) * θ * OMA.S_mo_298920_c2.stdNormPDF α) / 2 := by
        rw [← hmap, integral_map hT_meas.aemeasurable (by fun_prop), integral_div]
        have heq : (fun p : ℝ × ℝ => ((T p).1 + (T p).2) * |(T p).1 - (T p).2|) =
            (fun p => ((m₀ + m₁) * θ) * |p.1 + α| + ((v₀ : ℝ) - v₁) * (p.1 * |p.1 + α|) -
              (2 * γ * θ) * (p.2 * |p.1 + α|)) := by
          funext p; rw [hsum_xy p, hdiff p, abs_mul, abs_of_pos hθp]; field_simp [hθne]
        have hI_prod : Integrable (fun p : ℝ × ℝ => p.2 * |p.1 + α|) (stdNorm.prod stdNorm) :=
          (hI_abs.mul_prod hI_w).congr (Filter.Eventually.of_forall fun p => by simp [mul_comm])
        have hC1 : Integrable (fun p : ℝ × ℝ => ((m₀ + m₁) * θ) * |p.1 + α|)
            (stdNorm.prod stdNorm) := (hP1 _ hI_abs).const_mul _
        have hC2 : Integrable (fun p : ℝ × ℝ => ((v₀ : ℝ) - v₁) * (p.1 * |p.1 + α|))
            (stdNorm.prod stdNorm) := (hP1 _ hI_wabs).const_mul _
        have hC3 : Integrable (fun p : ℝ × ℝ => (2 * γ * θ) * (p.2 * |p.1 + α|))
            (stdNorm.prod stdNorm) := hI_prod.const_mul _
        have hC12 : Integrable (fun p : ℝ × ℝ =>
            ((m₀ + m₁) * θ) * |p.1 + α| + ((v₀ : ℝ) - v₁) * (p.1 * |p.1 + α|))
            (stdNorm.prod stdNorm) := hC1.add hC2
        rw [heq, integral_sub hC12 hC3, integral_add hC1 hC2]
        have hprod_zero : ∫ p : ℝ × ℝ, p.2 * |p.1 + α| ∂(stdNorm.prod stdNorm) = 0 := by
          rw [integral_prod _ hI_prod]
          simp only [integral_mul_const, integral_stdNorm_id, zero_mul, integral_zero]
        simp only [integral_const_mul,
                   integral_prod _ (hP1 _ hI_abs), integral_prod _ (hP1 _ hI_wabs),
                   hprod_zero, integral_const, probReal_univ, one_smul,
                   stdNorm_abs_add α, stdNorm_mul_abs_add α, mul_zero, sub_zero]
        have hθα : θ * α = m₀ - m₁ := by dsimp [α]; field_simp [hθne]
        congr 1
        linear_combination (m₀ + m₁) *
          (OMA.S_mo_298920_c2.stdNormCDF α - OMA.S_mo_298920_c2.stdNormCDF (-α)) * hθα
      have hi1 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2) μ :=
        (((memLp_id_gaussianReal 2).integrable_sq.comp_fst _).add
         ((memLp_id_gaussianReal 2).integrable_sq.comp_snd _)).div_const 2
      have hi2 : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) * |p.1 - p.2| / 2) μ := by
        have h1 : Integrable (fun p : ℝ × ℝ => (max p.1 p.2) ^ 2) μ := hmem_max.integrable_sq
        refine (h1.sub hi1).congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Pi.sub_apply]
        rcases le_total p.1 p.2 with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      have he : (fun p : ℝ × ℝ => (max p.1 p.2) ^ 2) =
          (fun p => (p.1 ^ 2 + p.2 ^ 2) / 2 + (p.1 + p.2) * |p.1 - p.2| / 2) := by
        funext p
        rcases le_total p.1 p.2 with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      rw [he, integral_add hi1 hi2, h_xy2, h_cross]
      have hcdf := stdNormCDF_add_neg α
      linear_combination -(m₀ ^ 2 + m₁ ^ 2 + (v₀ : ℝ) + v₁) / 2 * hcdf
    refine ⟨hmean, ?_⟩
    rw [variance_eq_sub hmem_max]
    simp only [Pi.pow_apply, hsq_int, hmean, OMA.S_mo_298920_c2.clarkVar, if_neg hv]
    rfl

end OMA.P_mo_298920_c2

theorem OMA.solution : type_of% @OMA.S_mo_298920_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n
    refine ⟨fun m v =>
      let μ := MeasureTheory.Measure.pi (fun i => ProbabilityTheory.gaussianReal (m i) (v i))
      (∫ x, OMA.S_mo_298920_c2.sampleMax n x ∂μ,
        ProbabilityTheory.variance (OMA.S_mo_298920_c2.sampleMax n) μ), ?_⟩
    intro Ω _ P _ m v X hind hlaw
    have hmap : MeasureTheory.Measure.map (fun ω i => X i ω) P =
        MeasureTheory.Measure.pi (fun i => ProbabilityTheory.gaussianReal (m i) (v i)) := by
      rw [hind.map_fun_eq_pi_map (fun i => (hlaw i).aemeasurable)]
      congr 1; funext i; exact (hlaw i).map_eq
    have hmeas_sm : Measurable (OMA.S_mo_298920_c2.sampleMax n) := by
      have aux : ∀ k : ℕ, Measurable (OMA.S_mo_298920_c2.sampleMax k) := by
        intro k
        induction k with
        | zero => exact measurable_pi_apply 0
        | succ j ih =>
          have htail : Measurable (fun x : Fin (j + 2) → ℝ => fun i : Fin (j + 1) => x i.succ) :=
            measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
          have hcomp : Measurable (fun x : Fin (j + 2) → ℝ =>
              OMA.S_mo_298920_c2.sampleMax j (fun i => x i.succ)) := Measurable.comp ih htail
          exact (measurable_pi_apply 0).max hcomp
      exact aux n
    have hmeas_X : AEMeasurable (fun ω i => X i ω) P :=
      aemeasurable_pi_lambda _ fun i => (hlaw i).aemeasurable
    dsimp only
    rw [← hmap, MeasureTheory.integral_map hmeas_X hmeas_sm.aestronglyMeasurable,
        ProbabilityTheory.variance_map hmeas_sm.aemeasurable hmeas_X]
    rfl
  · intro Ω _ P _ m v X hind hlaw
    have h01 : ProbabilityTheory.IndepFun (X 0) (X 1) P :=
      hind.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hmap : MeasureTheory.Measure.map (fun ω => (X 0 ω, X 1 ω)) P =
        (ProbabilityTheory.gaussianReal (m 0) (v 0)).prod
          (ProbabilityTheory.gaussianReal (m 1) (v 1)) := by
      have hm := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hlaw 0).aemeasurable (hlaw 1).aemeasurable).mp h01
      rw [hm, (hlaw 0).map_eq, (hlaw 1).map_eq]
    have hmeas_pair : AEMeasurable (fun ω => (X 0 ω, X 1 ω)) P :=
      (hlaw 0).aemeasurable.prodMk (hlaw 1).aemeasurable
    have hmeas_max : Measurable (fun p : ℝ × ℝ => max p.1 p.2) :=
      measurable_fst.max measurable_snd
    dsimp only
    have hc := OMA.P_mo_298920_c2.clark_two (m 0) (m 1) (v 0) (v 1)
    dsimp only at hc
    rw [← hmap, MeasureTheory.integral_map hmeas_pair hmeas_max.aestronglyMeasurable,
        ProbabilityTheory.variance_map hmeas_max.aemeasurable hmeas_pair] at hc
    exact hc
