import OMAStatements.S_mo_492230_c2

open OMA.S_mo_492230_c2

namespace OMA.P_mo_492230_c2

open MeasureTheory ProbabilityTheory Filter Complex WithLp
open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Phases, compactness, measurability, integrability, and upper bound -/

def phase (c : ℂ) : ℂ :=
  if c = 0 then 1 else c / ‖c‖

lemma phase_zero : phase 0 = 1 := if_pos rfl

lemma phase_of_ne_zero {c : ℂ} (hc : c ≠ 0) : phase c = c / ‖c‖ := if_neg hc

lemma norm_phase (c : ℂ) : ‖phase c‖ = 1 := by
  by_cases hc : c = 0
  · simp [phase, hc]
  · rw [phase_of_ne_zero hc, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)]

lemma phase_conj (c : ℂ) : phase (conj c) = conj (phase c) := by
  by_cases hc : c = 0
  · simp [phase, hc]
  · have hc' : conj c ≠ 0 := by simpa using hc
    rw [phase_of_ne_zero hc', phase_of_ne_zero hc, map_div₀, conj_ofReal, norm_conj]

lemma phase_smul_pos {r : ℝ} (hr : 0 < r) (c : ℂ) : phase ((r : ℂ) * c) = phase c := by
  by_cases hc : c = 0
  · simp [phase, hc]
  · have hrc : (r : ℂ) * c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hc
    rw [phase_of_ne_zero hrc, phase_of_ne_zero hc, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    push_cast
    rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr hr.ne')]

lemma phase_mul_unit {u c : ℂ} (hu : ‖u‖ = 1) (hc : c ≠ 0) : phase (u * c) = u * phase c := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [phase_of_ne_zero (mul_ne_zero hu0 hc), phase_of_ne_zero hc, norm_mul, hu, one_mul, mul_div_assoc]

lemma phase_eq_exp_arg (c : ℂ) : phase c = Complex.exp (Complex.I * (c.arg : ℂ)) := by
  by_cases hc : c = 0
  · simp [phase, hc]
  · rw [phase_of_ne_zero hc]
    have h := Complex.norm_mul_exp_arg_mul_I c
    have hn : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    rw [div_eq_iff hn, mul_comm Complex.I (c.arg : ℂ), mul_comm _ (‖c‖ : ℂ)]
    exact h.symm

lemma cos_arg_sub_eq_re (c : ℂ) (α : ℝ) :
    Real.cos (c.arg - α) = (phase c * Complex.exp (-Complex.I * (α : ℂ))).re := by
  rw [phase_eq_exp_arg, ← Complex.exp_add]
  have h : Complex.I * (c.arg : ℂ) + -Complex.I * (α : ℂ) = ((c.arg - α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma cos_arg_sub_diff_eq_re (c a b : ℂ) :
    Real.cos (c.arg - (a.arg - b.arg)) = (phase c * conj (phase a) * phase b).re := by
  rw [cos_arg_sub_eq_re, phase_eq_exp_arg a, phase_eq_exp_arg b]
  have h1 : conj (Complex.exp (Complex.I * (a.arg : ℂ))) = Complex.exp (-Complex.I * (a.arg : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [mul_comm]
  have h2 : Complex.exp (-Complex.I * ((a.arg - b.arg : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (a.arg : ℂ)) * Complex.exp (Complex.I * (b.arg : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2, mul_assoc]

lemma compact_domain (n : ℕ) :
    IsCompact {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi} := by
  have : {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi} =
      Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi := by
    ext θ; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

lemma nonempty_domain (n : ℕ) :
    ({θ : Fin n → ℝ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi}).Nonempty :=
  ⟨fun _ => 0, fun _ => ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩

lemma continuous_score {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m) :
    Continuous (score w z) := by
  unfold score
  refine continuous_finset_sum _ fun e _ => Continuous.mul continuous_const ?_
  exact Real.continuous_cos.comp (continuous_const.sub ((continuous_apply e.1.1).sub (continuous_apply e.1.2)))

lemma isGreatest_scores {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m) :
    IsGreatest (scores w z) (optimum w z) := by
  have hcomp : IsCompact (scores w z) :=
    (compact_domain n).image (continuous_score w z)
  have hne : (scores w z).Nonempty :=
    (nonempty_domain n).image (score w z)
  exact hcomp.isGreatest_sSup hne

lemma score_le_sum {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z : Sample n m) (θ : Fin n → ℝ) :
    score w z θ ≤ ∑ e, w e := by
  refine Finset.sum_le_sum fun e _ => ?_
  calc
    w e * Real.cos ((covariance z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2))
        ≤ w e * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hw e)
    _ = w e := mul_one _

lemma neg_sum_le_score {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z : Sample n m) (θ : Fin n → ℝ) :
    -(∑ e, w e) ≤ score w z θ := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  calc
    -w e = w e * (-1) := by ring
    _ ≤ w e * Real.cos ((covariance z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)) :=
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (hw e)

lemma optimum_mem_Icc {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) (z : Sample n m) :
    optimum w z ∈ Set.Icc (-(∑ e, w e)) (∑ e, w e) := by
  obtain ⟨⟨θ, _, hθ⟩, _⟩ := isGreatest_scores w z
  rw [← hθ]
  exact ⟨neg_sum_le_score w hw z θ, score_le_sum w hw z θ⟩

lemma measurable_obs {n m : ℕ} (i : Fin n) (k : Fin m) :
    Measurable (fun z : Sample n m => obs z i k) := by
  have heq : (fun z : Sample n m => obs z i k) =
      fun z => (z (i, k, 0) : ℂ) + (z (i, k, 1) : ℂ) * Complex.I := by
    ext z; apply Complex.ext <;> simp [obs]
  rw [heq]
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply (i, k, 0))).add
    ((Complex.measurable_ofReal.comp (measurable_pi_apply (i, k, 1))).mul measurable_const)

lemma measurable_covariance {n m : ℕ} (i j : Fin n) :
    Measurable (fun z : Sample n m => covariance z i j) := by
  unfold OMA.S_mo_492230_c2.covariance
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_obs i k).mul (Complex.continuous_conj.measurable.comp (measurable_obs j k))

lemma measurable_score_at {n m : ℕ} (w : Edge n → ℝ) (θ : Fin n → ℝ) :
    Measurable (fun z : Sample n m => score w z θ) := by
  unfold score
  refine Finset.measurable_sum _ fun e _ => Measurable.const_mul ?_ _
  refine Real.continuous_cos.measurable.comp ?_
  exact (Complex.measurable_arg.comp (measurable_covariance e.1.1 e.1.2)).sub measurable_const

lemma measurable_optimum {n m : ℕ} (w : Edge n → ℝ) :
    Measurable (optimum (m := m) w) := by
  let K : Set (Fin n → ℝ) := {θ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi}
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have hKne : Nonempty K := ⟨⟨fun _ => 0, fun _ => ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩⟩
  have hDne : D.Nonempty := hDd.nonempty
  have h_eq : ∀ z : Sample n m, optimum w z = ⨆ d : D, score w z d.1.1 := by
    intro z
    haveI : Nonempty D := hDne.to_subtype
    have hbdd : BddAbove (Set.range fun d : D => score w z d.1.1) := by
      obtain ⟨_, htop⟩ := isGreatest_scores w z
      refine ⟨optimum w z, ?_⟩
      rintro _ ⟨d, rfl⟩
      exact htop ⟨d.1.1, d.1.2, rfl⟩
    apply le_antisymm
    · obtain ⟨⟨θ, hθK, hθeq⟩, _⟩ := isGreatest_scores w z
      rw [← hθeq]
      have hmem : (⟨θ, hθK⟩ : K) ∈ closure D := hDd.closure_eq ▸ Set.mem_univ _
      rw [mem_closure_iff_seq_limit] at hmem
      obtain ⟨u, huD, huLim⟩ := hmem
      have hcont : Continuous (fun p : K => score w z p.1) :=
        (continuous_score w z).comp continuous_subtype_val
      have hlim : Tendsto (fun k => score w z (u k).1) atTop (𝓝 (score w z θ)) :=
        (hcont.tendsto ⟨θ, hθK⟩).comp huLim
      refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      exact le_ciSup hbdd ⟨u k, huD k⟩
    · refine ciSup_le fun d => ?_
      exact (isGreatest_scores w z).2 ⟨d.1.1, d.1.2, rfl⟩
  rw [show optimum (m := m) w = fun z => ⨆ d : D, score w z d.1.1 from funext h_eq]
  haveI : Countable D := hDc.to_subtype
  exact Measurable.iSup fun d => measurable_score_at w d.1.1

instance isProbabilityMeasure_law (n m : ℕ) : IsProbabilityMeasure (law n m) := by
  unfold law
  infer_instance

lemma integrable_optimum {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Integrable (optimum w) (law n m) := by
  refine Integrable.of_mem_Icc (-(∑ e, w e)) (∑ e, w e) (measurable_optimum w).aemeasurable ?_
  exact ae_of_all _ (optimum_mem_Icc w hw)

lemma expectedOpt_le_sum {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    expectedOpt m w ≤ ∑ e, w e := by
  unfold expectedOpt
  calc
    ∫ z, optimum w z ∂law n m ≤ ∫ _, (∑ e, w e) ∂law n m := by
      exact integral_mono (integrable_optimum w hw) (integrable_const _) fun z =>
        (optimum_mem_Icc w hw z).2
    _ = ∑ e, w e := by simp

lemma score_le_optimum {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
    score w z θ ≤ optimum w z :=
  (isGreatest_scores w z).2 ⟨θ, hθ, rfl⟩

/-! ### Section 2: Real & Gaussian 1D/2D integrals and Schwinger parameterization -/

lemma integrable_sq_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Real.rpow_two]

lemma tendsto_rpow_mul_exp_neg_mul_sq_atTop {b s : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x ^ s * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb s
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  exact h1.trans_tendsto h2

lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_sq_atTop (b := b) (s := 1) hb

lemma integral_Ioi_sq_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2) = √(Real.pi / b) / (4 * b) := by
  let g : ℝ → ℝ := fun r => -(2 * b)⁻¹ * (r * Real.exp (-b * r ^ 2))
  let g' : ℝ → ℝ := fun r => -(2 * b)⁻¹ * Real.exp (-b * r ^ 2) + r ^ 2 * Real.exp (-b * r ^ 2)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' r) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
    have h2 : HasDerivAt (fun x => Real.exp (-b * x ^ 2))
        (Real.exp (-b * r ^ 2) * (-b * (2 * r))) r :=
      HasDerivAt.exp (by simpa [mul_assoc] using ((hasDerivAt_pow 2 r).const_mul (-b)))
    refine ((h1.mul h2).const_mul (-(2 * b)⁻¹)).congr_deriv ?_
    dsimp [g']
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g, mul_zero] using (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-(2 * b)⁻¹)
  have hint : IntegrableOn g' (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul (-(2 * b)⁻¹) |>.add
      (integrable_sq_exp_neg_mul_sq hb)).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [g, zero_mul, mul_zero, sub_zero] at hftc
  have hadd : ∫ r in Set.Ioi (0 : ℝ), g' r =
      -(2 * b)⁻¹ * (∫ r in Set.Ioi (0 : ℝ), Real.exp (-b * r ^ 2)) +
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2) := by
    dsimp [g']
    rw [integral_add ((integrable_exp_neg_mul_sq hb).const_mul _).integrableOn
      (integrable_sq_exp_neg_mul_sq hb).integrableOn, integral_const_mul]
  rw [hadd, integral_gaussian_Ioi] at hftc
  linarith [show (2 * b)⁻¹ * (√(Real.pi / b) / 2) = √(Real.pi / b) / (4 * b) by ring]

lemma integral_sq_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(Real.pi / b) / (2 * b) := by
  have heven : ∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have h0 : Set.Iic (0 : ℝ) = Set.Iic (-(0 : ℝ)) := by simp
    rw [h0, ← integral_comp_neg_Ioi 0 (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [neg_sq]
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi (integrable_sq_exp_neg_mul_sq hb),
    Set.compl_Ioi, heven, integral_Ioi_sq_exp_neg_mul_sq hb]
  ring

lemma integral_mul_exp_neg_mul_sq_univ {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hodd : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x * Real.exp (-b * x ^ 2) :=
    integral_neg_eq_self (fun x : ℝ => x * Real.exp (-b * x ^ 2)) volume
  have heq : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
      fun x => -(x * Real.exp (-b * x ^ 2)) := by
    ext x; simp [neg_sq]
  rw [heq, integral_neg] at hodd
  linarith

lemma integrable_norm_exp_neg_mul_normSq {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2))) := by
  have hle : ∀ p : ℝ × ℝ,
      ‖√(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2))‖ ≤
        (|p.1| + |p.2|) * (Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2)) := by
    intro p
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have hsq : √(p.1 ^ 2 + p.2 ^ 2) ≤ |p.1| + |p.2| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg p.1, abs_nonneg p.2, sq_abs p.1, sq_abs p.2]
    have hexp : Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2)) =
        Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hint1 : Integrable (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 1)
    refine h.norm.congr (ae_of_all _ fun x => ?_)
    simp [Real.rpow_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      |p.1| * Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) +
      Real.exp (-b * p.1 ^ 2) * (|p.2| * Real.exp (-b * p.2 ^ 2))) :=
    (hint1.mul_prod (integrable_exp_neg_mul_sq hb)).add
      ((integrable_exp_neg_mul_sq hb).mul_prod hint1)
  refine hint_prod.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  refine (hle p).trans_eq ?_
  ring

lemma integral_norm_exp_neg_mul_normSq {b : ℝ} (hb : 0 < b) :
    ∫ p : ℝ × ℝ, √(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2)) =
      Real.pi * √(Real.pi / b) / (2 * b) := by
  calc
    ∫ p : ℝ × ℝ, √(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2))
        = ∫ p in polarCoord.target, p.1 •
            (√((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) *
              Real.exp (-b * ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2))) := by
          rw [← integral_comp_polarCoord_symm]
          simp [polarCoord_symm_apply]
    _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 ^ 2 * Real.exp (-b * p.1 ^ 2)) * 1 := by
        rw [polarCoord_target]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hp1 : 0 < p.1 := hp.1
        have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          calc
            (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
                = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = p.1 ^ 2 := mul_one _
        rw [htrig, Real.sqrt_sq hp1.le, smul_eq_mul]
        ring
    _ = (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2)) *
          (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
        rw [Measure.volume_eq_prod ℝ ℝ,
          setIntegral_prod_mul (f := fun r => r ^ 2 * Real.exp (-b * r ^ 2)) (g := fun _ => (1 : ℝ))]
    _ = (√(Real.pi / b) / (4 * b)) * (2 * Real.pi) := by
        rw [integral_Ioi_sq_exp_neg_mul_sq hb, setIntegral_const,
          Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
          smul_eq_mul, mul_one]
        ring
    _ = Real.pi * √(Real.pi / b) / (2 * b) := by ring

lemma inv_norm_eq_integral_exp {r : ℝ} (hr : 0 < r) :
    r⁻¹ = (2 / √Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * r ^ 2) := by
  have h : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 * t ^ 2) = √(Real.pi / r ^ 2) / 2 :=
    integral_gaussian_Ioi (r ^ 2)
  have h' : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * r ^ 2) = √Real.pi / (2 * r) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans h |>.trans ?_
    · congr 1; ring
    · rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
      ring
  rw [h']
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

lemma integrableOn_Ioi_inv_one_add_sq_sq :
    IntegrableOn (fun t : ℝ => ((1 + t ^ 2) ^ 2)⁻¹) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun t => (Real.arctan t + t / (1 + t ^ 2)) / 2
  let f' : ℝ → ℝ := fun t => ((1 + t ^ 2) ^ 2)⁻¹
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
        ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)) hpos
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    dsimp only [f']
    field_simp
    ring
  have hf_lim : Tendsto f atTop (𝓝 (Real.pi / 4)) := by
    have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t / (1 + t ^ 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have htp : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) htp]
      nlinarith
    convert ((h1.add h2).div_const 2) using 1
    ring
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => by positivity) hf_lim

lemma integral_Ioi_inv_one_add_sq_sq :
    ∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2) ^ 2)⁻¹ = Real.pi / 4 := by
  let f : ℝ → ℝ := fun t => (Real.arctan t + t / (1 + t ^ 2)) / 2
  let f' : ℝ → ℝ := fun t => ((1 + t ^ 2) ^ 2)⁻¹
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
        ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)) hpos
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    dsimp only [f']
    field_simp
    ring
  have hf_lim : Tendsto f atTop (𝓝 (Real.pi / 4)) := by
    have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t / (1 + t ^ 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have htp : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) htp]
      nlinarith
    convert ((h1.add h2).div_const 2) using 1
    ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => by positivity) hf_lim
  simpa [f] using h

lemma integrableOn_Ioi_one_add_sq_rpow (m : ℕ) (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))) (Set.Ioi 0) := by
  have hm1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) := by
    let g : ℝ → ℝ := fun t => t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))
    let g' : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
      intro t _
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have h2 := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g']
      have hpow : (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (1 + t ^ 2) = (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hpow2 : (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1) := by
        congr 1; norm_num
      rw [hpow2]
      linarith [hpow]
    have hlim : Tendsto g atTop (𝓝 1) := by
      have heq : ∀ᶠ t in atTop, g t = (t⁻¹ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp [g]
        have h1 : 1 + t ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + 1) := by field_simp
        rw [h1, Real.mul_rpow (sq_nonneg t) (by positivity)]
        have htpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
          norm_num
          exact Real.rpow_neg_one t
        rw [htpow, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      have hlim_in : Tendsto (fun t : ℝ => (t⁻¹ ^ 2 + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
        have := ((tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).rpow_const
          (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
        simpa using this
      exact hlim_in.congr' (heq.mono fun t ht => ht.symm)
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => by positivity) hlim
  refine hm1.mono' (((continuous_const.add (continuous_pow 2)).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne').aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have h1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  rw [Real.norm_of_nonneg (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

lemma integral_Ioi_one_add_sq_rpow (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) =
      ∏ k ∈ Finset.range (m - 1), (2 * ((k : ℝ) + 1)) / (2 * (k + 1) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    simp only [zero_add, Nat.cast_one, tsub_self, Finset.range_zero, Finset.prod_empty]
    let g : ℝ → ℝ := fun t => t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))
    let g' : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-((1 : ℝ) + 1 / 2))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
      intro t _
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have h2 := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g']
      have hpow : (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (1 + t ^ 2) = (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hpow2 : (1 + t ^ 2) ^ (-((1 : ℝ) + 1 / 2)) = (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1) := by
        congr 1; norm_num
      rw [hpow2]
      linarith [hpow]
    have hlim : Tendsto g atTop (𝓝 1) := by
      have heq : ∀ᶠ t in atTop, g t = (t⁻¹ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp [g]
        have h1 : 1 + t ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + 1) := by field_simp
        rw [h1, Real.mul_rpow (sq_nonneg t) (by positivity)]
        have htpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
          norm_num
          exact Real.rpow_neg_one t
        rw [htpow, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      have hlim_in : Tendsto (fun t : ℝ => (t⁻¹ ^ 2 + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
        have := ((tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).rpow_const
          (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
        simpa using this
      exact hlim_in.congr' (heq.mono fun t ht => ht.symm)
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => by positivity) hlim
    simp only [g, zero_mul, sub_zero] at h
    exact h
  | succ k ih =>
    let m : ℕ := k + 1
    have hm1 : 1 ≤ m := by omega
    have hm2 : 1 ≤ m + 1 := by omega
    let g : ℝ → ℝ := fun t => t * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))
    let f1 : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))
    let f2 : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1 / 2))
    let g' : ℝ → ℝ := fun t => (2 * (m : ℝ) + 1) * f2 t - 2 * (m : ℝ) * f1 t
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
      intro t _
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have h2 := hbase.rpow_const (p := -((m : ℝ) + 1 / 2)) (Or.inl hpos.ne')
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g', f1, f2]
      have hpow1 : (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1) * (1 + t ^ 2) =
          (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hpow2 : (1 + t ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1 / 2)) =
          (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1) := by
        congr 1; push_cast; ring
      rw [hpow2]
      have ht2 : t ^ 2 = (1 + t ^ 2) - 1 := by ring
      symm
      calc
        (2 * (m : ℝ) + 1) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1) -
            2 * (m : ℝ) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))
            = (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) -
                (2 * (m : ℝ) + 1) * ((1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) -
                  (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1)) := by ring
        _ = (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) -
                (2 * (m : ℝ) + 1) * (((1 + t ^ 2) - 1) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1)) := by
          rw [sub_mul, one_mul, mul_comm (1 + t ^ 2), hpow1]
        _ = (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) -
                (2 * (m : ℝ) + 1) * (t ^ 2 * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1)) := by
          rw [← ht2]
        _ = 1 * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) +
            t * (2 * t * -((m : ℝ) + 1 / 2) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2) - 1)) := by ring
    have hlim : Tendsto g atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have htp : 0 < t := by linarith
      dsimp [g]
      rw [abs_of_nonneg (mul_nonneg htp.le (Real.rpow_nonneg (by positivity) _))]
      have hle : (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) ≤ (1 + t ^ 2) ^ (-(1 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) ?_
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        linarith
      calc
        t * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) ≤ t * (1 + t ^ 2) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle htp.le
        _ = t / (1 + t ^ 2) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ t⁻¹ := by rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) htp]; nlinarith
    have hint1 : IntegrableOn f1 (Set.Ioi 0) := integrableOn_Ioi_one_add_sq_rpow m hm1
    have hint2 : IntegrableOn f2 (Set.Ioi 0) := integrableOn_Ioi_one_add_sq_rpow (m + 1) hm2
    have hint : IntegrableOn g' (Set.Ioi 0) :=
      (hint2.const_mul (2 * (m : ℝ) + 1)).sub (hint1.const_mul (2 * (m : ℝ)))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
    simp only [g, zero_mul, sub_zero] at hftc
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), g' t =
        (2 * (m : ℝ) + 1) * (∫ t in Set.Ioi (0 : ℝ), f2 t) -
          2 * (m : ℝ) * (∫ t in Set.Ioi (0 : ℝ), f1 t) := by
      dsimp [g']
      rw [integral_sub (hint2.const_mul _) (hint1.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at hftc
    have hstep : ∫ t in Set.Ioi (0 : ℝ), f2 t =
        (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) * ∫ t in Set.Ioi (0 : ℝ), f1 t := by
      have hmpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff hmpos.ne', mul_comm _ (2 * (m : ℝ) + 1)]
      linarith
    change ∫ t in Set.Ioi (0 : ℝ), f2 t =
      ∏ i ∈ Finset.range (m + 1 - 1), (2 * ((i : ℝ) + 1)) / (2 * (i + 1) + 1)
    rw [hstep, ih]
    have hsub : m + 1 - 1 = k + 1 := by omega
    have hsub2 : m - 1 = k := by omega
    rw [hsub, hsub2, Finset.prod_range_succ, mul_comm]
    congr 1
    push_cast [m]
    ring

lemma gaussian_corr_exp_integrals {a d c : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let b := √(1 - c ^ 2)
    let D := (1 + a) * (1 + d) - a * d * c ^ 2
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)) ∧
    Integrable (fun p : ℝ × ℝ =>
      (p.1 * (c * p.1 + b * p.2)) *
        Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)) ∧
    (∫ p : ℝ × ℝ,
      Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2) =
        Real.pi / √D) ∧
    (∫ p : ℝ × ℝ,
      (p.1 * (c * p.1 + b * p.2)) *
        Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2) =
        Real.pi * c / (2 * D * √D)) := by
  intro b D
  have hb2 : b ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  let α : ℝ := 1 + d * b ^ 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hD_eq : D = (1 + a) * α + d * c ^ 2 := by
    dsimp [D, α]; rw [hb2]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  let β : ℝ := D / α
  have hβ_pos : 0 < β := div_pos hD_pos hα_pos
  have h_quad : ∀ x y : ℝ,
      -(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2 =
        -α * (y + (d * b * c / α) * x) ^ 2 - β * x ^ 2 := by
    intro x y
    have hD1 : (1 + a + d * c ^ 2) - (d * b * c) ^ 2 / α = β := by
      dsimp [β]
      rw [hD_eq]
      field_simp [hα_pos.ne']
      dsimp [α]
      ring
    calc
      -(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2
          = -(1 + d * b ^ 2) * y ^ 2 - 2 * (d * b * c * x) * y - (1 + a + d * c ^ 2) * x ^ 2 := by
        ring
      _ = -α * (y + (d * b * c / α) * x) ^ 2 - ((1 + a + d * c ^ 2) - (d * b * c) ^ 2 / α) * x ^ 2 := by
        dsimp [α]; field_simp [hα_pos.ne']; ring
      _ = -α * (y + (d * b * c / α) * x) ^ 2 - β * x ^ 2 := by rw [hD1]
  have h_lin : ∀ x y : ℝ,
      c * x + b * y = (c / α) * x + b * (y + (d * b * c / α) * x) := by
    intro x y
    have : c - d * b ^ 2 * c / α = c / α := by
      dsimp [α]; field_simp [hα_pos.ne']; ring
    calc
      c * x + b * y = (c - d * b ^ 2 * c / α) * x + b * (y + (d * b * c / α) * x) := by ring
      _ = (c / α) * x + b * (y + (d * b * c / α) * x) := by rw [this]
  have hint_exp : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)) := by
    refine (integrable_exp_neg_mul_sq one_pos |>.mul_prod (integrable_exp_neg_mul_sq one_pos)).mono'
      (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (c * p.1 + b * p.2)]
  have hint_lin : Integrable (fun p : ℝ × ℝ =>
      (p.1 * (c * p.1 + b * p.2)) *
        Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)) := by
    have h1 : Integrable (fun p : ℝ × ℝ =>
        (p.1 ^ 2 + |p.1| * |p.2|) * Real.exp (-p.1 ^ 2 - p.2 ^ 2)) := by
      have heq1 : (fun p : ℝ × ℝ => p.1 ^ 2 * Real.exp (-p.1 ^ 2 - p.2 ^ 2)) =
          fun p => (p.1 ^ 2 * Real.exp (-1 * p.1 ^ 2)) * Real.exp (-1 * p.2 ^ 2) := by
        ext p; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hint_a : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * Real.exp (-p.1 ^ 2 - p.2 ^ 2)) := by
        rw [heq1]
        exact (integrable_sq_exp_neg_mul_sq one_pos).mul_prod (integrable_exp_neg_mul_sq one_pos)
      have hint1 : Integrable (fun x : ℝ => |x| * Real.exp (-1 * x ^ 2)) := by
        have h := integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 1)
        refine h.norm.congr (ae_of_all _ fun x => ?_)
        simp [Real.rpow_one, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq2 : (fun p : ℝ × ℝ => |p.1| * |p.2| * Real.exp (-p.1 ^ 2 - p.2 ^ 2)) =
          fun p => (|p.1| * Real.exp (-1 * p.1 ^ 2)) * (|p.2| * Real.exp (-1 * p.2 ^ 2)) := by
        ext p; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      have hint_b : Integrable (fun p : ℝ × ℝ => |p.1| * |p.2| * Real.exp (-p.1 ^ 2 - p.2 ^ 2)) := by
        rw [heq2]; exact hint1.mul_prod hint1
      refine (hint_a.add hint_b).congr (ae_of_all _ fun p => by dsimp; ring)
    refine h1.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd1 : |p.1 * (c * p.1 + b * p.2)| ≤ p.1 ^ 2 + |p.1| * |p.2| := by
      have hb_le : b ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
      calc
        |p.1 * (c * p.1 + b * p.2)| = |p.1| * |c * p.1 + b * p.2| := abs_mul _ _
        _ ≤ |p.1| * (|c * p.1| + |b * p.2|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |p.1| * (|p.1| + |p.2|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg hb_pos.le]
          nlinarith [abs_nonneg p.1, abs_nonneg p.2]
        _ = p.1 ^ 2 + |p.1| * |p.2| := by rw [mul_add, ← sq, sq_abs]
    have hbd2 : Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2) ≤
        Real.exp (-p.1 ^ 2 - p.2 ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg p.1, sq_nonneg (c * p.1 + b * p.2)]
    exact mul_le_mul hbd1 hbd2 (Real.exp_pos _).le (by positivity)
  have hint_exp_val :
      ∫ p : ℝ × ℝ,
        Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2) =
          Real.pi / √D := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hint_exp ⊢
    rw [integral_prod _ hint_exp]
    have hin : ∀ x : ℝ,
        ∫ y : ℝ, Real.exp (-(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2) =
          Real.exp (-β * x ^ 2) * √(Real.pi / α) := by
      intro x
      have h1 : (fun y : ℝ => Real.exp (-(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2)) =
          fun y => Real.exp (-β * x ^ 2) * Real.exp (-α * (y + (d * b * c / α) * x) ^ 2) := by
        ext y; rw [h_quad, ← Real.exp_add]; congr 1; ring
      rw [h1, integral_const_mul, integral_add_right_eq_self (fun y : ℝ => Real.exp (-α * y ^ 2)),
        integral_gaussian α]
    simp_rw [hin, integral_mul_const, integral_gaussian β]
    rw [← Real.sqrt_mul (div_pos Real.pi_pos hβ_pos).le]
    have hmul : Real.pi / β * (Real.pi / α) = Real.pi ^ 2 / D := by
      dsimp [β]; field_simp [hα_pos.ne', hD_pos.ne']
    rw [hmul, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hint_lin_val :
      ∫ p : ℝ × ℝ,
        (p.1 * (c * p.1 + b * p.2)) *
          Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2) =
          Real.pi * c / (2 * D * √D) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hint_lin ⊢
    rw [integral_prod _ hint_lin]
    have hin : ∀ x : ℝ,
        ∫ y : ℝ, (x * (c * x + b * y)) *
            Real.exp (-(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2) =
          (c / α * √(Real.pi / α)) * (x ^ 2 * Real.exp (-β * x ^ 2)) := by
      intro x
      let s := (d * b * c / α) * x
      have h1 : (fun y : ℝ => (x * (c * x + b * y)) *
            Real.exp (-(1 + a) * x ^ 2 - y ^ 2 - d * (c * x + b * y) ^ 2)) =
          fun y => (x * (c / α * x) * Real.exp (-β * x ^ 2)) * Real.exp (-α * (y + s) ^ 2) +
            (x * b * Real.exp (-β * x ^ 2)) * ((y + s) * Real.exp (-α * (y + s) ^ 2)) := by
        ext y
        rw [h_quad, h_lin, show -α * (y + s) ^ 2 - β * x ^ 2 = -β * x ^ 2 + -α * (y + s) ^ 2 by ring]
        rw [Real.exp_add]
        dsimp [s]
        ring
      have hi1 : Integrable (fun y : ℝ => Real.exp (-α * (y + s) ^ 2)) :=
        (integrable_exp_neg_mul_sq hα_pos).comp_add_right s
      have hi2 : Integrable (fun y : ℝ => (y + s) * Real.exp (-α * (y + s) ^ 2)) :=
        (integrable_mul_exp_neg_mul_sq hα_pos).comp_add_right s
      rw [h1, integral_add (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add_right_eq_self (fun y : ℝ => Real.exp (-α * y ^ 2)),
        integral_add_right_eq_self (fun y : ℝ => y * Real.exp (-α * y ^ 2)),
        integral_gaussian α, integral_mul_exp_neg_mul_sq_univ hα_pos, mul_zero, add_zero]
      ring
    simp_rw [hin, integral_const_mul, integral_sq_exp_neg_mul_sq hβ_pos]
    have hsqrt : √(Real.pi / α) * √(Real.pi / β) = Real.pi / √D := by
      rw [← Real.sqrt_mul (div_pos Real.pi_pos hα_pos).le]
      have hmul : Real.pi / α * (Real.pi / β) = Real.pi ^ 2 / D := by
        dsimp [β]; field_simp [hα_pos.ne', hD_pos.ne']
      rw [hmul, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
    calc
      c / α * √(Real.pi / α) * (√(Real.pi / β) / (2 * β))
          = c / (2 * α * β) * (√(Real.pi / α) * √(Real.pi / β)) := by ring
      _ = c / (2 * D) * (Real.pi / √D) := by
        have hαβ : α * β = D := by dsimp [β]; field_simp [hα_pos.ne']
        rw [mul_assoc 2 α β, hαβ, hsqrt]
      _ = Real.pi * c / (2 * D * √D) := by ring
  exact ⟨hint_exp, hint_lin, hint_exp_val, hint_lin_val⟩

/-! ### Section 3: Complex Gaussian vector measure, unitary invariance, and expectation bounds -/

abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Fin m)

def toVec {m : ℕ} (f : Fin m → ℂ) : Vec m := WithLp.toLp 2 f

def sampleToVec {n m : ℕ} (z : Sample n m) (i : Fin n) : Vec m :=
  toVec (obs z i)

def rawToVec {m : ℕ} (x : (Fin m × Fin 2) → ℝ) : Vec m :=
  toVec fun k => ⟨x (k, 0), x (k, 1)⟩

lemma measurable_rawToVec {m : ℕ} : Measurable (rawToVec (m := m)) := by
  unfold rawToVec toVec
  refine (WithLp.measurable_toLp 2 _).comp ?_
  refine measurable_pi_lambda _ fun k => ?_
  have heq : (fun x : (Fin m × Fin 2) → ℝ => (⟨x (k, 0), x (k, 1)⟩ : ℂ)) =
      fun x => (x (k, 0) : ℂ) + (x (k, 1) : ℂ) * Complex.I := by
    ext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply (k, 0))).add
    ((Complex.measurable_ofReal.comp (measurable_pi_apply (k, 1))).mul measurable_const)

def vecMeasure (m : ℕ) : Measure (Vec m) :=
  (Measure.pi fun _ : Fin m × Fin 2 => gaussianReal 0 (1 / 2)).map rawToVec

instance isProbabilityMeasure_vecMeasure (m : ℕ) : IsProbabilityMeasure (vecMeasure m) := by
  unfold vecMeasure
  exact Measure.isProbabilityMeasure_map measurable_rawToVec.aemeasurable

def complexMeasure : Measure ℂ :=
  (Measure.pi fun _ : Fin 2 => gaussianReal 0 (1 / 2)).map fun x => ⟨x 0, x 1⟩

lemma measurable_pairToComplex : Measurable (fun x : Fin 2 → ℝ => (⟨x 0, x 1⟩ : ℂ)) := by
  have heq : (fun x : Fin 2 → ℝ => (⟨x 0, x 1⟩ : ℂ)) =
      fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    ext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply 0)).add
    ((Complex.measurable_ofReal.comp (measurable_pi_apply 1)).mul measurable_const)

instance isProbabilityMeasure_complexMeasure : IsProbabilityMeasure complexMeasure :=
  Measure.isProbabilityMeasure_map measurable_pairToComplex.aemeasurable

def vecToReal {m : ℕ} : Vec m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) where
  toFun z := WithLp.toLp 2 fun p => if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun x := WithLp.toLp 2 fun k => ⟨x (k, 0), x (k, 1)⟩
  left_inv z := by ext k; apply Complex.ext <;> simp
  right_inv x := by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
  map_add' z₁ z₂ := by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
  map_smul' r z := by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring

lemma vecMeasure_map_vecToReal (m : ℕ) :
    (vecMeasure m).map vecToReal =
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2))).map ((1 / √2 : ℝ) • ·) := by
  have h1 : (Measure.pi fun _ : Fin m × Fin 2 => gaussianReal 0 (1 / 2)) =
      (Measure.pi fun _ : Fin m × Fin 2 => gaussianReal 0 1).map
        (fun x p => (1 / √2 : ℝ) * x p) := by
    have hcoord : ∀ _ : Fin m × Fin 2,
        (gaussianReal 0 1).map (fun t => (1 / √2 : ℝ) * t) = gaussianReal 0 (1 / 2) := by
      intro _
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Subtype.ext
        simp [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hmp := Measure.pi_map_pi (μ := fun _ : Fin m × Fin 2 => gaussianReal 0 1)
      (f := fun _ t => (1 / √2 : ℝ) * t)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)
    rw [hmp]
    congr 1
    funext i
    exact (hcoord i).symm
  have hsc : Measurable (fun x : (Fin m × Fin 2) → ℝ => fun p => (1 / √2 : ℝ) * x p) :=
    measurable_pi_lambda _ fun p => measurable_const.mul (measurable_pi_apply p)
  rw [vecMeasure, Measure.map_map vecToReal.continuous.measurable measurable_rawToVec, h1,
    Measure.map_map (vecToReal.continuous.measurable.comp measurable_rawToVec) hsc,
    ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x ⟨k, p⟩
  match p with
  | 0 => simp [vecToReal, rawToVec, toVec]
  | 1 => simp [vecToReal, rawToVec, toVec]

lemma map_linearIsometryEquiv_vecMeasure {m : ℕ} (U : Vec m ≃ₗᵢ[ℂ] Vec m) :
    (vecMeasure m).map U = vecMeasure m := by
  let U_real : Vec m ≃ₗᵢ[ℝ] Vec m :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      norm_map' := U.norm_map }
  let V : EuclideanSpace ℝ (Fin m × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
    vecToReal.symm.trans (U_real.trans vecToReal)
  have hmap : ((vecMeasure m).map U).map vecToReal = (vecMeasure m).map vecToReal := by
    rw [Measure.map_map vecToReal.continuous.measurable U.continuous.measurable]
    have hcomp : (vecToReal ∘ U) = V ∘ vecToReal := by ext x p; rfl
    rw [hcomp, ← Measure.map_map V.continuous.measurable vecToReal.continuous.measurable,
      vecMeasure_map_vecToReal, Measure.map_map V.continuous.measurable (by fun_prop)]
    have hcomm : (V ∘ ((1 / √2 : ℝ) • ·)) = ((1 / √2 : ℝ) • ·) ∘ V := by
      ext x p; simp [V.map_smul]
    rw [hcomm, ← Measure.map_map (by fun_prop) V.continuous.measurable, stdGaussian_map V]
  have h_inv := congr_arg (Measure.map vecToReal.symm) hmap
  rwa [Measure.map_map vecToReal.symm.continuous.measurable vecToReal.continuous.measurable,
    Measure.map_map vecToReal.symm.continuous.measurable vecToReal.continuous.measurable,
    show (vecToReal.symm ∘ vecToReal) = id from funext vecToReal.symm_apply_apply,
    Measure.map_id, Measure.map_id] at h_inv

lemma map_conj_vecMeasure (m : ℕ) :
    (vecMeasure m).map (fun z : Vec m => toVec fun k => conj (z k)) = vecMeasure m := by
  let V : EuclideanSpace ℝ (Fin m × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 fun p => if p.2 = 0 then x p else -x p
      invFun := fun x => WithLp.toLp 2 fun p => if p.2 = 0 then x p else -x p
      left_inv := fun x => by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
      right_inv := fun x => by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
      map_add' := fun x y => by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp; ring
      map_smul' := fun r x => by ext ⟨k, p⟩; match p with | 0 => simp | 1 => simp
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun ⟨k, p⟩ _ => ?_
        match p with | 0 => simp | 1 => simp }
  have hconj_meas : Measurable (fun z : Vec m => toVec fun k => conj (z k)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun k =>
      Complex.continuous_conj.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) k).measurable)
  have hmap : ((vecMeasure m).map (fun z : Vec m => toVec fun k => conj (z k))).map vecToReal =
      (vecMeasure m).map vecToReal := by
    rw [Measure.map_map vecToReal.continuous.measurable hconj_meas]
    have hcomp : (vecToReal ∘ fun z : Vec m => toVec fun k => conj (z k)) = V ∘ vecToReal := by
      ext z ⟨k, p⟩
      match p with
      | 0 => simp [vecToReal, toVec, V]
      | 1 => simp [vecToReal, toVec, V]
    rw [hcomp, ← Measure.map_map V.continuous.measurable vecToReal.continuous.measurable,
      vecMeasure_map_vecToReal, Measure.map_map V.continuous.measurable (by fun_prop)]
    have hcomm : (V ∘ ((1 / √2 : ℝ) • ·)) = ((1 / √2 : ℝ) • ·) ∘ V := by
      ext x p; simp [V.map_smul]
    rw [hcomm, ← Measure.map_map (by fun_prop) V.continuous.measurable, stdGaussian_map V]
  have h_inv := congr_arg (Measure.map vecToReal.symm) hmap
  rwa [Measure.map_map vecToReal.symm.continuous.measurable vecToReal.continuous.measurable,
    Measure.map_map vecToReal.symm.continuous.measurable vecToReal.continuous.measurable,
    show (vecToReal.symm ∘ vecToReal) = id from funext vecToReal.symm_apply_apply,
    Measure.map_id, Measure.map_id] at h_inv

lemma vecMeasure_coord_ae_ne_zero {m : ℕ} (k : Fin m) :
    ∀ᵐ z ∂vecMeasure m, z k ≠ 0 := by
  have hnull : vecMeasure m {z : Vec m | z k = 0} = 0 := by
    rw [vecMeasure, Measure.map_apply measurable_rawToVec (measurableSet_eq_fun (by fun_prop) measurable_const)]
    have hsub : rawToVec ⁻¹' {z : Vec m | z k = 0} ⊆ {x : (Fin m × Fin 2) → ℝ | x (k, 0) = 0} := by
      intro x hx
      have hx' : (rawToVec x) k = 0 := hx
      have := congr_arg Complex.re hx'
      simpa [rawToVec, toVec] using this
    refine measure_mono_null hsub ?_
    have hmp := (measurePreserving_eval (fun _ : Fin m × Fin 2 => gaussianReal 0 (1 / 2)) (k, 0))
    have hpre : {x : (Fin m × Fin 2) → ℝ | x (k, 0) = 0} = (fun x => x (k, 0)) ⁻¹' {0} := rfl
    rw [hpre, hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num : (1 / 2 : NNReal) ≠ 0) (by simp)
  exact ae_iff.mpr (by simpa using hnull)

lemma vecMeasure_ne_zero_ae {m : ℕ} (hm : 0 < m) :
    ∀ᵐ z ∂vecMeasure m, z ≠ 0 := by
  filter_upwards [vecMeasure_coord_ae_ne_zero ⟨0, hm⟩] with z hz
  intro h0
  apply hz
  simp [h0]

lemma vecMeasure_inner_ae_ne_zero {m : ℕ} (hm : 0 < m) {u : Vec m} (hu : u ≠ 0) :
    ∀ᵐ z ∂vecMeasure m, ⟪u, z⟫_ℂ ≠ 0 := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let u₀ : Vec m := (‖u‖⁻¹ : ℂ) • u
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hnorm]
  let i0 : Fin m := ⟨0, hm⟩
  have hcard : Module.finrank ℂ (Vec m) = Fintype.card (Fin m) := by simp
  let v : Fin m → Vec m := fun _ => u₀
  have hon : Orthonormal ℂ (({i0} : Set (Fin m)).domRestrict v) := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp [v, hu₀]
    · exfalso; apply hab; exact Subtype.ext (a.2.trans b.2.symm)
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbi0 : b i0 = u₀ := hb i0 rfl
  have hmap := map_linearIsometryEquiv_vecMeasure b.repr
  have hae := vecMeasure_coord_ae_ne_zero i0
  rw [← hmap] at hae
  have hae' : ∀ᵐ z ∂vecMeasure m, b.repr z i0 ≠ 0 :=
    ae_of_ae_map b.repr.continuous.measurable.aemeasurable hae
  filter_upwards [hae'] with z hz
  rw [b.repr_apply_apply, hbi0, inner_smul_left] at hz
  intro h0
  apply hz
  simp [h0]

lemma measurePreserving_piCurry_fin {β : Type*} [Fintype β] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (Function.curry : (Fin k × β → ℝ) → (Fin k → β → ℝ))
      (Measure.pi fun _ : Fin k × β => μ)
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : β => μ) := by
  have hmeas_curry : ∀ n : ℕ, Measurable (Function.curry : (Fin n × β → ℝ) → (Fin n → β → ℝ)) := fun n =>
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun b => measurable_pi_apply (i, b)
  induction k with
  | zero =>
    refine ⟨hmeas_curry 0, ?_⟩
    haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 × β => μ).map (Function.curry : (Fin 0 × β → ℝ) → (Fin 0 → β → ℝ))) :=
      Measure.isProbabilityMeasure_map (hmeas_curry 0).aemeasurable
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      rw [hs, measure_univ, measure_univ]
  | succ k ih =>
    let e_idx : (Fin (k + 1) × β) ≃ β ⊕ (Fin k × β) :=
      { toFun := fun ⟨i, b⟩ => Fin.cases (Sum.inl b) (fun j => Sum.inr (j, b)) i
        invFun := Sum.elim (fun b => (0, b)) (fun ⟨i, b⟩ => (i.succ, b))
        left_inv := fun ⟨i, b⟩ => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun s => by rcases s with b | ⟨i, b⟩ <;> simp }
    have mp1 := measurePreserving_piCongrLeft (fun _ : β ⊕ (Fin k × β) => μ) e_idx
    have mp2 := measurePreserving_sumPiEquivProdPi (fun _ : β ⊕ (Fin k × β) => μ)
    have mp3 : MeasurePreserving
        (Prod.map (id : (β → ℝ) → (β → ℝ)) (Function.curry : (Fin k × β → ℝ) → (Fin k → β → ℝ)))
        ((Measure.pi fun _ : β => μ).prod (Measure.pi fun _ : Fin k × β => μ))
        ((Measure.pi fun _ : β => μ).prod (Measure.pi fun _ : Fin k => Measure.pi fun _ : β => μ)) :=
      (MeasurePreserving.id (Measure.pi fun _ : β => μ)).prod ih
    have mp4 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => Measure.pi fun _ : β => μ) 0).symm
    have mp_all := mp4.comp (mp3.comp (mp2.comp mp1))
    have hfun :
        (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => β → ℝ) 0).symm ∘
          Prod.map (id : (β → ℝ) → (β → ℝ)) (Function.curry : (Fin k × β → ℝ) → (Fin k → β → ℝ)) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : β ⊕ (Fin k × β) => ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : β ⊕ (Fin k × β) => ℝ) e_idx)) =
        (Function.curry : (Fin (k + 1) × β → ℝ) → (Fin (k + 1) → β → ℝ)) := by
      funext x i b
      refine Fin.cases ?_ ?_ i
      · simp [e_idx, Function.curry, MeasurableEquiv.piFinSuccAbove,
          MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      · intro j
        simp [e_idx, Function.curry, MeasurableEquiv.piFinSuccAbove,
          MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    exact hfun ▸ mp_all

lemma vecMeasure_eq_map_pi_complexMeasure (m : ℕ) :
    vecMeasure m = (Measure.pi fun _ : Fin m => complexMeasure).map (WithLp.toLp 2) := by
  let μ₀ := gaussianReal 0 (1 / 2)
  have mp1 := measurePreserving_piCurry_fin (β := Fin 2) μ₀ m
  have mp2 : MeasurePreserving (fun y (k : Fin m) => (⟨y k 0, y k 1⟩ : ℂ))
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin 2 => μ₀)
      (Measure.pi fun _ : Fin m => complexMeasure) :=
    measurePreserving_pi (fun _ => Measure.pi fun _ => μ₀) (fun _ => complexMeasure)
      (fun _ => ⟨measurable_pairToComplex, rfl⟩)
  have hcomp : (WithLp.toLp 2 ∘ (fun y (k : Fin m) => (⟨y k 0, y k 1⟩ : ℂ)) ∘
      (Function.curry : (Fin m × Fin 2 → ℝ) → (Fin m → Fin 2 → ℝ))) = (rawToVec (m := m)) := by
    ext x k
    rfl
  rw [vecMeasure, ← hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (mp2.measurable.comp mp1.measurable),
    ← Measure.map_map mp2.measurable mp1.measurable, mp1.map_eq, mp2.map_eq]

lemma vecMeasure_map_proj2 {m : ℕ} (hm : 2 ≤ m) :
    (vecMeasure m).map (fun z : Vec m => toVec ![z ⟨0, by omega⟩, z ⟨1, hm⟩]) = vecMeasure 2 := by
  let μ := complexMeasure
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, hm⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let p : Fin m → Prop := fun k => k = i0 ∨ k = i1
  haveI : DecidablePred p := Classical.decPred p
  let e2 : {k : Fin m // p k} ≃ Fin 2 :=
    { toFun := fun ⟨k, _⟩ => if k = i0 then 0 else 1
      invFun := fun j => if j = 0 then ⟨i0, Or.inl rfl⟩ else ⟨i1, Or.inr rfl⟩
      left_inv := fun ⟨k, hk⟩ => by
        rcases hk with rfl | rfl
        · simp
        · simp [hi01.symm]
      right_inv := fun j => by fin_cases j <;> simp [hi01.symm] }
  have mp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => μ) p
  have mp2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {k // p k} => μ).prod (Measure.pi fun _ : {k // ¬p k} => μ))
      (Measure.pi fun _ : {k // p k} => μ) :=
    measurePreserving_fst
  have mp3 := measurePreserving_piCongrLeft (fun _ : Fin 2 => μ) e2
  have mp_all := mp3.comp (mp2.comp mp1)
  have hproj_meas : Measurable (fun z : Vec m => toVec ![z i0, z i1]) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun j => by
      fin_cases j <;> exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) _).measurable)
  rw [vecMeasure_eq_map_pi_complexMeasure m, vecMeasure_eq_map_pi_complexMeasure 2,
    Measure.map_map hproj_meas (WithLp.measurable_toLp 2 _)]
  have hcomp : ((fun z : Vec m => toVec ![z i0, z i1]) ∘ WithLp.toLp 2) =
      WithLp.toLp 2 ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℂ) e2 ∘ Prod.fst ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℂ) p) := by
    funext x
    ext j
    fin_cases j <;> simp [toVec, e2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) mp_all.measurable, mp_all.map_eq]

lemma law_map_rows {n m k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    (law n m).map (fun z (r : Fin k) => sampleToVec z (f r)) =
      Measure.pi fun _ : Fin k => vecMeasure m := by
  let p : Fin n × Fin m × Fin 2 → Prop := fun x => x.1 ∈ Set.range f
  haveI : DecidablePred p := Classical.decPred p
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2)
  let e_sub : (Fin k × (Fin m × Fin 2)) ≃ {x : Fin n × Fin m × Fin 2 // p x} :=
    { toFun := fun ⟨r, kp⟩ => ⟨(f r, kp), ⟨r, rfl⟩⟩
      invFun := fun ⟨⟨i, kp⟩, hi⟩ => ⟨Classical.choose hi, kp⟩
      left_inv := fun ⟨r, kp⟩ =>
        Prod.ext (hf (Classical.choose_spec (⟨r, rfl⟩ : f r ∈ Set.range f))) rfl
      right_inv := fun ⟨⟨i, kp⟩, hi⟩ =>
        Subtype.ext (Prod.ext (Classical.choose_spec hi) rfl) }
  have mp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin m × Fin 2 => μ₀) p
  have mp2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {x // p x} => μ₀).prod (Measure.pi fun _ : {x // ¬p x} => μ₀))
      (Measure.pi fun _ : {x // p x} => μ₀) :=
    measurePreserving_fst
  have mp3 := measurePreserving_piCongrLeft (fun _ : Fin k × (Fin m × Fin 2) => μ₀) e_sub.symm
  have mp4 := measurePreserving_piCurry_fin (β := Fin m × Fin 2) μ₀ k
  have mp5 : MeasurePreserving (fun y (r : Fin k) => rawToVec (y r))
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m × Fin 2 => μ₀)
      (Measure.pi fun _ : Fin k => vecMeasure m) := by
    refine measurePreserving_pi (fun _ => Measure.pi fun _ => μ₀) (fun _ => vecMeasure m)
      (fun _ => ⟨measurable_rawToVec, rfl⟩)
  have mp_all := mp5.comp (mp4.comp (mp3.comp (mp2.comp mp1)))
  have hcomp : ((fun y (r : Fin k) => rawToVec (y r)) ∘
      (Function.curry : (Fin k × (Fin m × Fin 2) → ℝ) → (Fin k → Fin m × Fin 2 → ℝ)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_sub.symm) ∘
      Prod.fst ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin m × Fin 2 => ℝ) p)) =
      (fun z (r : Fin k) => sampleToVec z (f r)) := by
    funext z r
    ext j
    simp [Function.curry, rawToVec, sampleToVec, toVec, obs, e_sub,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hcomp]
  exact mp_all.map_eq

lemma integral_gaussianReal_half {f : ℝ → ℝ} :
    ∫ x : ℝ, f x ∂gaussianReal 0 (1 / 2) =
      (√Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-x ^ 2) * f x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : NNReal) ≠ 0)]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal, sub_zero, one_div, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]
  have h2 : (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi := by ring
  have h2b : (2 : ℝ) * 2⁻¹ = 1 := by ring
  rw [h2, h2b, div_one]
  ring

lemma integral_prod_gaussianReal_half {f : ℝ × ℝ → ℝ}
    (hf1 : Integrable f ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))))
    (hf2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * f p)) :
    ∫ p : ℝ × ℝ, f p ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) =
      Real.pi⁻¹ * ∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * f p := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hf2 ⊢
  rw [integral_prod f hf1, integral_prod _ hf2]
  simp_rw [integral_gaussianReal_half, mul_left_comm (Real.exp _)]
  rw [integral_const_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [show -(x ^ 2 + y ^ 2) = -x ^ 2 + -y ^ 2 by ring, Real.exp_add]
  ring

lemma complexMeasure_eq_prod :
    complexMeasure = ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
      (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  let μ₀ := gaussianReal 0 (1 / 2)
  have mp := (measurePreserving_piFinTwo (fun _ : Fin 2 => μ₀)).symm
  have heq : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) =
      (fun x : Fin 2 → ℝ => (⟨x 0, x 1⟩ : ℂ)) ∘ (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm := by
    ext ⟨a, b⟩; rfl
  rw [complexMeasure, heq, ← Measure.map_map measurable_pairToComplex
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.measurable, mp.map_eq]

lemma integral_complexMeasure {f : ℂ → ℝ}
    (hf1 : Integrable f complexMeasure)
    (hf2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * f ⟨p.1, p.2⟩)) :
    ∫ w : ℂ, f w ∂complexMeasure =
      Real.pi⁻¹ * ∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * f ⟨p.1, p.2⟩ := by
  rw [complexMeasure_eq_prod] at hf1 ⊢
  have hm_mk : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    have heq : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      ext p; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.measurable_ofReal.comp measurable_fst).add
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const)
  have hf1' : Integrable (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩)
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) :=
    (integrable_map_measure hf1.aestronglyMeasurable hm_mk.aemeasurable).mp hf1
  rw [integral_map hm_mk.aemeasurable hf1.aestronglyMeasurable]
  exact integral_prod_gaussianReal_half hf1' hf2

lemma integral_complexMeasure_exp {b : ℝ} (hb : 0 < b) :
    ∫ w : ℂ, Real.exp (-b * ‖w‖ ^ 2) ∂complexMeasure = (1 + b)⁻¹ := by
  have hf1 : Integrable (fun w : ℂ => Real.exp (-b * ‖w‖ ^ 2)) complexMeasure :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖]))
  have hf2 : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2)) := by
    have heq : (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2)) =
        fun p => Real.exp (-(1 + b) * p.1 ^ 2) * Real.exp (-(1 + b) * p.2 ^ 2) := by
      ext p
      have hnorm : ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hnorm, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by linarith)).mul_prod (integrable_exp_neg_mul_sq (by linarith))
  rw [integral_complexMeasure hf1 hf2]
  have heq : (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2)) =
      fun p => Real.exp (-(1 + b) * p.1 ^ 2) * Real.exp (-(1 + b) * p.2 ^ 2) := by
    ext p
    have hnorm : ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [heq, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ => Real.exp (-(1 + b) * x ^ 2))
      (fun y : ℝ => Real.exp (-(1 + b) * y ^ 2)),
    integral_gaussian (1 + b), ← pow_two,
    Real.sq_sqrt (div_pos Real.pi_pos (by linarith)).le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma integral_complexMeasure_norm_exp {b : ℝ} (hb : 0 < b) :
    ∫ w : ℂ, ‖w‖ * Real.exp (-b * ‖w‖ ^ 2) ∂complexMeasure =
      √Real.pi / (2 * (1 + b) ^ (3 / 2 : ℝ)) := by
  have hf1 : Integrable (fun w : ℂ => ‖w‖ * Real.exp (-b * ‖w‖ ^ 2)) complexMeasure := by
    refine Integrable.of_bound (by fun_prop) (1 + b⁻¹) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    by_cases hw : ‖w‖ ≤ 1
    · calc
        ‖w‖ * Real.exp (-b * ‖w‖ ^ 2) ≤ 1 * 1 :=
          mul_le_mul hw (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])) (Real.exp_pos _).le zero_le_one
        _ ≤ 1 + b⁻¹ := by linarith [inv_pos.mpr hb]
    · push Not at hw
      have hexp : 1 + b * ‖w‖ ^ 2 ≤ Real.exp (b * ‖w‖ ^ 2) := by linarith [Real.add_one_le_exp (b * ‖w‖ ^ 2)]
      calc
        ‖w‖ * Real.exp (-b * ‖w‖ ^ 2) = ‖w‖ / Real.exp (b * ‖w‖ ^ 2) := by
          rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
        _ ≤ ‖w‖ / (1 + b * ‖w‖ ^ 2) := by gcongr
        _ ≤ ‖w‖ / (b * ‖w‖ ^ 2) := by gcongr; linarith
        _ = (b * ‖w‖)⁻¹ := by
          have hw0 : ‖w‖ ≠ 0 := by linarith
          field_simp
        _ ≤ b⁻¹ := by
          rw [inv_le_inv₀ (by positivity) hb]
          nlinarith
        _ ≤ 1 + b⁻¹ := by linarith
  have hf2 : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (‖(⟨p.1, p.2⟩ : ℂ)‖ * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))) := by
    have heq : (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (‖(⟨p.1, p.2⟩ : ℂ)‖ * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))) =
        fun p => √(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(1 + b) * (p.1 ^ 2 + p.2 ^ 2)) := by
      ext p
      have hnorm : ‖(⟨p.1, p.2⟩ : ℂ)‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
      rw [hnorm, Real.sq_sqrt (by positivity), ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact integrable_norm_exp_neg_mul_normSq (by linarith)
  rw [integral_complexMeasure hf1 hf2]
  have heq : (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (‖(⟨p.1, p.2⟩ : ℂ)‖ * Real.exp (-b * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))) =
      fun p => √(p.1 ^ 2 + p.2 ^ 2) * Real.exp (-(1 + b) * (p.1 ^ 2 + p.2 ^ 2)) := by
    ext p
    have hnorm : ‖(⟨p.1, p.2⟩ : ℂ)‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
    rw [hnorm, Real.sq_sqrt (by positivity), ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq, integral_norm_exp_neg_mul_normSq (by linarith)]
  have h1b : 0 < 1 + b := by linarith
  have hrpow : (1 + b) ^ (3 / 2 : ℝ) = (1 + b) * √(1 + b) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1b, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow, Real.sqrt_div Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma integral_norm_first_div_norm (m : ℕ) (hm : 0 < m) :
    ∫ z : Vec m, ‖z ⟨0, hm⟩‖ / ‖z‖ ∂vecMeasure m =
      ∏ k ∈ Finset.range (m - 1), (2 * ((k : ℝ) + 1)) / (2 * (k + 1) + 1) := by
  let i0 : Fin m := ⟨0, hm⟩
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hint_norm : Integrable (fun z : Vec m => ‖z i0‖ / ‖z‖) (vecMeasure m) := by
    refine Integrable.of_bound
      ((((PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) i0).measurable.norm).div
        continuous_norm.measurable).aestronglyMeasurable)
      1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hz : z = 0
    · simp [hz]
    · exact div_le_one_of_le₀ (PiLp.norm_apply_le z i0) (norm_nonneg _)
  have h_prod : ∫⁻ z : Vec m, ENNReal.ofReal (‖z i0‖ / ‖z‖) ∂vecMeasure m =
      ENNReal.ofReal (2 / √Real.pi) *
        ∫⁻ t : ℝ, ENNReal.ofReal (∫ z : Vec m, ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ∂vecMeasure m) ∂μt := by
    have hae : ∀ᵐ z ∂vecMeasure m, ENNReal.ofReal (‖z i0‖ / ‖z‖) =
        ENNReal.ofReal (2 / √Real.pi) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2)) ∂μt := by
      filter_upwards [vecMeasure_ne_zero_ae hm] with z hz
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hinv := inv_norm_eq_integral_exp hnorm
      have heq : ‖z i0‖ / ‖z‖ = (2 / √Real.pi) * ∫ t in Set.Ioi (0 : ℝ), ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) := by
        rw [div_eq_mul_inv, hinv, ← mul_assoc, mul_comm ‖z i0‖, mul_assoc, integral_const_mul]
      rw [heq, ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hint_t : IntegrableOn (fun t : ℝ => ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2)) (Set.Ioi 0) := by
        have h : (fun t : ℝ => ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2)) =
            fun t => ‖z i0‖ * Real.exp (-‖z‖ ^ 2 * t ^ 2) := by ext t; ring_nf
        rw [h]
        exact (integrable_exp_neg_mul_sq (sq_pos_of_pos hnorm)).const_mul _ |>.integrableOn
      rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity)]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
    congr 1
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hint_z : Integrable (fun z : Vec m => ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2)) (vecMeasure m) :=
      Integrable.of_bound (by fun_prop) (1 + (t ^ 2)⁻¹) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : ‖z i0‖ ≤ ‖z‖ := PiLp.norm_apply_le z i0
        calc
          ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ≤ ‖z‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ ≤ 1 + (t ^ 2)⁻¹ := by
            by_cases hz1 : ‖z‖ ≤ 1
            · calc
                ‖z‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ≤ 1 * 1 :=
                  mul_le_mul hz1 (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖z‖]))
                    (Real.exp_pos _).le zero_le_one
                _ ≤ 1 + (t ^ 2)⁻¹ := by linarith [inv_nonneg.mpr (sq_nonneg t)]
            · push Not at hz1
              have hexp := Real.add_one_le_exp (t ^ 2 * ‖z‖ ^ 2)
              calc
                ‖z‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) = ‖z‖ / Real.exp (t ^ 2 * ‖z‖ ^ 2) := by
                  rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
                _ ≤ ‖z‖ / (1 + t ^ 2 * ‖z‖ ^ 2) := by gcongr; linarith
                _ ≤ ‖z‖ / (t ^ 2 * ‖z‖ ^ 2) := by gcongr; linarith
                _ = (t ^ 2 * ‖z‖)⁻¹ := by field_simp
                _ ≤ (t ^ 2)⁻¹ := by
                  rw [inv_le_inv₀ (by positivity) (sq_pos_of_pos ht0)]
                  nlinarith
                _ ≤ 1 + (t ^ 2)⁻¹ := by linarith)
    rw [ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun _ => by positivity)]
  have h_inner : ∀ t : ℝ, 0 < t →
      ∫ z : Vec m, ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ∂vecMeasure m =
        (√Real.pi / 2) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) := by
    intro t ht
    rw [vecMeasure_eq_map_pi_complexMeasure m,
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    have hprod_eq : (fun x : Fin m → ℂ =>
        ‖WithLp.toLp 2 x i0‖ * Real.exp (-t ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) =
        fun x => ∏ k : Fin m, (if k = i0 then ‖x k‖ * Real.exp (-t ^ 2 * ‖x k‖ ^ 2)
          else Real.exp (-t ^ 2 * ‖x k‖ ^ 2)) := by
      ext x
      have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ k : Fin m, ‖x k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
      have hmul : ‖x i0‖ * ∏ k : Fin m, Real.exp (-t ^ 2 * ‖x k‖ ^ 2) =
          ∏ k : Fin m, (if k = i0 then ‖x k‖ * Real.exp (-t ^ 2 * ‖x k‖ ^ 2)
            else Real.exp (-t ^ 2 * ‖x k‖ ^ 2)) := by
        have hrest : ∏ k ∈ Finset.univ.erase i0,
            (if k = i0 then ‖x k‖ * Real.exp (-t ^ 2 * ‖x k‖ ^ 2) else Real.exp (-t ^ 2 * ‖x k‖ ^ 2)) =
            ∏ k ∈ Finset.univ.erase i0, Real.exp (-t ^ 2 * ‖x k‖ ^ 2) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          simp [(Finset.mem_erase.mp hk).1]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), if_pos rfl, hrest]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => Real.exp (-t ^ 2 * ‖x k‖ ^ 2)) (Finset.mem_univ i0),
          ← mul_assoc]
      simpa using hmul
    rw [hprod_eq, integral_fintype_prod_eq_prod
      (f := fun k (w : ℂ) => if k = i0 then ‖w‖ * Real.exp (-t ^ 2 * ‖w‖ ^ 2)
        else Real.exp (-t ^ 2 * ‖w‖ ^ 2))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ k ∈ Finset.univ.erase i0,
        ∫ w : ℂ, (if k = i0 then ‖w‖ * Real.exp (-t ^ 2 * ‖w‖ ^ 2)
          else Real.exp (-t ^ 2 * ‖w‖ ^ 2)) ∂complexMeasure =
        ((1 + t ^ 2)⁻¹) ^ (m - 1) := by
      have hcon : ∀ k ∈ Finset.univ.erase i0,
          ∫ w : ℂ, (if k = i0 then ‖w‖ * Real.exp (-t ^ 2 * ‖w‖ ^ 2)
            else Real.exp (-t ^ 2 * ‖w‖ ^ 2)) ∂complexMeasure = (1 + t ^ 2)⁻¹ := by
        intro k hk
        simp_rw [if_neg (Finset.mem_erase.mp hk).1]
        exact integral_complexMeasure_exp (sq_pos_of_pos ht)
      rw [Finset.prod_congr rfl hcon, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin]
    have hfirst : ∫ w : ℂ, (if i0 = i0 then ‖w‖ * Real.exp (-t ^ 2 * ‖w‖ ^ 2)
          else Real.exp (-t ^ 2 * ‖w‖ ^ 2)) ∂complexMeasure =
        √Real.pi / (2 * (1 + t ^ 2) ^ (3 / 2 : ℝ)) := by
      simpa using integral_complexMeasure_norm_exp (sq_pos_of_pos ht)
    rw [hfirst, hrest]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [← Real.rpow_neg_one (1 + t ^ 2), ← Real.rpow_natCast ((1 + t ^ 2) ^ (-(1 : ℝ))) (m - 1),
      ← Real.rpow_mul hpos.le, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hpos.le]
    have hpow : ((1 + t ^ 2) ^ (-(3 / 2 : ℝ))) * ((1 + t ^ 2) ^ ((-1 : ℝ) * ((m - 1 : ℕ) : ℝ))) =
        (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [this]
      ring
    calc
      (√Real.pi * (2⁻¹ * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)))) *
          ((1 + t ^ 2) ^ ((-1 : ℝ) * ((m - 1 : ℕ) : ℝ)))
          = (√Real.pi / 2) * (((1 + t ^ 2) ^ (-(3 / 2 : ℝ))) *
              ((1 + t ^ 2) ^ ((-1 : ℝ) * ((m - 1 : ℕ) : ℝ)))) := by ring
      _ = (√Real.pi / 2) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2)) := by rw [hpow]
  have hint_t : IntegrableOn (fun t : ℝ => (√Real.pi / 2) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))) (Set.Ioi 0) :=
    (integrableOn_Ioi_one_add_sq_rpow m hm).const_mul _
  have hlhs : ENNReal.ofReal (∫ z : Vec m, ‖z i0‖ / ‖z‖ ∂vecMeasure m) =
      ∫⁻ z : Vec m, ENNReal.ofReal (‖z i0‖ / ‖z‖) ∂vecMeasure m :=
    ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ => by positivity)
  have hrhs : ∫⁻ t : ℝ, ENNReal.ofReal (∫ z : Vec m, ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ∂vecMeasure m) ∂μt =
      ENNReal.ofReal ((√Real.pi / 2) * ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))) := by
    have hae_t : ∀ᵐ t ∂μt, ENNReal.ofReal (∫ z : Vec m, ‖z i0‖ * Real.exp (-t ^ 2 * ‖z‖ ^ 2) ∂vecMeasure m) =
        ENNReal.ofReal ((√Real.pi / 2) * (1 + t ^ 2) ^ (-((m : ℝ) + 1 / 2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [h_inner t ht]
    rw [lintegral_congr_ae hae_t, ← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity),
      integral_const_mul]
  rw [← hlhs, hrhs, ← ENNReal.ofReal_mul (by positivity)] at h_prod
  have h_real := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity) (by positivity)).mp h_prod
  rw [h_real, ← mul_assoc]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show (2 / √Real.pi) * (√Real.pi / 2) = 1 by field_simp, one_mul]
  exact integral_Ioi_one_add_sq_rpow m hm

lemma continuous_vec_coord {m : ℕ} (k : Fin m) : Continuous (fun z : Vec m => z k) :=
  PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) k

lemma continuous_toVec {m : ℕ} : Continuous (toVec (m := m)) :=
  PiLp.continuous_toLp 2 (fun _ : Fin m => ℂ)

lemma measurable_sampleToVec {n m : ℕ} (i : Fin n) :
    Measurable (fun z : Sample n m => sampleToVec z i) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun k => measurable_obs i k)

lemma integral_norm_first_sq_div_norm_sq (m : ℕ) (hm : 0 < m) :
    ∫ z : Vec m, ‖z ⟨0, hm⟩‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m = (m : ℝ)⁻¹ := by
  let i0 : Fin m := ⟨0, hm⟩
  have hmeas_k : ∀ k : Fin m, Measurable (fun z : Vec m => ‖z k‖ ^ 2 / ‖z‖ ^ 2) := fun k =>
    ((continuous_vec_coord k).measurable.norm.pow_const 2).div (continuous_norm.measurable.pow_const 2)
  have h_eq : ∀ k : Fin m,
      ∫ z : Vec m, ‖z k‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m =
        ∫ z : Vec m, ‖z i0‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m := by
    intro k
    let U : Vec m ≃ₗᵢ[ℂ] Vec m := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap i0 k)
    have hmap := map_linearIsometryEquiv_vecMeasure U
    have hint : AEStronglyMeasurable (fun z : Vec m => ‖z k‖ ^ 2 / ‖z‖ ^ 2) ((vecMeasure m).map U) :=
      (hmeas_k k).aestronglyMeasurable
    calc
      ∫ z : Vec m, ‖z k‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m
          = ∫ z : Vec m, ‖z k‖ ^ 2 / ‖z‖ ^ 2 ∂((vecMeasure m).map U) := by rw [hmap]
      _ = ∫ z : Vec m, ‖(U z) k‖ ^ 2 / ‖U z‖ ^ 2 ∂vecMeasure m :=
          integral_map U.continuous.measurable.aemeasurable hint
      _ = ∫ z : Vec m, ‖z i0‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          have hnorm : ‖U z‖ = ‖z‖ := U.norm_map z
          have hk : (U z) k = z i0 := by simp [U, Equiv.swap_apply_right]
          dsimp only
          rw [hnorm, hk]
  have hint_k : ∀ k : Fin m, Integrable (fun z : Vec m => ‖z k‖ ^ 2 / ‖z‖ ^ 2) (vecMeasure m) := by
    intro k
    refine Integrable.of_bound (hmeas_k k).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : z = 0
    · simp [hz]
    · exact div_le_one_of_le₀ (sq_le_sq' (by linarith [norm_nonneg (z k), norm_nonneg z])
        (PiLp.norm_apply_le z k)) (sq_nonneg _)
  have hsum : ∑ k : Fin m, ∫ z : Vec m, ‖z k‖ ^ 2 / ‖z‖ ^ 2 ∂vecMeasure m = 1 := by
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    have hae : ∀ᵐ z ∂vecMeasure m, (∑ k : Fin m, ‖z k‖ ^ 2 / ‖z‖ ^ 2) = 1 := by
      filter_upwards [vecMeasure_ne_zero_ae hm] with z hz
      rw [← Finset.sum_div]
      have hnorm : ∑ k : Fin m, ‖z k‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hnorm, div_self (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne']
    rw [integral_congr_ae hae, integral_const]
    simp
  simp_rw [h_eq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact eq_inv_of_mul_eq_one_right (by linarith)

def gFunc (c : ℝ) : ℝ :=
  ∫ z : Vec 2, (phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).re ∂vecMeasure 2

lemma gFunc_one : gFunc 1 = 1 := by
  unfold gFunc
  have heq : ∀ z : Vec 2,
      (phase (z 0) * conj (phase ((1 : ℝ) • z 0 + √(1 - 1 ^ 2) • z 1))).re = 1 := by
    intro z
    simp only [one_smul, one_pow, sub_self, Real.sqrt_zero, zero_smul, add_zero]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
    norm_num
  simp_rw [heq, integral_const]
  simp

lemma gFunc_abs_le_one (c : ℝ) : |gFunc c| ≤ 1 := by
  unfold gFunc
  calc
    |gFunc c| = ‖∫ z : Vec 2, (phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).re ∂vecMeasure 2‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : Vec 2, ‖(phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).re‖ ∂vecMeasure 2 :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Vec 2, (1 : ℝ) ∂vecMeasure 2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _) ?_
      refine ae_of_all _ fun z => ?_
      calc
        ‖(phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).re‖
            ≤ ‖phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))‖ := Complex.abs_re_le_norm _
        _ = ‖phase (z 0)‖ * ‖phase (c • z 0 + √(1 - c ^ 2) • z 1)‖ := by rw [norm_mul, norm_conj]
        _ = 1 := by rw [norm_phase, norm_phase, mul_one]
    _ = 1 := by simp

lemma gFunc_im_zero (c : ℝ) :
    ∫ z : Vec 2, (phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).im ∂vecMeasure 2 = 0 := by
  let f : Vec 2 → ℝ := fun z => (phase (z 0) * conj (phase (c • z 0 + √(1 - c ^ 2) • z 1))).im
  let Cconj : Vec 2 → Vec 2 := fun z => toVec fun k => conj (z k)
  have hf_meas0 : Measurable f := by
    dsimp [f]
    have hp : Measurable phase := by
      unfold phase
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
    refine Complex.continuous_im.measurable.comp ?_
    refine (hp.comp (continuous_vec_coord 0).measurable).mul ?_
    refine Complex.continuous_conj.measurable.comp (hp.comp ?_)
    exact (((continuous_const (y := c)).smul (continuous_vec_coord (m := 2) 0)).add
      ((continuous_const (y := √(1 - c ^ 2))).smul (continuous_vec_coord (m := 2) 1))).measurable
  have hCconj_cont : Continuous Cconj :=
    continuous_toVec.comp (continuous_pi fun k => Complex.continuous_conj.comp (continuous_vec_coord k))
  have h1 : ∫ z : Vec 2, f z ∂vecMeasure 2 = ∫ z : Vec 2, f (Cconj z) ∂vecMeasure 2 := by
    conv_lhs => rw [← map_conj_vecMeasure 2]
    exact integral_map hCconj_cont.measurable.aemeasurable hf_meas0.aestronglyMeasurable
  have h2 : ∀ z : Vec 2, f (Cconj z) = -f z := by
    intro z
    dsimp [f, Cconj, toVec]
    have hc0 : phase (conj (z 0)) = conj (phase (z 0)) := phase_conj (z 0)
    have hc1 : conj ((c : ℂ) * z 0 + (√(1 - c ^ 2) : ℂ) * z 1) =
        (c : ℂ) * conj (z 0) + (√(1 - c ^ 2) : ℂ) * conj (z 1) := by
      simp
    rw [hc0, ← hc1, phase_conj, conj_conj]
    have hmul : conj (phase (z 0)) * phase ((c : ℂ) * z 0 + (√(1 - c ^ 2) : ℂ) * z 1) =
        conj (phase (z 0) * conj (phase ((c : ℂ) * z 0 + (√(1 - c ^ 2) : ℂ) * z 1))) := by
      simp
    rw [hmul, Complex.conj_im]
  simp_rw [h2, integral_neg] at h1
  linarith

lemma integrableOn_Ioi_denom_inv {c : ℝ} (hc1 : c < 1) (hc0 : 0 ≤ c) :
    Integrable (fun p : ℝ × ℝ =>
        (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  have hdom : Integrable (fun p : ℝ × ℝ =>
      ((1 - c ^ 2) ^ 2)⁻¹ * (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
    (integrableOn_Ioi_inv_one_add_sq_sq.mul_prod integrableOn_Ioi_inv_one_add_sq_sq).const_mul _
  have hm_inv : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    refine Measurable.aestronglyMeasurable (Measurable.inv (Measurable.pow_const ?_ 2))
    exact (((measurable_const.add (measurable_fst.pow_const 2)).mul
      (measurable_const.add (measurable_snd.pow_const 2))).sub
      (((measurable_fst.pow_const 2).mul (measurable_snd.pow_const 2)).mul measurable_const))
  refine hdom.mono' hm_inv (ae_of_all _ fun p => ?_)
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hD_ge : (1 - c ^ 2) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤
      (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 := by
    have hsq : p.1 ^ 2 * p.2 ^ 2 ≤ (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    nlinarith [sq_nonneg c]
  have hD_pos : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 := by
    have h_eq : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 =
        1 + p.1 ^ 2 + p.2 ^ 2 + p.1 ^ 2 * p.2 ^ 2 * (1 - c ^ 2) := by ring
    rw [h_eq]
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq_le : ((1 - c ^ 2) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))) ^ 2 ≤
      ((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD_ge 2
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc
    1 = ((1 - c ^ 2) ^ 2)⁻¹ * ((1 - c ^ 2) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))) ^ 2 *
          (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹) := by
      have h1 : (1 - c ^ 2) ≠ 0 := h1c.ne'
      have h2 : 1 + p.1 ^ 2 ≠ 0 := by positivity
      have h3 : 1 + p.2 ^ 2 ≠ 0 := by positivity
      field_simp
    _ ≤ ((1 - c ^ 2) ^ 2)⁻¹ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2 *
          (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹) := by
      gcongr
    _ = ((1 - c ^ 2) ^ 2)⁻¹ * (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹) *
          ((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2 := by ring

def gPairIntegrand (c s t : ℝ) (z : Vec 2) : ℝ :=
  (z 0 * conj ((c : ℂ) * z 0 + (√(1 - c ^ 2) : ℂ) * z 1)).re *
    Real.exp (-s ^ 2 * ‖z 0‖ ^ 2 - t ^ 2 * ‖(c : ℂ) * z 0 + (√(1 - c ^ 2) : ℂ) * z 1‖ ^ 2)

lemma measurable_gPairIntegrand (c : ℝ) :
    Measurable (fun x : (ℝ × ℝ) × Vec 2 => gPairIntegrand c x.1.1 x.1.2 x.2) := by
  dsimp [gPairIntegrand]
  refine Measurable.mul ?_ (Real.continuous_exp.measurable.comp ?_)
  · refine Complex.continuous_re.measurable.comp ?_
    exact ((continuous_vec_coord 0).measurable.comp measurable_snd).mul
      (Complex.continuous_conj.measurable.comp
        (((continuous_const.mul (continuous_vec_coord 0)).add
          (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd))
  · refine Measurable.sub ?_ ?_
    · exact ((measurable_fst.fst.pow measurable_const).neg).mul
        ((continuous_norm.measurable.comp ((continuous_vec_coord 0).measurable.comp measurable_snd)).pow measurable_const)
    · exact ((measurable_fst.snd.pow measurable_const)).mul
        ((continuous_norm.measurable.comp (((continuous_const.mul (continuous_vec_coord 0)).add
          (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd)).pow measurable_const)

lemma gPair_alg (x00 x01 x10 x11 c b s t : ℝ) :
    ((⟨x00, x01⟩ : ℂ) * conj ((c : ℂ) * ⟨x00, x01⟩ + (b : ℂ) * ⟨x10, x11⟩)).re *
      Real.exp (-s ^ 2 * ‖(⟨x00, x01⟩ : ℂ)‖ ^ 2 -
        t ^ 2 * ‖(c : ℂ) * ⟨x00, x01⟩ + (b : ℂ) * ⟨x10, x11⟩‖ ^ 2) =
    ((x00 * (c * x00 + b * x10)) * Real.exp (-s ^ 2 * x00 ^ 2 - t ^ 2 * (c * x00 + b * x10) ^ 2)) *
      Real.exp (-s ^ 2 * x01 ^ 2 - t ^ 2 * (c * x01 + b * x11) ^ 2) +
    Real.exp (-s ^ 2 * x00 ^ 2 - t ^ 2 * (c * x00 + b * x10) ^ 2) *
      ((x01 * (c * x01 + b * x11)) * Real.exp (-s ^ 2 * x01 ^ 2 - t ^ 2 * (c * x01 + b * x11) ^ 2)) := by
  have hre : ((⟨x00, x01⟩ : ℂ) * conj ((c : ℂ) * ⟨x00, x01⟩ + (b : ℂ) * ⟨x10, x11⟩)).re =
      x00 * (c * x00 + b * x10) + x01 * (c * x01 + b * x11) := by
    simp; ring
  have hn0 : ‖(⟨x00, x01⟩ : ℂ)‖ ^ 2 = x00 ^ 2 + x01 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1 : ‖(c : ℂ) * ⟨x00, x01⟩ + (b : ℂ) * ⟨x10, x11⟩‖ ^ 2 =
      (c * x00 + b * x10) ^ 2 + (c * x01 + b * x11) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hexp : Real.exp (-s ^ 2 * (x00 ^ 2 + x01 ^ 2) -
        t ^ 2 * ((c * x00 + b * x10) ^ 2 + (c * x01 + b * x11) ^ 2)) =
      Real.exp (-s ^ 2 * x00 ^ 2 - t ^ 2 * (c * x00 + b * x10) ^ 2) *
      Real.exp (-s ^ 2 * x01 ^ 2 - t ^ 2 * (c * x01 + b * x11) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hre, hn0, hn1, hexp]
  set E1 := Real.exp (-s ^ 2 * x00 ^ 2 - t ^ 2 * (c * x00 + b * x10) ^ 2)
  set E2 := Real.exp (-s ^ 2 * x01 ^ 2 - t ^ 2 * (c * x01 + b * x11) ^ 2)
  ring

lemma gFunc_D_alg (u v w : ℝ) :
    (1 + u) * (1 + v) - u * v * w ^ 2 = 1 + u + v + u * v * (1 - w ^ 2) := by ring

lemma gFunc_exp_alg (x y u q : ℝ) :
    -(x ^ 2 + y ^ 2) + (-u * x ^ 2 - q) = -(1 + u) * x ^ 2 - y ^ 2 - q := by ring

lemma measurePreserving_Phi4 :
    let μ₀ := gaussianReal 0 (1 / 2)
    let Φ4 : (Fin 2 × Fin 2 → ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun x => ((x (0, 0), x (1, 0)), (x (0, 1), x (1, 1)))
    MeasurePreserving Φ4 (Measure.pi fun _ : Fin 2 × Fin 2 => μ₀)
      ((μ₀.prod μ₀).prod (μ₀.prod μ₀)) := by
  intro μ₀ Φ4
  let e_idx : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun ⟨i, j⟩ => if j = 0 then Sum.inl i else Sum.inr i
      invFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp
      right_inv := fun s => by rcases s with i | i <;> simp }
  have mp1 := measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => μ₀) e_idx
  have mp2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ₀)
  have mp3 := (measurePreserving_piFinTwo (fun _ : Fin 2 => μ₀)).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 => μ₀))
  have mp_e4 := mp3.comp (mp2.comp mp1)
  have hfun :
      (Prod.map ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ)
          ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin 2 => ℝ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ) e_idx)) = Φ4 := by
    funext x
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [Φ4, e_idx, MeasurableEquiv.piFinTwo, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  exact hfun ▸ mp_e4

def gE_fn (c s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + √(1 - c ^ 2) * p.2) ^ 2)

def gL_fn (c s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 * (c * p.1 + √(1 - c ^ 2) * p.2)) *
    Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + √(1 - c ^ 2) * p.2) ^ 2)

lemma gFunc_gE_gL_vals {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (s t : ℝ) :
    let D := (1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2
    let μ₀ := gaussianReal 0 (1 / 2)
    Integrable (gE_fn c s t) (μ₀.prod μ₀) ∧
    Integrable (gL_fn c s t) (μ₀.prod μ₀) ∧
    (∫ p : ℝ × ℝ, gE_fn c s t p ∂(μ₀.prod μ₀) = 1 / √D) ∧
    (∫ p : ℝ × ℝ, gL_fn c s t p ∂(μ₀.prod μ₀) = c / (2 * D * √D)) := by
  intro D μ₀
  let b := √(1 - c ^ 2)
  let a := s ^ 2
  let d := t ^ 2
  let gE : ℝ × ℝ → ℝ := gE_fn c s t
  let gL : ℝ × ℝ → ℝ := gL_fn c s t
  have ⟨hie, hil, hiev, hilv⟩ := gaussian_corr_exp_integrals (sq_nonneg s) (sq_nonneg t) hc0 hc1
  let fE : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)
  let fL : ℝ × ℝ → ℝ := fun p =>
    (p.1 * (c * p.1 + b * p.2)) *
      Real.exp (-(1 + a) * p.1 ^ 2 - p.2 ^ 2 - d * (c * p.1 + b * p.2) ^ 2)
  have hgE_cont : Continuous gE := by
    change Continuous (fun p : ℝ × ℝ => Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + √(1 - c ^ 2) * p.2) ^ 2))
    fun_prop
  have hgL_cont : Continuous gL := by
    change Continuous (fun p : ℝ × ℝ => (p.1 * (c * p.1 + √(1 - c ^ 2) * p.2)) *
      Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + √(1 - c ^ 2) * p.2) ^ 2))
    fun_prop
  have hfE_prod : Integrable gE (μ₀.prod μ₀) := by
    refine Integrable.of_bound hgE_cont.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    dsimp only [gE, gE_fn]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have h1 : 0 ≤ s ^ 2 * p.1 ^ 2 := mul_nonneg (sq_nonneg s) (sq_nonneg p.1)
      have h2 : 0 ≤ t ^ 2 * (c * p.1 + b * p.2) ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
      linarith)
  have hfL_prod : Integrable gL (μ₀.prod μ₀) := by
    have hbd : Integrable (fun p : ℝ × ℝ => |p.1| * (|p.1| + |p.2|)) (μ₀.prod μ₀) := by
      have hx1 : Integrable (fun x : ℝ => x ^ 2) μ₀ := by
        have hm2 : MemLp (id : ℝ → ℝ) 2 μ₀ := IsGaussian.memLp_id μ₀ 2 (by norm_num)
        simpa using hm2.integrable_sq
      have hx2 : Integrable (fun x : ℝ => |x|) μ₀ := by
        have hm1 : MemLp (id : ℝ → ℝ) 1 μ₀ := IsGaussian.memLp_id μ₀ 1 (by norm_num)
        simpa [Real.norm_eq_abs] using (hm1.integrable le_rfl).norm
      have heq : (fun p : ℝ × ℝ => |p.1| * (|p.1| + |p.2|)) =
          fun p => p.1 ^ 2 + |p.1| * |p.2| := by
        ext p; rw [mul_add, ← sq, sq_abs]
      rw [heq]
      exact (hx1.comp_fst μ₀).add (hx2.mul_prod hx2)
    refine hbd.mono' hgL_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [gL, gL_fn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + b * p.2) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have h1 : 0 ≤ s ^ 2 * p.1 ^ 2 := mul_nonneg (sq_nonneg s) (sq_nonneg p.1)
        have h2 : 0 ≤ t ^ 2 * (c * p.1 + b * p.2) ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
        linarith)
    have hb_le : b ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg c))
    have hlin : |p.1 * (c * p.1 + b * p.2)| ≤ |p.1| * (|p.1| + |p.2|) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc
        |c * p.1 + b * p.2| ≤ |c * p.1| + |b * p.2| := abs_add_le _ _
        _ ≤ |p.1| + |p.2| := by
          rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hc1.le)
            (mul_le_of_le_one_left (abs_nonneg _) hb_le)
    calc
      |p.1 * (c * p.1 + b * p.2)| * Real.exp (-s ^ 2 * p.1 ^ 2 - t ^ 2 * (c * p.1 + b * p.2) ^ 2)
          ≤ (|p.1| * (|p.1| + |p.2|)) * 1 := mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
      _ = |p.1| * (|p.1| + |p.2|) := mul_one _
  have hD_eq : (1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2 = D := rfl
  have hgE_val : ∫ p : ℝ × ℝ, gE p ∂(μ₀.prod μ₀) = 1 / √D := by
    have hf2 : (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * gE p) = fE := by
      ext p; dsimp only [gE, gE_fn, fE, a, d, b]; rw [← Real.exp_add]; congr 1; exact gFunc_exp_alg p.1 p.2 (s ^ 2) _
    rw [integral_prod_gaussianReal_half hfE_prod (hf2 ▸ hie), hf2, hiev, hD_eq,
      ← mul_div_assoc, inv_mul_cancel₀ Real.pi_ne_zero]
  have hgL_val : ∫ p : ℝ × ℝ, gL p ∂(μ₀.prod μ₀) = c / (2 * D * √D) := by
    have hf2 : (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * gL p) = fL := by
      ext p; dsimp only [gL, gL_fn, fL, a, d, b]; rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 1; congr 1; exact gFunc_exp_alg p.1 p.2 (s ^ 2) _
    rw [integral_prod_gaussianReal_half hfL_prod (hf2 ▸ hil), hf2, hilv, hD_eq,
      ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  exact ⟨hfE_prod, hfL_prod, hgE_val, hgL_val⟩

lemma gPair_rawToVec (c s t : ℝ) (x : Fin 2 × Fin 2 → ℝ) :
    gPairIntegrand c s t (rawToVec x) =
      gL_fn c s t (x (0, 0), x (1, 0)) * gE_fn c s t (x (0, 1), x (1, 1)) +
      gE_fn c s t (x (0, 0), x (1, 0)) * gL_fn c s t (x (0, 1), x (1, 1)) := by
  dsimp only [gPairIntegrand, rawToVec, toVec, gL_fn, gE_fn]
  exact gPair_alg (x (0, 0)) (x (0, 1)) (x (1, 0)) (x (1, 1)) c (√(1 - c ^ 2)) s t

lemma integral_Phi4_sum_mul {gE gL : ℝ × ℝ → ℝ}
    (hfE : Integrable gE ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))))
    (hfL : Integrable gL ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) :
    ∫ x : Fin 2 × Fin 2 → ℝ,
      (gL (x (0, 0), x (1, 0)) * gE (x (0, 1), x (1, 1)) +
       gE (x (0, 0), x (1, 0)) * gL (x (0, 1), x (1, 1)))
      ∂(Measure.pi fun _ : Fin 2 × Fin 2 => gaussianReal 0 (1 / 2)) =
    (∫ p : ℝ × ℝ, gL p ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) *
    (∫ q : ℝ × ℝ, gE q ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) +
    (∫ p : ℝ × ℝ, gE p ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) *
    (∫ q : ℝ × ℝ, gL q ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) := by
  let μ₀ := gaussianReal 0 (1 / 2)
  let Φ4 : (Fin 2 × Fin 2 → ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x => ((x (0, 0), x (1, 0)), (x (0, 1), x (1, 1)))
  have hΦ4_mp : MeasurePreserving Φ4 (Measure.pi fun _ : Fin 2 × Fin 2 => μ₀)
      ((μ₀.prod μ₀).prod (μ₀.prod μ₀)) := measurePreserving_Phi4
  have hsum_int : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => gL pq.1 * gE pq.2 + gE pq.1 * gL pq.2)
      ((μ₀.prod μ₀).prod (μ₀.prod μ₀)) :=
    (hfL.mul_prod hfE).add (hfE.mul_prod hfL)
  have hsum_aem : AEStronglyMeasurable
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => gL pq.1 * gE pq.2 + gE pq.1 * gL pq.2)
      ((Measure.pi fun _ : Fin 2 × Fin 2 => μ₀).map Φ4) := by
    rw [hΦ4_mp.map_eq]
    exact hsum_int.aestronglyMeasurable
  calc
    ∫ x : Fin 2 × Fin 2 → ℝ,
        (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => gL pq.1 * gE pq.2 + gE pq.1 * gL pq.2) (Φ4 x)
        ∂(Measure.pi fun _ : Fin 2 × Fin 2 => μ₀)
        = ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), gL pq.1 * gE pq.2 + gE pq.1 * gL pq.2
            ∂((μ₀.prod μ₀).prod (μ₀.prod μ₀)) := by
          rw [← integral_map hΦ4_mp.measurable.aemeasurable hsum_aem, hΦ4_mp.map_eq]
    _ = (∫ pq : (ℝ × ℝ) × (ℝ × ℝ), gL pq.1 * gE pq.2 ∂((μ₀.prod μ₀).prod (μ₀.prod μ₀))) +
        (∫ pq : (ℝ × ℝ) × (ℝ × ℝ), gE pq.1 * gL pq.2 ∂((μ₀.prod μ₀).prod (μ₀.prod μ₀))) :=
          integral_add (hfL.mul_prod hfE) (hfE.mul_prod hfL)
    _ = (∫ p : ℝ × ℝ, gL p ∂(μ₀.prod μ₀)) * (∫ q : ℝ × ℝ, gE q ∂(μ₀.prod μ₀)) +
        (∫ p : ℝ × ℝ, gE p ∂(μ₀.prod μ₀)) * (∫ q : ℝ × ℝ, gL q ∂(μ₀.prod μ₀)) := by
          rw [integral_prod_mul gL gE, integral_prod_mul gE gL]

lemma integral_vecMeasure_rawToVec (f : Vec 2 → ℝ) (hf : Measurable f) :
    ∫ z : Vec 2, f z ∂vecMeasure 2 =
      ∫ x : Fin 2 × Fin 2 → ℝ, f (rawToVec x)
        ∂(Measure.pi fun _ : Fin 2 × Fin 2 => gaussianReal 0 (1 / 2)) := by
  rw [vecMeasure, integral_map measurable_rawToVec.aemeasurable hf.aestronglyMeasurable]

lemma gFunc_inner_st_integral_aux {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (s t : ℝ) :
    let D := (1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2
    ∫ z : Vec 2, gPairIntegrand c s t z ∂vecMeasure 2 =
      c / (2 * D * √D) * (1 / √D) + 1 / √D * (c / (2 * D * √D)) := by
  intro D
  obtain ⟨hfE_prod, hfL_prod, hgE_val, hgL_val⟩ := gFunc_gE_gL_vals hc0 hc1 s t
  have hFs_meas : Measurable (fun z : Vec 2 => gPairIntegrand c s t z) :=
    (measurable_gPairIntegrand c).comp ((measurable_const (a := (s, t))).prodMk measurable_id)
  have h1 := integral_vecMeasure_rawToVec (fun z : Vec 2 => gPairIntegrand c s t z) hFs_meas
  have h2 : (∫ x : Fin 2 × Fin 2 → ℝ, gPairIntegrand c s t (rawToVec x)
        ∂(Measure.pi fun _ : Fin 2 × Fin 2 => gaussianReal 0 (1 / 2))) =
      ∫ x : Fin 2 × Fin 2 → ℝ,
        (gL_fn c s t (x (0, 0), x (1, 0)) * gE_fn c s t (x (0, 1), x (1, 1)) +
         gE_fn c s t (x (0, 0), x (1, 0)) * gL_fn c s t (x (0, 1), x (1, 1)))
        ∂(Measure.pi fun _ : Fin 2 × Fin 2 => gaussianReal 0 (1 / 2)) := by
    congr 1; funext x; exact gPair_rawToVec c s t x
  have h3 := integral_Phi4_sum_mul hfE_prod hfL_prod
  have h4 : (∫ p : ℝ × ℝ, gL_fn c s t p ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) *
      (∫ q : ℝ × ℝ, gE_fn c s t q ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) +
      (∫ p : ℝ × ℝ, gE_fn c s t p ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) *
      (∫ q : ℝ × ℝ, gL_fn c s t q ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) =
      c / (2 * D * √D) * (1 / √D) + 1 / √D * (c / (2 * D * √D)) := by
    rw [hgL_val, hgE_val]
  exact h1.trans (h2.trans (h3.trans h4))

lemma gFunc_inner_st_integral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (s t : ℝ) :
    ∫ z : Vec 2, gPairIntegrand c s t z ∂vecMeasure 2 =
      c * (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ := by
  let D := (1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2
  have hD_pos : 0 < D := by
    have h_eq : D = 1 + s ^ 2 + t ^ 2 + s ^ 2 * t ^ 2 * (1 - c ^ 2) := gFunc_D_alg (s ^ 2) (t ^ 2) c
    have h1c : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr (by rw [sq]; exact mul_le_one₀ hc1.le hc0 hc1.le)
    have h3 : 0 ≤ s ^ 2 * t ^ 2 * (1 - c ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg t)) h1c
    rw [h_eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg s)) (sq_nonneg t)) h3
  rw [gFunc_inner_st_integral_aux hc0 hc1 s t]
  have hD_sq : √D * √D = D := Real.mul_self_sqrt hD_pos.le
  calc
    c / (2 * D * √D) * (1 / √D) + 1 / √D * (c / (2 * D * √D))
        = (2 * c) / (2 * (D * (√D * √D))) := by
          rw [mul_comm (1 / √D), ← two_mul, div_mul_div_comm, mul_one, mul_div_assoc']
          congr 1; rw [mul_assoc, mul_assoc]
    _ = c / (D * (√D * √D)) := mul_div_mul_left c (D * (√D * √D)) two_ne_zero
    _ = c / (D ^ 2) := by rw [hD_sq, sq]
    _ = c * ((D ^ 2)⁻¹) := by rw [div_eq_mul_inv]

lemma gFunc_eq_double_integral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    gFunc c = (4 * c / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ := by
  let b := √(1 - c ^ 2)
  let u : Vec 2 := toVec ![c, b]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h2 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, toVec, Fin.sum_univ_two, b, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - c ^ 2)]
    rw [h0] at h2
    norm_num at h2
  have hae_y : ∀ᵐ z ∂vecMeasure 2, (c : ℂ) * z 0 + (b : ℂ) * z 1 ≠ 0 := by
    filter_upwards [vecMeasure_inner_ae_ne_zero (m := 2) (by norm_num) hu_ne] with z hz
    have hin : inner ℂ u z = (c : ℂ) * z 0 + (b : ℂ) * z 1 := by
      rw [PiLp.inner_apply]
      simp [u, toVec, Fin.sum_univ_two, mul_comm]
    rwa [← hin]
  have hae_z0 : ∀ᵐ z ∂vecMeasure 2, z 0 ≠ 0 := vecMeasure_coord_ae_ne_zero 0
  let μst : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))
  let F : (ℝ × ℝ) × Vec 2 → ℝ := fun ⟨⟨s, t⟩, z⟩ =>
    (z 0 * conj ((c : ℂ) * z 0 + (b : ℂ) * z 1)).re *
      Real.exp (-s ^ 2 * ‖z 0‖ ^ 2 - t ^ 2 * ‖(c : ℂ) * z 0 + (b : ℂ) * z 1‖ ^ 2)
  have hF_meas : Measurable F := by
    dsimp [F]
    refine Measurable.mul ?_ (Real.continuous_exp.measurable.comp ?_)
    · refine Complex.continuous_re.measurable.comp ?_
      exact ((continuous_vec_coord 0).measurable.comp measurable_snd).mul
        (Complex.continuous_conj.measurable.comp
          (((continuous_const.mul (continuous_vec_coord 0)).add
            (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd))
    · refine Measurable.sub ?_ ?_
      · exact ((measurable_fst.fst.pow measurable_const).neg).mul
          ((continuous_norm.measurable.comp ((continuous_vec_coord 0).measurable.comp measurable_snd)).pow measurable_const)
      · exact ((measurable_fst.snd.pow measurable_const)).mul
          ((continuous_norm.measurable.comp (((continuous_const.mul (continuous_vec_coord 0)).add
            (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd)).pow measurable_const)
  have hF_int : Integrable F (μst.prod (vecMeasure 2)) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : ∀ p : (ℝ × ℝ) × Vec 2, ENNReal.ofReal ‖F p‖ ≤
        ENNReal.ofReal (‖p.2 0‖ * ‖(c : ℂ) * p.2 0 + (b : ℂ) * p.2 1‖ *
          Real.exp (-p.1.1 ^ 2 * ‖p.2 0‖ ^ 2 - p.1.2 ^ 2 * ‖(c : ℂ) * p.2 0 + (b : ℂ) * p.2 1‖ ^ 2)) := by
      intro ⟨⟨s, t⟩, z⟩
      rw [Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc
        |(z 0 * conj ((c : ℂ) * z 0 + (b : ℂ) * z 1)).re|
            ≤ ‖z 0 * conj ((c : ℂ) * z 0 + (b : ℂ) * z 1)‖ := Complex.abs_re_le_norm _
        _ = ‖z 0‖ * ‖(c : ℂ) * z 0 + (b : ℂ) * z 1‖ := by rw [norm_mul, norm_conj]
    have hbound_meas : Measurable (fun p : (ℝ × ℝ) × Vec 2 => ENNReal.ofReal (‖p.2 0‖ *
        ‖(c : ℂ) * p.2 0 + (b : ℂ) * p.2 1‖ *
        Real.exp (-p.1.1 ^ 2 * ‖p.2 0‖ ^ 2 - p.1.2 ^ 2 * ‖(c : ℂ) * p.2 0 + (b : ℂ) * p.2 1‖ ^ 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      refine Measurable.mul ?_ (Real.continuous_exp.measurable.comp ?_)
      · exact (continuous_norm.measurable.comp ((continuous_vec_coord 0).measurable.comp measurable_snd)).mul
          (continuous_norm.measurable.comp (((continuous_const.mul (continuous_vec_coord 0)).add
            (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd))
      · refine Measurable.sub ?_ ?_
        · exact ((measurable_fst.fst.pow measurable_const).neg).mul
            ((continuous_norm.measurable.comp ((continuous_vec_coord 0).measurable.comp measurable_snd)).pow measurable_const)
        · exact ((measurable_fst.snd.pow measurable_const)).mul
            ((continuous_norm.measurable.comp (((continuous_const.mul (continuous_vec_coord 0)).add
              (continuous_const.mul (continuous_vec_coord 1))).measurable.comp measurable_snd)).pow measurable_const)
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_prod_symm _ hbound_meas.aemeasurable]
    have hae_int : ∀ᵐ z ∂vecMeasure 2,
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖z 0‖ * ‖(c : ℂ) * z 0 + (b : ℂ) * z 1‖ *
          Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2 - p.2 ^ 2 * ‖(c : ℂ) * z 0 + (b : ℂ) * z 1‖ ^ 2)) ∂μst =
          ENNReal.ofReal (Real.pi / 4) := by
      filter_upwards [hae_z0, hae_y] with z hz0 hy
      let y := (c : ℂ) * z 0 + (b : ℂ) * z 1
      have hnz0 : 0 < ‖z 0‖ := norm_pos_iff.mpr hz0
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsplit : (fun p : ℝ × ℝ => ENNReal.ofReal (‖z 0‖ * ‖y‖ *
            Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2 - p.2 ^ 2 * ‖y‖ ^ 2))) =
          fun p => ENNReal.ofReal (‖z 0‖ * Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2)) *
            ENNReal.ofReal (‖y‖ * Real.exp (-p.2 ^ 2 * ‖y‖ ^ 2)) := by
        ext p
        rw [← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.exp_add]
        congr 1; ring
      rw [hsplit]
      change ∫⁻ p : ℝ × ℝ, _ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) = _
      have hf_aem : AEMeasurable (fun s : ℝ => ENNReal.ofReal (‖z 0‖ * Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)))
          (volume.restrict (Set.Ioi 0)) := by fun_prop
      have hg_aem : AEMeasurable (fun t : ℝ => ENNReal.ofReal (‖y‖ * Real.exp (-t ^ 2 * ‖y‖ ^ 2)))
          (volume.restrict (Set.Ioi 0)) := by fun_prop
      rw [lintegral_prod_mul hf_aem hg_aem]
      have hi1 : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖z 0‖ * Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)) =
          ENNReal.ofReal (√Real.pi / 2) := by
        have hint : IntegrableOn (fun s : ℝ => ‖z 0‖ * Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)) (Set.Ioi 0) :=
          ((integrable_exp_neg_mul_sq (sq_pos_of_pos hnz0)).const_mul _).integrableOn.congr_fun
            (fun s _ => by ring_nf) measurableSet_Ioi
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
          integral_const_mul]
        have hinv := inv_norm_eq_integral_exp hnz0
        have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have heq : ‖z 0‖ * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 * ‖z 0‖ ^ 2) = √Real.pi / 2 := by
          have : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 * ‖z 0‖ ^ 2) = √Real.pi / (2 * ‖z 0‖) := by
            have := congr_arg (· * (√Real.pi / 2)) hinv
            field_simp [hnz0.ne'] at this ⊢
            linarith
          rw [this]; field_simp [hnz0.ne']
        rw [heq]
      have hi2 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖y‖ * Real.exp (-t ^ 2 * ‖y‖ ^ 2)) =
          ENNReal.ofReal (√Real.pi / 2) := by
        have hint : IntegrableOn (fun t : ℝ => ‖y‖ * Real.exp (-t ^ 2 * ‖y‖ ^ 2)) (Set.Ioi 0) :=
          ((integrable_exp_neg_mul_sq (sq_pos_of_pos hny)).const_mul _).integrableOn.congr_fun
            (fun t _ => by ring_nf) measurableSet_Ioi
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
          integral_const_mul]
        have hinv := inv_norm_eq_integral_exp hny
        have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have heq : ‖y‖ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * ‖y‖ ^ 2) = √Real.pi / 2 := by
          have : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * ‖y‖ ^ 2) = √Real.pi / (2 * ‖y‖) := by
            have := congr_arg (· * (√Real.pi / 2)) hinv
            field_simp [hny.ne'] at this ⊢
            linarith
          rw [this]; field_simp [hny.ne']
        rw [heq]
      rw [hi1, hi2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        √Real.pi / 2 * (√Real.pi / 2) = (√Real.pi * √Real.pi) / 4 := by ring
        _ = Real.pi / 4 := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    rw [lintegral_congr_ae hae_int, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hg_ae : ∀ᵐ z ∂vecMeasure 2,
      (phase (z 0) * conj (phase (c • z 0 + b • z 1))).re =
        (4 / Real.pi) * ∫ p : ℝ × ℝ, F (p, z) ∂μst := by
    filter_upwards [hae_z0, hae_y] with z hz0 hy
    let y := (c : ℂ) * z 0 + (b : ℂ) * z 1
    have hy' : c • z 0 + b • z 1 = y := by simp [y, Complex.real_smul]
    rw [hy', phase_of_ne_zero hz0, phase_of_ne_zero hy, map_div₀, conj_ofReal]
    have hre : (z 0 / (‖z 0‖ : ℂ) * (conj y / (‖y‖ : ℂ))).re =
        (z 0 * conj y).re * (‖z 0‖ * ‖y‖)⁻¹ := by
      have hdiv : z 0 / (‖z 0‖ : ℂ) * (conj y / (‖y‖ : ℂ)) =
          (z 0 * conj y) * (((‖z 0‖ * ‖y‖)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Complex.re_mul_ofReal]
    rw [hre]
    have hnz0 : 0 < ‖z 0‖ := norm_pos_iff.mpr hz0
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinv0 := inv_norm_eq_integral_exp hnz0
    have hinv1 := inv_norm_eq_integral_exp hny
    have hprod_st : (‖z 0‖ * ‖y‖)⁻¹ = (4 / Real.pi) *
        ∫ p : ℝ × ℝ, Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2 - p.2 ^ 2 * ‖y‖ ^ 2) ∂μst := by
      have hint_s : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)) (Set.Ioi 0) :=
        (integrable_exp_neg_mul_sq (sq_pos_of_pos hnz0)).integrableOn.congr_fun
          (fun s _ => by ring_nf) measurableSet_Ioi
      have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 * ‖y‖ ^ 2)) (Set.Ioi 0) :=
        (integrable_exp_neg_mul_sq (sq_pos_of_pos hny)).integrableOn.congr_fun
          (fun t _ => by ring_nf) measurableSet_Ioi
      have heq_mul : (fun p : ℝ × ℝ => Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2 - p.2 ^ 2 * ‖y‖ ^ 2)) =
          fun p => Real.exp (-p.1 ^ 2 * ‖z 0‖ ^ 2) * Real.exp (-p.2 ^ 2 * ‖y‖ ^ 2) := by
        ext p; rw [← Real.exp_add]; congr 1; ring
      rw [heq_mul, integral_prod_mul (fun s : ℝ => Real.exp (-s ^ 2 * ‖z 0‖ ^ 2))
        (fun t : ℝ => Real.exp (-t ^ 2 * ‖y‖ ^ 2)), mul_inv, hinv0, hinv1]
      have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc
        (2 / √Real.pi * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)) *
            (2 / √Real.pi * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * ‖y‖ ^ 2))
            = (4 / (√Real.pi * √Real.pi)) *
                ((∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 * ‖z 0‖ ^ 2)) *
                  (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 * ‖y‖ ^ 2))) := by ring
        _ = (4 / Real.pi) * _ := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    rw [hprod_st, mul_left_comm, ← integral_const_mul]
  have hinner_st : ∀ p : ℝ × ℝ,
      ∫ z : Vec 2, F (p, z) ∂vecMeasure 2 =
        c * (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹ :=
    fun p => gFunc_inner_st_integral hc0 hc1 p.1 p.2
  have hint_st : Integrable (fun p : ℝ × ℝ =>
      (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹) μst :=
    integrableOn_Ioi_denom_inv hc1 hc0
  calc
    gFunc c = ∫ z : Vec 2, (4 / Real.pi) * (∫ p : ℝ × ℝ, F (p, z) ∂μst) ∂vecMeasure 2 :=
      integral_congr_ae hg_ae
    _ = (4 / Real.pi) * ∫ z : Vec 2, ∫ p : ℝ × ℝ, F (p, z) ∂μst ∂vecMeasure 2 :=
      integral_const_mul _ _
    _ = (4 / Real.pi) * ∫ p : ℝ × ℝ, ∫ z : Vec 2, F (p, z) ∂vecMeasure 2 ∂μst := by
      rw [(integral_integral_swap (f := fun p z => F (p, z)) hF_int).symm]
    _ = (4 / Real.pi) * ∫ p : ℝ × ℝ,
          c * (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹ ∂μst := by
      congr 1
      refine integral_congr_ae (ae_of_all _ hinner_st)
    _ = (4 * c / Real.pi) * ∫ p : ℝ × ℝ,
          (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹ ∂μst := by
      rw [integral_const_mul]; ring
    _ = (4 * c / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
          (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ := by
      rw [integral_prod _ hint_st]

lemma gFunc_ge {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.pi / 4 * c ≤ gFunc c := by
  rcases eq_or_lt_of_le hc1 with rfl | hlt
  · rw [gFunc_one, mul_one]
    linarith [Real.pi_lt_four]
  rw [gFunc_eq_double_integral hc0 hlt]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
    integrableOn_Ioi_denom_inv hlt hc0
  have hle : (Real.pi / 4) ^ 2 ≤
      ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ := by
    rw [← integral_prod _ hint_prod]
    calc
      (Real.pi / 4) ^ 2 = (∫ s in Set.Ioi (0 : ℝ), ((1 + s ^ 2) ^ 2)⁻¹) *
          (∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2) ^ 2)⁻¹) := by
        rw [integral_Ioi_inv_one_add_sq_sq, pow_two]
      _ = ∫ p : ℝ × ℝ, ((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹
            ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
        rw [← integral_prod_mul]
      _ ≤ ∫ p : ℝ × ℝ, (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹
            ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hint_prod
          (ae_of_all _ fun p => ?_)
        have hD_pos : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 := by
          have h_eq : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 =
              1 + p.1 ^ 2 + p.2 ^ 2 + p.1 ^ 2 * p.2 ^ 2 * (1 - c ^ 2) := by ring
          have h1c : 0 < 1 - c ^ 2 := by nlinarith
          rw [h_eq]
          positivity
        have hD_le : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 ≤
            (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
          linarith [mul_nonneg (mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)) (sq_nonneg c)]
        dsimp only
        rw [← mul_inv, ← mul_pow]
        exact inv_anti₀ (sq_pos_of_pos hD_pos) (pow_le_pow_left₀ hD_pos.le hD_le 2)
  calc
    Real.pi / 4 * c = (4 * c / Real.pi) * (Real.pi / 4) ^ 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    _ ≤ (4 * c / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
          (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hle (by positivity)

lemma gFunc_sq_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    gFunc c ^ 2 ≤ Real.pi ^ 2 * c ^ 2 := by
  have hg_nn : 0 ≤ gFunc c := le_trans (by positivity) (gFunc_ge hc0 hc1)
  by_cases hc_half : c ^ 2 ≤ 1 / 2
  · have hlt : c < 1 := by nlinarith
    rw [gFunc_eq_double_integral hc0 hlt]
    have h1c : (1 / 2 : ℝ) ≤ 1 - c ^ 2 := by linarith
    have hint_prod : Integrable (fun p : ℝ × ℝ =>
        (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      integrableOn_Ioi_denom_inv hlt hc0
    have h_ub : ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ ≤
        4 * (Real.pi / 4) ^ 2 := by
      rw [← integral_prod _ hint_prod]
      calc
        ∫ p : ℝ × ℝ, (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹
            ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0)))
            ≤ ∫ p : ℝ × ℝ, (4 : ℝ) * (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹)
                ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
            ((integrableOn_Ioi_inv_one_add_sq_sq.mul_prod integrableOn_Ioi_inv_one_add_sq_sq).const_mul 4)
            (ae_of_all _ fun p => ?_)
          have hD_ge : (1 / 2 : ℝ) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤
              (1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2 := by
            have hsq : p.1 ^ 2 * p.2 ^ 2 ≤ (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
              nlinarith [sq_nonneg p.1, sq_nonneg p.2]
            have h_mul : p.1 ^ 2 * p.2 ^ 2 * c ^ 2 ≤ (1 + p.1 ^ 2) * (1 + p.2 ^ 2) * c ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg c)
            have h_half : (1 / 2 : ℝ) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤
                (1 - c ^ 2) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) :=
              mul_le_mul_of_nonneg_right h1c (by positivity)
            linarith
          have hsq : ((1 / 2 : ℝ) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))) ^ 2 ≤
              ((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hD_ge 2
          calc
            (((1 + p.1 ^ 2) * (1 + p.2 ^ 2) - p.1 ^ 2 * p.2 ^ 2 * c ^ 2) ^ 2)⁻¹
                ≤ (((1 / 2 : ℝ) * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) hsq
            _ = 4 * (((1 + p.1 ^ 2) ^ 2)⁻¹ * ((1 + p.2 ^ 2) ^ 2)⁻¹) := by
              have h1 : (1 + p.1 ^ 2) ≠ 0 := by positivity
              have h2 : (1 + p.2 ^ 2) ≠ 0 := by positivity
              field_simp
              ring
        _ = 4 * (Real.pi / 4) ^ 2 := by
          rw [integral_const_mul,
            integral_prod_mul (fun s : ℝ => ((1 + s ^ 2) ^ 2)⁻¹) (fun t : ℝ => ((1 + t ^ 2) ^ 2)⁻¹),
            integral_Ioi_inv_one_add_sq_sq, pow_two]
    have h_g_ub : (4 * c / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ ≤ Real.pi * c := by
      calc
        (4 * c / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
            (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹
            ≤ (4 * c / Real.pi) * (4 * (Real.pi / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left h_ub (by positivity)
        _ = Real.pi * c := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
    have h_g_nn : 0 ≤ (4 * c / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        (((1 + s ^ 2) * (1 + t ^ 2) - s ^ 2 * t ^ 2 * c ^ 2) ^ 2)⁻¹ := by
      rw [← gFunc_eq_double_integral hc0 hlt]
      exact hg_nn
    rw [← mul_pow]
    exact pow_le_pow_left₀ h_g_nn h_g_ub 2
  · push Not at hc_half
    have h1 : gFunc c ^ 2 ≤ 1 := by
      have := gFunc_abs_le_one c
      nlinarith [abs_le.mp this]
    have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc
      gFunc c ^ 2 ≤ 1 := h1
      _ ≤ 2 * c ^ 2 := by linarith
      _ ≤ Real.pi ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hpi2 (sq_nonneg c)

lemma integral_inner_pair_eq_gFunc {m : ℕ} (hm : 0 < m) {u v : Vec m}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ (⟪u, v⟫_ℂ).re ∧ (⟪u, v⟫_ℂ).im = 0) :
    let c := (⟪u, v⟫_ℂ).re
    ∫ z : Vec m, phase ⟪u, z⟫_ℂ * conj (phase ⟪v, z⟫_ℂ) ∂vecMeasure m = (gFunc c : ℂ) := by
  intro c
  have hc0 : 0 ≤ c := huv.1
  have hc1 : c ≤ 1 := by
    calc
      c = (⟪u, v⟫_ℂ).re := rfl
      _ ≤ ‖⟪u, v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hu, hv, mul_one]
  have huv_eq : ⟪u, v⟫_ℂ = (c : ℂ) := Complex.ext rfl huv.2
  rcases eq_or_lt_of_le hc1 with hceq | hclt
  · have hdiff : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hu, hv, huv_eq, hceq]
      norm_num
    have heq_uv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    rw [heq_uv, hceq, gFunc_one]
    have h1 : ∀ z : Vec m, phase ⟪v, z⟫_ℂ * conj (phase ⟪v, z⟫_ℂ) = 1 := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
      norm_num
    simp_rw [h1, integral_const]
    simp
  · let b := √(1 - c ^ 2)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
    have hb2 : b ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    let w : Vec m := (b⁻¹ : ℂ) • (v - (c : ℂ) • u)
    have huw : ⟪u, w⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right, huv_eq,
        inner_self_eq_norm_sq_to_K, hu]
      simp
    have hww : ‖w‖ = 1 := by
      have hvw : ‖v - (c : ℂ) • u‖ ^ 2 = b ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), hv, norm_smul, hu, norm_real, Real.norm_of_nonneg hc0,
          inner_smul_right, ← inner_conj_symm, huv_eq]
        simp [hb2]
        ring
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hb_pos.le]
      have hvw1 : ‖v - (c : ℂ) • u‖ = b := by
        have := congr_arg Real.sqrt hvw
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hb_pos.le] at this
      rw [hvw1, inv_mul_cancel₀ hb_pos.ne']
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm1 : m = 1 := by omega
      subst hm1
      have hdet : ‖⟪u, v⟫_ℂ‖ = ‖u 0‖ * ‖v 0‖ := by
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, norm_mul, norm_conj, mul_comm]
      have hnu : ‖u 0‖ = 1 := by
        have h1 : ‖u 0‖ ^ 2 = 1 := by
          have := hu; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at this
          simpa [Fin.sum_univ_one] using this
        nlinarith [norm_nonneg (u 0)]
      have hnv : ‖v 0‖ = 1 := by
        have h1 : ‖v 0‖ ^ 2 = 1 := by
          have := hv; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at this
          simpa [Fin.sum_univ_one] using this
        nlinarith [norm_nonneg (v 0)]
      rw [huv_eq, Complex.norm_real, Real.norm_of_nonneg hc0, hnu, hnv, mul_one] at hdet
      linarith
    let i0 : Fin m := ⟨0, hm⟩
    let i1 : Fin m := ⟨1, hm2⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let vecs : Fin m → Vec m := fun k => if k = i0 then u else w
    have hon : Orthonormal ℂ (({i0, i1} : Set (Fin m)).domRestrict vecs) := by
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · rcases a.2 with h | h
        · simp [vecs, h, hu]
        · rw [Set.mem_singleton_iff] at h
          simp [vecs, h, hi01.symm, hww]
      · rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
        · exfalso; apply hab; exact Subtype.ext (ha.trans hb.symm)
        · rw [Set.mem_singleton_iff] at hb
          simp [vecs, ha, hb, hi01.symm, huw]
        · rw [Set.mem_singleton_iff] at ha
          simp only [Set.domRestrict_apply, vecs, ha, hb, hi01.symm, ↓reduceIte]
          rw [← inner_conj_symm, huw, map_zero]
        · rw [Set.mem_singleton_iff] at ha hb
          exfalso; apply hab; exact Subtype.ext (ha.trans hb.symm)
    have hcard : Module.finrank ℂ (Vec m) = Fintype.card (Fin m) := by simp
    obtain ⟨basis, hbasis⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : basis i0 = u := by simpa [vecs] using hbasis i0 (Set.mem_insert _ _)
    have hb1 : basis i1 = w := by
      simpa [vecs, hi01.symm] using hbasis i1 (Set.mem_insert_of_mem _ rfl)
    have hv_eq : v = (c : ℂ) • u + (b : ℂ) • w := by
      rw [show w = (b : ℂ)⁻¹ • (v - (c : ℂ) • u) from rfl, smul_smul,
        mul_inv_cancel₀ (ofReal_ne_zero.mpr hb_pos.ne'), one_smul]
      abel
    let Φ : Vec m → Vec 2 := fun z => toVec ![z i0, z i1]
    have hΦ_cont : Continuous Φ :=
      continuous_toVec.comp (continuous_pi fun j => by
        fin_cases j <;> exact continuous_vec_coord _)
    have hmap_all : (vecMeasure m).map (Φ ∘ basis.repr) = vecMeasure 2 := by
      rw [← Measure.map_map hΦ_cont.measurable basis.repr.continuous.measurable,
        map_linearIsometryEquiv_vecMeasure basis.repr, vecMeasure_map_proj2 hm2]
    let H : Vec 2 → ℂ := fun y => phase (y 0) * conj (phase (c • y 0 + b • y 1))
    have hH_meas : Measurable H := by
      have hp : Measurable phase := by
        unfold phase
        exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
          (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
      refine (hp.comp (continuous_vec_coord 0).measurable).mul ?_
      refine Complex.continuous_conj.measurable.comp (hp.comp ?_)
      exact (((continuous_const (y := c)).smul (continuous_vec_coord 0)).add
        ((continuous_const (y := b)).smul (continuous_vec_coord 1))).measurable
    have hH_int : Integrable H (vecMeasure 2) := by
      refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      dsimp [H]
      rw [norm_mul, norm_conj, norm_phase, norm_phase, mul_one]
    have h_comp : ∀ z : Vec m, phase ⟪u, z⟫_ℂ * conj (phase ⟪v, z⟫_ℂ) = H (Φ (basis.repr z)) := by
      intro z
      have h1 : ⟪u, z⟫_ℂ = basis.repr z i0 := by rw [basis.repr_apply_apply, hb0]
      have h1' : ⟪w, z⟫_ℂ = basis.repr z i1 := by rw [basis.repr_apply_apply, hb1]
      have h2 : ⟪v, z⟫_ℂ = (c : ℂ) * basis.repr z i0 + (b : ℂ) * basis.repr z i1 := by
        rw [hv_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_ofReal, conj_ofReal,
          h1, h1']
      have h3 : (Φ (basis.repr z)) 0 = basis.repr z i0 := rfl
      have h4 : (Φ (basis.repr z)) 1 = basis.repr z i1 := rfl
      simp [H, h1, h2, h3, h4, Complex.real_smul]
    simp_rw [h_comp]
    change ∫ z : Vec m, H ((Φ ∘ basis.repr) z) ∂vecMeasure m = (gFunc c : ℂ)
    rw [← integral_map (hΦ_cont.measurable.comp basis.repr.continuous.measurable).aemeasurable
      hH_meas.aestronglyMeasurable, hmap_all]
    apply Complex.ext
    · have hre : (∫ y : Vec 2, H y ∂vecMeasure 2).re = ∫ y : Vec 2, (H y).re ∂vecMeasure 2 :=
        (Complex.reCLM.integral_comp_comm hH_int).symm
      rw [hre]
      rfl
    · have him : (∫ y : Vec 2, H y ∂vecMeasure 2).im = ∫ y : Vec 2, (H y).im ∂vecMeasure 2 :=
        (Complex.imCLM.integral_comp_comm hH_int).symm
      rw [him, gFunc_im_zero c, Complex.ofReal_im]

lemma integral_triple_phase_ge {m : ℕ} (hm : 0 < m) :
    coefficient m ≤
      ∫ z : Fin 3 → Vec m,
        (phase ⟪z 1, z 0⟫_ℂ * conj (phase ⟪z 2, z 0⟫_ℂ) * phase ⟪z 2, z 1⟫_ℂ).re
          ∂(Measure.pi fun _ : Fin 3 => vecMeasure m) := by
  let μ := vecMeasure m
  let G : Vec m → Vec m → Vec m → ℝ := fun z₀ z₁ z₂ =>
    (phase ⟪z₁, z₀⟫_ℂ * conj (phase ⟪z₂, z₀⟫_ℂ) * phase ⟪z₂, z₁⟫_ℂ).re
  have hp : Measurable phase := by
    unfold phase
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
  have hG_meas : Measurable (fun z : Fin 3 → Vec m => G (z 0) (z 1) (z 2)) := by
    refine Complex.continuous_re.measurable.comp ?_
    refine ((hp.comp ?_).mul (Complex.continuous_conj.measurable.comp (hp.comp ?_))).mul (hp.comp ?_)
    · exact ((continuous_apply 1).inner (continuous_apply 0)).measurable
    · exact ((continuous_apply 2).inner (continuous_apply 0)).measurable
    · exact ((continuous_apply 2).inner (continuous_apply 1)).measurable
  have hG_int : Integrable (fun z : Fin 3 → Vec m => G (z 0) (z 1) (z 2))
      (Measure.pi fun _ : Fin 3 => μ) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    dsimp [G]
    calc
      ‖(phase ⟪z 1, z 0⟫_ℂ * conj (phase ⟪z 2, z 0⟫_ℂ) * phase ⟪z 2, z 1⟫_ℂ).re‖
          ≤ ‖phase ⟪z 1, z 0⟫_ℂ * conj (phase ⟪z 2, z 0⟫_ℂ) * phase ⟪z 2, z 1⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
      _ = 1 := by simp [norm_phase]
  have mp0 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2
  have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => μ) 0
  have hint1 : Integrable (fun p : Vec m × (Fin 2 → Vec m) => G (p.2 0) (p.2 1) p.1)
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) :=
    (mp0.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hG_int
  have h_split_fn : ∀ z₂ : Vec m,
      (∫ y : Fin 2 → Vec m, G (y 0) (y 1) z₂ ∂(Measure.pi fun _ : Fin 2 => μ)) =
        ∫ z₀ : Vec m, ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ ∂μ := by
    intro z₂
    have hcomp1 : ∫ y : Fin 2 → Vec m, G (y 0) (y 1) z₂ ∂(Measure.pi fun _ : Fin 2 => μ) =
        ∫ q : Vec m × (Fin 1 → Vec m), G q.1 (q.2 0) z₂ ∂(μ.prod (Measure.pi fun _ : Fin 1 => μ)) := by
      convert mp1.integral_comp' (g := fun q : Vec m × (Fin 1 → Vec m) => G q.1 (q.2 0) z₂) using 2
      funext y; rfl
    rw [hcomp1]
    have hint2 : Integrable (fun q : Vec m × (Fin 1 → Vec m) => G q.1 (q.2 0) z₂)
        (μ.prod (Measure.pi fun _ : Fin 1 => μ)) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun q => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        refine Complex.continuous_re.measurable.comp ?_
        refine ((hp.comp ?_).mul (Complex.continuous_conj.measurable.comp (hp.comp ?_))).mul (hp.comp ?_)
        · exact (((continuous_apply 0).comp continuous_snd).inner continuous_fst).measurable
        · exact (continuous_const.inner continuous_fst).measurable
        · exact (continuous_const.inner ((continuous_apply 0).comp continuous_snd)).measurable
      · dsimp [G]
        calc
          ‖(phase ⟪q.2 0, q.1⟫_ℂ * conj (phase ⟪z₂, q.1⟫_ℂ) * phase ⟪z₂, q.2 0⟫_ℂ).re‖
              ≤ ‖phase ⟪q.2 0, q.1⟫_ℂ * conj (phase ⟪z₂, q.1⟫_ℂ) * phase ⟪z₂, q.2 0⟫_ℂ‖ :=
            Complex.abs_re_le_norm _
          _ = 1 := by simp [norm_phase]
    rw [integral_prod _ hint2]
    refine integral_congr_ae (ae_of_all _ fun z₀ => ?_)
    have mp2 := measurePreserving_piUnique (fun _ : Fin 1 => μ)
    simpa [Function.comp_def] using mp2.integral_comp' (g := fun z₁ : Vec m => G z₀ z₁ z₂)
  have h_split :
      ∫ z : Fin 3 → Vec m, G (z 0) (z 1) (z 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
        ∫ z₂ : Vec m, ∫ z₀ : Vec m, ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ ∂μ ∂μ := by
    have hcomp0 : ∫ z : Fin 3 → Vec m, G (z 0) (z 1) (z 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
        ∫ p : Vec m × (Fin 2 → Vec m), G (p.2 0) (p.2 1) p.1 ∂(μ.prod (Measure.pi fun _ : Fin 2 => μ)) := by
      convert mp0.integral_comp' (g := fun p : Vec m × (Fin 2 → Vec m) => G (p.2 0) (p.2 1) p.1) using 2
      funext z; rfl
    rw [hcomp0, integral_prod _ hint1]
    exact integral_congr_ae (ae_of_all _ h_split_fn)
  have hint_outer : Integrable (fun z₂ : Vec m => ∫ z₀ : Vec m, ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ ∂μ) μ :=
    hint1.integral_prod_left.congr (ae_of_all _ h_split_fn)
  rw [h_split]
  have h_z2 : ∀ᵐ z₂ ∂μ,
      coefficient m ≤ ∫ z₀ : Vec m, ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ ∂μ := by
    filter_upwards [vecMeasure_ne_zero_ae hm] with z₂ hz₂
    have hnz₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    let uh : Vec m := (‖z₂‖⁻¹ : ℂ) • z₂
    have huh : ‖uh‖ = 1 := by
      rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hnz₂.ne']
    have h_z0 : ∀ᵐ z₀ ∂μ,
        Real.pi / 4 * (‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖) ≤ ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ := by
      filter_upwards [vecMeasure_ne_zero_ae hm, vecMeasure_inner_ae_ne_zero hm hz₂] with z₀ hz₀ h_inner0
      have hnz₀ : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
      let vi : Vec m := (‖z₀‖⁻¹ : ℂ) • z₀
      have hvi : ‖vi‖ = 1 := by
        rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hnz₀.ne']
      let α : ℂ := ⟪uh, vi⟫_ℂ
      have hα_ne : α ≠ 0 := by
        rw [show α = (‖z₀‖⁻¹ : ℂ) * (‖z₂‖⁻¹ : ℂ) * ⟪z₂, z₀⟫_ℂ by
          dsimp [α, uh, vi]
          rw [inner_smul_left, inner_smul_right, map_inv₀, conj_ofReal]
          ring]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr hnz₀.ne'))
          (inv_ne_zero (ofReal_ne_zero.mpr hnz₂.ne'))) h_inner0
      let c := ‖α‖
      have hc0 : 0 ≤ c := norm_nonneg _
      have hc1 : c ≤ 1 := by
        calc
          ‖⟪uh, vi⟫_ℂ‖ ≤ ‖uh‖ * ‖vi‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [huh, hvi, mul_one]
      let u'h : Vec m := (α / (c : ℂ)) • uh
      have h_pair : ⟪vi, u'h⟫_ℂ = (c : ℂ) := by
        dsimp [u'h, α]
        rw [inner_smul_right, show ⟪vi, uh⟫_ℂ = conj ⟪uh, vi⟫_ℂ from (inner_conj_symm _ _).symm]
        have hcne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα_ne)
        rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, ofReal_mul]
        exact mul_div_cancel_right₀ _ hcne
      have hu'h : ‖u'h‖ = 1 := by
        rw [norm_smul, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα_ne), one_mul, huh]
      have hae_z1 : ∀ᵐ z₁ ∂μ, G z₀ z₁ z₂ =
          (phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ)).re := by
        filter_upwards [vecMeasure_inner_ae_ne_zero hm (show uh ≠ 0 from norm_ne_zero_iff.mp (by linarith))]
          with z₁ hz₁
        dsimp [G]
        have h1 : phase ⟪z₁, z₀⟫_ℂ = conj (phase ⟪vi, z₁⟫_ℂ) := by
          rw [show z₀ = (‖z₀‖ : ℂ) • vi by simp [vi, smul_smul, hnz₀.ne'], inner_smul_right,
            phase_smul_pos hnz₀, ← inner_conj_symm, phase_conj]
        have h2 : phase ⟪z₂, z₀⟫_ℂ = α / (c : ℂ) := by
          rw [show z₂ = (‖z₂‖ : ℂ) • uh by simp [uh, smul_smul, hnz₂.ne'],
            show z₀ = (‖z₀‖ : ℂ) • vi by simp [vi, smul_smul, hnz₀.ne'],
            inner_smul_left, inner_smul_right, conj_ofReal, ← mul_assoc,
            show ((‖z₂‖ : ℂ) * (‖z₀‖ : ℂ)) = ((‖z₂‖ * ‖z₀‖ : ℝ) : ℂ) by push_cast; ring,
            phase_smul_pos (mul_pos hnz₂ hnz₀), phase_of_ne_zero hα_ne]
        have h3 : phase ⟪z₂, z₁⟫_ℂ = (α / (c : ℂ)) * phase ⟪u'h, z₁⟫_ℂ := by
          rw [show z₂ = (‖z₂‖ : ℂ) • uh by simp [uh, smul_smul, hnz₂.ne'],
            inner_smul_left, conj_ofReal, phase_smul_pos hnz₂]
          have h_u' : ⟪u'h, z₁⟫_ℂ = conj (α / (c : ℂ)) * ⟪uh, z₁⟫_ℂ := by
            dsimp [u'h]; rw [inner_smul_left]
          have hun : ‖conj (α / (c : ℂ))‖ = 1 := by
            rw [norm_conj, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα_ne)]
          rw [h_u', phase_mul_unit hun hz₁]
          have hmul : (α / (c : ℂ)) * conj (α / (c : ℂ)) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, norm_real, norm_norm,
              div_self (norm_ne_zero_iff.mpr hα_ne)]
            norm_num
          rw [← mul_assoc, hmul, one_mul]
        rw [h1, h2, h3]
        have hmul2 : conj (α / (c : ℂ)) * (α / (c : ℂ)) = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr hα_ne)]
          norm_num
        rw [mul_assoc, ← mul_assoc (conj (α / (c : ℂ))), hmul2, one_mul]
        have hconj_eq : conj (phase ⟪vi, z₁⟫_ℂ) * phase ⟪u'h, z₁⟫_ℂ =
            conj (phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ)) := by
          simp
        rw [hconj_eq, Complex.conj_re]
      rw [integral_congr_ae hae_z1]
      have hint_g := integral_inner_pair_eq_gFunc hm hvi hu'h
        (by rw [h_pair]; exact ⟨hc0, Complex.ofReal_im c⟩)
      have hre_g : ∫ z₁ : Vec m, (phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ)).re ∂μ = gFunc c := by
        have hintC : Integrable (fun z₁ : Vec m => phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ)) μ := by
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z₁ => by simp [norm_phase])
          refine Measurable.aestronglyMeasurable ?_
          exact (hp.comp (continuous_const.inner continuous_id).measurable).mul
            (Complex.continuous_conj.measurable.comp
              (hp.comp (continuous_const.inner continuous_id).measurable))
        change ∫ z₁ : Vec m, Complex.reCLM (phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ)) ∂μ = gFunc c
        rw [Complex.reCLM.integral_comp_comm hintC]
        change (∫ z₁ : Vec m, phase ⟪vi, z₁⟫_ℂ * conj (phase ⟪u'h, z₁⟫_ℂ) ∂μ).re = gFunc c
        rw [hint_g, h_pair, Complex.ofReal_re, Complex.ofReal_re]
      rw [hre_g]
      have hc_eq : c = ‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖ := by
        dsimp [c, α, vi]
        rw [inner_smul_right, norm_mul, norm_inv, norm_real, norm_norm, div_eq_inv_mul]
      rw [← hc_eq]
      exact gFunc_ge hc0 hc1
    have hint_lhs : Integrable (fun z₀ : Vec m => Real.pi / 4 * (‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖)) μ := by
      refine Integrable.of_bound
        ((((continuous_const.inner continuous_id).measurable.norm.div
          continuous_norm.measurable).const_mul _).aestronglyMeasurable)
        (Real.pi / 4) (ae_of_all _ fun z₀ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz₀ : z₀ = 0
      · simp [hz₀]; positivity
      · have hle : ‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖ ≤ 1 := by
          rw [div_le_one (norm_pos_iff.mpr hz₀)]
          calc
            ‖⟪uh, z₀⟫_ℂ‖ ≤ ‖uh‖ * ‖z₀‖ := norm_inner_le_norm _ _
            _ = ‖z₀‖ := by rw [huh, one_mul]
        nlinarith [Real.pi_pos]
    have hint_rhs : Integrable (fun z₀ : Vec m => ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z₀ => ?_)
      · refine AEStronglyMeasurable.integral_prod_right' (f := fun p : Vec m × Vec m => G p.1 p.2 z₂) ?_
        refine Integrable.aestronglyMeasurable ?_
        refine Integrable.of_bound (by
          refine Measurable.aestronglyMeasurable ?_
          refine Complex.continuous_re.measurable.comp ?_
          exact ((hp.comp (continuous_snd.inner continuous_fst).measurable).mul
            (Complex.continuous_conj.measurable.comp (hp.comp (continuous_const.inner continuous_fst).measurable))).mul
            (hp.comp (continuous_const.inner continuous_snd).measurable)) 1
          (ae_of_all _ fun ⟨z₀, z₁⟩ => by
            dsimp [G]
            calc
              ‖(phase ⟪z₁, z₀⟫_ℂ * conj (phase ⟪z₂, z₀⟫_ℂ) * phase ⟪z₂, z₁⟫_ℂ).re‖
                  ≤ ‖phase ⟪z₁, z₀⟫_ℂ * conj (phase ⟪z₂, z₀⟫_ℂ) * phase ⟪z₂, z₁⟫_ℂ‖ :=
                Complex.abs_re_le_norm _
              _ = 1 := by simp [norm_phase])
      · calc
          ‖∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ‖ ≤ ∫ z₁ : Vec m, ‖G z₀ z₁ z₂‖ ∂μ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Vec m, (1 : ℝ) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun z₁ => ?_)
            dsimp [G]
            calc
              ‖(phase ⟪z₁, z₀⟫_ℂ * conj (phase ⟪z₂, z₀⟫_ℂ) * phase ⟪z₂, z₁⟫_ℂ).re‖
                  ≤ ‖phase ⟪z₁, z₀⟫_ℂ * conj (phase ⟪z₂, z₀⟫_ℂ) * phase ⟪z₂, z₁⟫_ℂ‖ :=
                Complex.abs_re_le_norm _
              _ = 1 := by simp [norm_phase]
          _ = 1 := by simp
    have h_mono := integral_mono_ae hint_lhs hint_rhs h_z0
    let i0 : Fin m := ⟨0, hm⟩
    have hcard : Module.finrank ℂ (Vec m) = Fintype.card (Fin m) := by simp
    let vecs : Fin m → Vec m := fun _ => uh
    have hon : Orthonormal ℂ (({i0} : Set (Fin m)).domRestrict vecs) := by
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · simp [vecs, huh]
      · exfalso; apply hab; exact Subtype.ext (a.2.trans b.2.symm)
    obtain ⟨b₀, hb₀⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
    have hbi0 : b₀ i0 = uh := hb₀ i0 rfl
    have h_eval : ∫ z₀ : Vec m, Real.pi / 4 * (‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖) ∂μ = coefficient m := by
      rw [integral_const_mul]
      have h_eq_b : ∀ z₀ : Vec m, ‖⟪uh, z₀⟫_ℂ‖ / ‖z₀‖ = ‖b₀.repr z₀ i0‖ / ‖b₀.repr z₀‖ := fun z₀ => by
        rw [b₀.repr_apply_apply, hbi0, b₀.repr.norm_map]
      simp_rw [h_eq_b]
      have hm_div : AEStronglyMeasurable (fun y : Vec m => ‖y i0‖ / ‖y‖) (μ.map b₀.repr) :=
        (((continuous_vec_coord i0).measurable.norm).div continuous_norm.measurable).aestronglyMeasurable
      rw [← integral_map b₀.repr.continuous.measurable.aemeasurable hm_div,
        map_linearIsometryEquiv_vecMeasure b₀.repr, integral_norm_first_div_norm m hm]
      unfold coefficient
      rfl
    linarith [h_eval, h_mono]
  calc
    coefficient m = ∫ _ : Vec m, coefficient m ∂μ := by simp
    _ ≤ ∫ z₂ : Vec m, ∫ z₀ : Vec m, ∫ z₁ : Vec m, G z₀ z₁ z₂ ∂μ ∂μ ∂μ :=
      integral_mono_ae (integrable_const _) hint_outer h_z2

lemma integral_quad_phase_le {m : ℕ} (hm : 0 < m) :
    ∫ z : Fin 4 → Vec m,
      (phase ⟪z 1, z 0⟫_ℂ * phase ⟪z 2, z 1⟫_ℂ * phase ⟪z 3, z 2⟫_ℂ * phase ⟪z 0, z 3⟫_ℂ).re
        ∂(Measure.pi fun _ : Fin 4 => vecMeasure m) ≤ Real.pi ^ 2 / (m : ℝ) := by
  let μ := vecMeasure m
  have hp : Measurable phase := by
    unfold phase
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
  let Q : Vec m → Vec m → Vec m → Vec m → ℂ := fun z₀ z₁ z₂ z₃ =>
    phase ⟪z₁, z₀⟫_ℂ * phase ⟪z₂, z₁⟫_ℂ * phase ⟪z₃, z₂⟫_ℂ * phase ⟪z₀, z₃⟫_ℂ
  have hQ_meas : Measurable (fun z : Fin 4 → Vec m => Q (z 0) (z 1) (z 2) (z 3)) := by
    refine (((hp.comp ?_).mul (hp.comp ?_)).mul (hp.comp ?_)).mul (hp.comp ?_)
    · exact ((continuous_apply 1).inner (continuous_apply 0)).measurable
    · exact ((continuous_apply 2).inner (continuous_apply 1)).measurable
    · exact ((continuous_apply 3).inner (continuous_apply 2)).measurable
    · exact ((continuous_apply 0).inner (continuous_apply 3)).measurable
  have hQ_int : Integrable (fun z : Fin 4 → Vec m => Q (z 0) (z 1) (z 2) (z 3))
      (Measure.pi fun _ : Fin 4 => μ) := by
    refine Integrable.of_bound hQ_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    dsimp [Q]
    simp [norm_phase]
  let F : Vec m → Vec m → ℂ := fun z₁ z₃ =>
    ∫ z₀ : Vec m, phase ⟪z₁, z₀⟫_ℂ * phase ⟪z₀, z₃⟫_ℂ ∂μ
  let e4 : (Fin 4 → Vec m) ≃ᵐ (Vec m × Vec m) × (Vec m × Vec m) :=
    { toFun := fun z => ((z 1, z 3), (z 0, z 2))
      invFun := fun ⟨⟨z₁, z₃⟩, ⟨z₀, z₂⟩⟩ => ![z₀, z₁, z₂, z₃]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨z₁, z₃⟩, ⟨z₀, z₂⟩⟩ => by ext <;> rfl
      measurable_toFun := by
        dsimp only
        exact ((measurable_pi_apply 1).prodMk (measurable_pi_apply 3)).prodMk
          ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
      measurable_invFun := by
        refine measurable_pi_lambda _ fun i => ?_
        fin_cases i
        · exact measurable_fst.comp measurable_snd
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_snd
        · exact measurable_snd.comp measurable_fst }
  have mp_e4 : MeasurePreserving e4 (Measure.pi fun _ : Fin 4 => μ) ((μ.prod μ).prod (μ.prod μ)) := by
    let e_idx : Fin 4 ≃ (Fin 2 ⊕ Fin 2) :=
      { toFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]
        invFun := Sum.elim (fun i => if i = 0 then 1 else 3) (fun i => if i = 0 then 0 else 2)
        left_inv := fun i => by fin_cases i <;> simp
        right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> simp }
    have mp1 := measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => μ) e_idx
    have mp2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ)
    have mp3 := (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).prod
      (measurePreserving_piFinTwo (fun _ : Fin 2 => μ))
    have hfun :
        (Prod.map ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 => Vec m)
            ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 => Vec m) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin 2 => Vec m) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => Vec m) e_idx)) = ⇑e4 := by
      funext z
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
        simp [e4, e_idx, MeasurableEquiv.piFinTwo, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    exact ⟨e4.measurable, by rw [← hfun]; exact (mp3.comp (mp2.comp mp1)).map_eq⟩
  have hint_prod : Integrable (fun p : (Vec m × Vec m) × (Vec m × Vec m) =>
      (phase ⟪p.1.1, p.2.1⟫_ℂ * phase ⟪p.2.1, p.1.2⟫_ℂ) *
        (phase ⟪p.2.2, p.1.1⟫_ℂ * phase ⟪p.1.2, p.2.2⟫_ℂ)) ((μ.prod μ).prod (μ.prod μ)) :=
    (mp_e4.integrable_comp_emb e4.measurableEmbedding).mp (hQ_int.congr (ae_of_all _ fun z => by
      dsimp [Q, e4]; ring))
  have h_in : ∀ p : Vec m × Vec m,
      ∫ q : Vec m × Vec m,
        (phase ⟪p.1, q.1⟫_ℂ * phase ⟪q.1, p.2⟫_ℂ) *
          (phase ⟪q.2, p.1⟫_ℂ * phase ⟪p.2, q.2⟫_ℂ) ∂(μ.prod μ) =
        ((‖F p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    intro ⟨z₁, z₃⟩
    dsimp only
    rw [integral_prod_mul (fun z₀ => phase ⟪z₁, z₀⟫_ℂ * phase ⟪z₀, z₃⟫_ℂ)
      (fun z₂ => phase ⟪z₂, z₁⟫_ℂ * phase ⟪z₃, z₂⟫_ℂ)]
    have hconj : ∫ z₂ : Vec m, phase ⟪z₂, z₁⟫_ℂ * phase ⟪z₃, z₂⟫_ℂ ∂μ = conj (F z₁ z₃) := by
      have heq : (fun z₂ : Vec m => phase ⟪z₂, z₁⟫_ℂ * phase ⟪z₃, z₂⟫_ℂ) =
          fun z₂ => conj (phase ⟪z₁, z₂⟫_ℂ * phase ⟪z₂, z₃⟫_ℂ) := by
        ext z₂
        rw [map_mul, ← phase_conj, ← phase_conj, inner_conj_symm, inner_conj_symm]
      rw [heq, integral_conj]
    rw [hconj]
    change F z₁ z₃ * conj (F z₁ z₃) = ((‖F z₁ z₃‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_normsq_C : Integrable (fun p : Vec m × Vec m => ((‖F p.1 p.2‖ ^ 2 : ℝ) : ℂ)) (μ.prod μ) :=
    hint_prod.integral_prod_left.congr (ae_of_all _ h_in)
  have hint_normsq : Integrable (fun p : Vec m × Vec m => ‖F p.1 p.2‖ ^ 2) (μ.prod μ) :=
    (Complex.reCLM.integrable_comp hint_normsq_C).congr (ae_of_all _ fun _ => rfl)
  have hQ_split :
      ∫ z : Fin 4 → Vec m, (Q (z 0) (z 1) (z 2) (z 3)).re ∂(Measure.pi fun _ : Fin 4 => μ) =
        ∫ z₁ : Vec m, ∫ z₃ : Vec m, ‖F z₁ z₃‖ ^ 2 ∂μ ∂μ := by
    change ∫ z : Fin 4 → Vec m, Complex.reCLM (Q (z 0) (z 1) (z 2) (z 3)) ∂(Measure.pi fun _ : Fin 4 => μ) = _
    rw [Complex.reCLM.integral_comp_comm hQ_int]
    have hcomp_e4 : ∫ z : Fin 4 → Vec m, Q (z 0) (z 1) (z 2) (z 3) ∂(Measure.pi fun _ : Fin 4 => μ) =
        ∫ p : (Vec m × Vec m) × (Vec m × Vec m),
          (phase ⟪p.1.1, p.2.1⟫_ℂ * phase ⟪p.2.1, p.1.2⟫_ℂ) *
            (phase ⟪p.2.2, p.1.1⟫_ℂ * phase ⟪p.1.2, p.2.2⟫_ℂ) ∂((μ.prod μ).prod (μ.prod μ)) := by
      have h1 := mp_e4.integral_comp' (g := fun p : (Vec m × Vec m) × (Vec m × Vec m) =>
          (phase ⟪p.1.1, p.2.1⟫_ℂ * phase ⟪p.2.1, p.1.2⟫_ℂ) *
            (phase ⟪p.2.2, p.1.1⟫_ℂ * phase ⟪p.1.2, p.2.2⟫_ℂ))
      convert h1 using 2
      ext z; dsimp [Q, e4]; ring
    rw [hcomp_e4, integral_prod _ hint_prod]
    simp_rw [h_in]
    rw [← Complex.reCLM.integral_comp_comm hint_normsq_C]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
    exact integral_prod _ hint_normsq
  rw [hQ_split]
  have hprod_split := (integrable_prod_iff hint_normsq.aestronglyMeasurable).mp hint_normsq
  have h_z3_int : ∀ᵐ z₁ ∂μ, Integrable (fun z₃ : Vec m => ‖F z₁ z₃‖ ^ 2) μ := hprod_split.1
  have h_outer_int : Integrable (fun z₁ : Vec m => ∫ z₃ : Vec m, ‖F z₁ z₃‖ ^ 2 ∂μ) μ := by
    refine hprod_split.2.congr (ae_of_all _ fun z₁ => ?_)
    exact integral_congr_ae (ae_of_all _ fun z₃ => Real.norm_of_nonneg (sq_nonneg _))
  have h_z1 : ∀ᵐ z₁ ∂μ,
      ∫ z₃ : Vec m, ‖F z₁ z₃‖ ^ 2 ∂μ ≤ Real.pi ^ 2 / (m : ℝ) := by
    filter_upwards [vecMeasure_ne_zero_ae hm, h_z3_int] with z₁ hz₁ hint_f
    have hnz₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    let u₁ : Vec m := (‖z₁‖⁻¹ : ℂ) • z₁
    have hu₁ : ‖u₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hnz₁.ne']
    have h_z3 : ∀ᵐ z₃ ∂μ, ‖F z₁ z₃‖ ^ 2 ≤ Real.pi ^ 2 * (‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2) := by
      filter_upwards [vecMeasure_ne_zero_ae hm] with z₃ hz₃
      have hnz₃ : 0 < ‖z₃‖ := norm_pos_iff.mpr hz₃
      let u₃ : Vec m := (‖z₃‖⁻¹ : ℂ) • z₃
      have hu₃ : ‖u₃‖ = 1 := by
        rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hnz₃.ne']
      let α := ⟪u₁, u₃⟫_ℂ
      by_cases hα : α = 0
      · have hm2 : 2 ≤ m := by
          by_contra hm_lt
          have hm1 : m = 1 := by omega
          subst hm1
          have hdet : ‖⟪u₁, u₃⟫_ℂ‖ = ‖u₁ 0‖ * ‖u₃ 0‖ := by
            rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, norm_mul, norm_conj, mul_comm]
          have h1 : ‖u₁ 0‖ = 1 := by
            have h1sq : ‖u₁ 0‖ ^ 2 = 1 := by
              have := hu₁; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at this
              simpa [Fin.sum_univ_one] using this
            nlinarith [norm_nonneg (u₁ 0)]
          have h3 : ‖u₃ 0‖ = 1 := by
            have h3sq : ‖u₃ 0‖ ^ 2 = 1 := by
              have := hu₃; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at this
              simpa [Fin.sum_univ_one] using this
            nlinarith [norm_nonneg (u₃ 0)]
          change ‖α‖ = ‖u₁ 0‖ * ‖u₃ 0‖ at hdet
          rw [hα, norm_zero, h1, h3, mul_one] at hdet
          norm_num at hdet
        let i0 : Fin m := ⟨0, hm⟩
        let i1 : Fin m := ⟨1, hm2⟩
        have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        let vecs : Fin m → Vec m := fun k => if k = i0 then u₁ else u₃
        have hon : Orthonormal ℂ (({i0, i1} : Set (Fin m)).domRestrict vecs) := by
          refine ⟨fun a => ?_, fun a b hab => ?_⟩
          · rcases a.2 with h | h
            · simp [vecs, h, hu₁]
            · rw [Set.mem_singleton_iff] at h
              simp [vecs, h, hi01.symm, hu₃]
          · rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
            · exfalso; apply hab; exact Subtype.ext (ha.trans hb.symm)
            · rw [Set.mem_singleton_iff] at hb
              simp [vecs, ha, hb, hi01.symm]
              exact hα
            · rw [Set.mem_singleton_iff] at ha
              simp only [Set.domRestrict_apply, vecs, ha, hb, hi01.symm, ↓reduceIte]
              rw [← inner_conj_symm]
              exact (map_eq_zero _).mpr hα
            · rw [Set.mem_singleton_iff] at ha hb
              exfalso; apply hab; exact Subtype.ext (ha.trans hb.symm)
        have hcard : Module.finrank ℂ (Vec m) = Fintype.card (Fin m) := by simp
        obtain ⟨basis, hbasis⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
        have hb0 : basis i0 = u₁ := by simpa [vecs] using hbasis i0 (Set.mem_insert _ _)
        have hb1 : basis i1 = u₃ := by
          simpa [vecs, hi01.symm] using hbasis i1 (Set.mem_insert_of_mem _ rfl)
        let S0 : Vec m ≃ₗᵢ[ℂ] Vec m :=
          { toFun := fun y => toVec fun k => if k = i0 then -y k else y k
            invFun := fun y => toVec fun k => if k = i0 then -y k else y k
            left_inv := fun y => by ext k; by_cases hk : k = i0 <;> simp [toVec, hk]
            right_inv := fun y => by ext k; by_cases hk : k = i0 <;> simp [toVec, hk]
            map_add' := fun y₁ y₂ => by
              ext k; by_cases hk : k = i0 <;> simp [toVec, hk]; ring
            map_smul' := fun r y => by
              ext k; by_cases hk : k = i0 <;> simp [toVec, hk]
            norm_map' := fun y => by
              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k = i0 <;> simp [toVec, hk] }
        let U : Vec m ≃ₗᵢ[ℂ] Vec m := basis.repr.trans (S0.trans basis.repr.symm)
        have hF_neg : F z₁ z₃ = -F z₁ z₃ := by
          have hae_F : ∀ᵐ z₀ ∂μ, phase ⟪z₁, z₀⟫_ℂ * phase ⟪z₀, z₃⟫_ℂ =
              phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u₃, z₀⟫_ℂ) := by
            refine ae_of_all _ fun z₀ => ?_
            rw [show z₁ = (‖z₁‖ : ℂ) • u₁ by simp [u₁, smul_smul, hnz₁.ne'],
              show z₃ = (‖z₃‖ : ℂ) • u₃ by simp [u₃, smul_smul, hnz₃.ne'],
              inner_smul_left, inner_smul_right, conj_ofReal,
              phase_smul_pos hnz₁, phase_smul_pos hnz₃,
              show ⟪z₀, u₃⟫_ℂ = conj ⟪u₃, z₀⟫_ℂ from (inner_conj_symm _ _).symm, phase_conj]
          have hF_eq : F z₁ z₃ = ∫ z₀ : Vec m, phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u₃, z₀⟫_ℂ) ∂μ :=
            integral_congr_ae hae_F
          rw [hF_eq]
          have hU_map := map_linearIsometryEquiv_vecMeasure U
          have hint_U : Integrable (fun z₀ : Vec m => phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u₃, z₀⟫_ℂ)) μ := by
            refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ => by simp [norm_phase])
            refine Measurable.aestronglyMeasurable ?_
            exact (hp.comp (continuous_const.inner continuous_id).measurable).mul
              (Complex.continuous_conj.measurable.comp
                (hp.comp (continuous_const.inner continuous_id).measurable))
          have hcomp_U : ∫ z₀ : Vec m, phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u₃, z₀⟫_ℂ) ∂μ =
              ∫ z₀ : Vec m, phase ⟪u₁, U z₀⟫_ℂ * conj (phase ⟪u₃, U z₀⟫_ℂ) ∂μ := by
            conv_lhs => rw [show μ = μ.map U from hU_map.symm]
            exact integral_map U.continuous.measurable.aemeasurable
              (by rw [show μ.map U = μ from hU_map]; exact hint_U.aestronglyMeasurable)
          have hae_neg : ∀ᵐ z₀ ∂μ, phase ⟪u₁, U z₀⟫_ℂ * conj (phase ⟪u₃, U z₀⟫_ℂ) =
              -(phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u₃, z₀⟫_ℂ)) := by
            filter_upwards [vecMeasure_inner_ae_ne_zero hm (show u₁ ≠ 0 from norm_ne_zero_iff.mp (by linarith))]
              with z₀ hz₀
            have h1 : ⟪u₁, U z₀⟫_ℂ = -⟪u₁, z₀⟫_ℂ := by
              have hU0 : basis.repr (U z₀) i0 = -basis.repr z₀ i0 := by
                simp [U, S0, toVec]
              rw [← hb0, ← basis.repr_apply_apply, ← basis.repr_apply_apply, hU0]
            have h3 : ⟪u₃, U z₀⟫_ℂ = ⟪u₃, z₀⟫_ℂ := by
              have hU1 : basis.repr (U z₀) i1 = basis.repr z₀ i1 := by
                simp [U, S0, toVec, hi01.symm]
              rw [← hb1, ← basis.repr_apply_apply, ← basis.repr_apply_apply, hU1]
            have hp_neg : phase (-⟪u₁, z₀⟫_ℂ) = -phase ⟪u₁, z₀⟫_ℂ := by
              rw [show -⟪u₁, z₀⟫_ℂ = (-1 : ℂ) * ⟪u₁, z₀⟫_ℂ by ring,
                phase_mul_unit (by norm_num : ‖(-1 : ℂ)‖ = 1) hz₀]
              ring
            rw [h1, h3, hp_neg]
            ring
          conv_lhs => rw [hcomp_U, integral_congr_ae hae_neg, integral_neg]
        have hF0 : F z₁ z₃ = 0 := by
          have : (2 : ℂ) * F z₁ z₃ = 0 := by linear_combination hF_neg
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        rw [hF0, norm_zero, zero_pow (by norm_num)]
        positivity
      · let c := ‖α‖
        have hc0 : 0 ≤ c := norm_nonneg _
        have hc1 : c ≤ 1 := by
          calc
            ‖⟪u₁, u₃⟫_ℂ‖ ≤ ‖u₁‖ * ‖u₃‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hu₁, hu₃, mul_one]
        let u'₃ : Vec m := (conj α / (c : ℂ)) • u₃
        have hu'₃ : ‖u'₃‖ = 1 := by
          rw [norm_smul, norm_div, norm_conj, norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr hα), one_mul, hu₃]
        have h_pair : ⟪u₁, u'₃⟫_ℂ = (c : ℂ) := by
          dsimp [u'₃, α]
          rw [inner_smul_right]
          have hcne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
          rw [div_mul_eq_mul_div, mul_comm (conj ⟪u₁, u₃⟫_ℂ), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, sq, ofReal_mul]
          exact mul_div_cancel_right₀ _ hcne
        have hae_F : ∀ᵐ z₀ ∂μ, phase ⟪z₁, z₀⟫_ℂ * phase ⟪z₀, z₃⟫_ℂ =
            (α / (c : ℂ)) * (phase ⟪u₁, z₀⟫_ℂ * conj (phase ⟪u'₃, z₀⟫_ℂ)) := by
          filter_upwards [vecMeasure_inner_ae_ne_zero hm (show u₃ ≠ 0 from norm_ne_zero_iff.mp (by linarith))]
            with z₀ hz₀
          have h1 : phase ⟪z₁, z₀⟫_ℂ = phase ⟪u₁, z₀⟫_ℂ := by
            rw [show z₁ = (‖z₁‖ : ℂ) • u₁ by simp [u₁, smul_smul, hnz₁.ne'], inner_smul_left,
              conj_ofReal, phase_smul_pos hnz₁]
          have h3 : phase ⟪z₀, z₃⟫_ℂ = (α / (c : ℂ)) * conj (phase ⟪u'₃, z₀⟫_ℂ) := by
            rw [show z₃ = (‖z₃‖ : ℂ) • u₃ by simp [u₃, smul_smul, hnz₃.ne'], inner_smul_right,
              phase_smul_pos hnz₃,
              show ⟪z₀, u₃⟫_ℂ = conj ⟪u₃, z₀⟫_ℂ from (inner_conj_symm _ _).symm, phase_conj]
            have h_u' : ⟪u'₃, z₀⟫_ℂ = (α / (c : ℂ)) * ⟪u₃, z₀⟫_ℂ := by
              dsimp [u'₃]
              rw [inner_smul_left, map_div₀, conj_conj, conj_ofReal]
            have hun : ‖α / (c : ℂ)‖ = 1 := by
              rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα)]
            rw [h_u', phase_mul_unit hun hz₀, map_mul]
            have hmul : (α / (c : ℂ)) * conj (α / (c : ℂ)) = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hun, one_pow, ofReal_one]
            rw [← mul_assoc, hmul, one_mul]
          rw [h1, h3]
          ring
        have hF_eq : F z₁ z₃ = (α / (c : ℂ)) * (gFunc c : ℂ) := by
          dsimp [F]
          rw [integral_congr_ae hae_F, integral_const_mul,
            integral_inner_pair_eq_gFunc hm hu₁ hu'₃ (by rw [h_pair]; exact ⟨hc0, Complex.ofReal_im c⟩),
            h_pair, Complex.ofReal_re]
        have hun : ‖α / (c : ℂ)‖ = 1 := by
          rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα)]
        rw [hF_eq, norm_mul, hun, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hc_eq : c ^ 2 = ‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2 := by
          dsimp [c, α, u₃]
          rw [inner_smul_right, norm_mul, norm_inv, norm_real, norm_norm, mul_pow, inv_pow,
            div_eq_inv_mul, mul_comm]
        rw [← hc_eq]
        exact gFunc_sq_le hc0 hc1
    have hint_rhs : Integrable (fun z₃ : Vec m => Real.pi ^ 2 * (‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2)) μ := by
      have hm_rhs : AEStronglyMeasurable (fun z₃ : Vec m => Real.pi ^ 2 * (‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2)) μ :=
        (((((continuous_const.inner continuous_id).measurable.norm.pow_const 2).div
          (continuous_norm.measurable.pow_const 2)).const_mul (Real.pi ^ 2))).aestronglyMeasurable
      refine Integrable.of_bound hm_rhs (Real.pi ^ 2) (ae_of_all _ fun z₃ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz₃ : z₃ = 0
      · simp [hz₃]; positivity
      · have hle : ‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hz₃))]
          calc
            ‖⟪u₁, z₃⟫_ℂ‖ ^ 2 ≤ (‖u₁‖ * ‖z₃‖) ^ 2 := by
              gcongr
              exact norm_inner_le_norm _ _
            _ = ‖z₃‖ ^ 2 := by rw [hu₁, one_mul]
        nlinarith [Real.pi_pos]
    let i0 : Fin m := ⟨0, hm⟩
    have hcard : Module.finrank ℂ (Vec m) = Fintype.card (Fin m) := by simp
    let vecs : Fin m → Vec m := fun _ => u₁
    have hon : Orthonormal ℂ (({i0} : Set (Fin m)).domRestrict vecs) := by
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · simp [vecs, hu₁]
      · exfalso; apply hab; exact Subtype.ext (a.2.trans b.2.symm)
    obtain ⟨b₁, hb₁⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
    have hbi0 : b₁ i0 = u₁ := hb₁ i0 rfl
    have h_eval : ∫ z₃ : Vec m, Real.pi ^ 2 * (‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2) ∂μ = Real.pi ^ 2 / (m : ℝ) := by
      rw [integral_const_mul]
      have h_eq_b : ∀ z₃ : Vec m, ‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2 = ‖b₁.repr z₃ i0‖ ^ 2 / ‖b₁.repr z₃‖ ^ 2 := fun z₃ => by
        rw [b₁.repr_apply_apply, hbi0, b₁.repr.norm_map]
      simp_rw [h_eq_b]
      have hm_div : AEStronglyMeasurable (fun y : Vec m => ‖y i0‖ ^ 2 / ‖y‖ ^ 2) (μ.map b₁.repr) :=
        (((continuous_vec_coord i0).measurable.norm.pow_const 2).div
          (continuous_norm.measurable.pow_const 2)).aestronglyMeasurable
      rw [← integral_map b₁.repr.continuous.measurable.aemeasurable hm_div,
        map_linearIsometryEquiv_vecMeasure b₁.repr, integral_norm_first_sq_div_norm_sq m hm,
        div_eq_mul_inv]
    calc
      ∫ z₃ : Vec m, ‖F z₁ z₃‖ ^ 2 ∂μ
          ≤ ∫ z₃ : Vec m, Real.pi ^ 2 * (‖⟪u₁, z₃⟫_ℂ‖ ^ 2 / ‖z₃‖ ^ 2) ∂μ :=
        integral_mono_ae hint_f hint_rhs h_z3
      _ = Real.pi ^ 2 / (m : ℝ) := h_eval
  calc
    ∫ z₁ : Vec m, ∫ z₃ : Vec m, ‖F z₁ z₃‖ ^ 2 ∂μ ∂μ
        ≤ ∫ _ : Vec m, Real.pi ^ 2 / (m : ℝ) ∂μ :=
      integral_mono_ae h_outer_int (integrable_const _) h_z1
    _ = Real.pi ^ 2 / (m : ℝ) := by simp

/-! ### Section 4: Main theorem components and solution -/

lemma covariance_eq_inner_div {n m : ℕ} (z : Sample n m) (i j : Fin n) :
    covariance z i j = ((m : ℝ)⁻¹ : ℂ) * ⟪sampleToVec z j, sampleToVec z i⟫_ℂ := by
  unfold OMA.S_mo_492230_c2.covariance sampleToVec toVec
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply]

lemma phase_covariance_eq {n m : ℕ} (hm : 0 < m) (z : Sample n m) (i j : Fin n) :
    phase (covariance z i j) = phase ⟪sampleToVec z j, sampleToVec z i⟫_ℂ := by
  rw [covariance_eq_inner_div, ← Complex.ofReal_inv]
  exact phase_smul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) _

lemma covariance_conj_symm {n m : ℕ} (z : Sample n m) (i j : Fin n) :
    covariance z j i = conj (covariance z i j) := by
  rw [covariance_eq_inner_div, covariance_eq_inner_div, map_mul, map_inv₀, conj_ofReal, inner_conj_symm]

lemma law_map_single_row {n m : ℕ} (i : Fin n) :
    (law n m).map (fun z => sampleToVec z i) = vecMeasure m := by
  have h1 := law_map_rows (n := n) (m := m) (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have mp := measurePreserving_piUnique (fun _ : Fin 1 => vecMeasure m)
  have heq : (fun z : Sample n m => sampleToVec z i) =
      MeasurableEquiv.piUnique (fun _ : Fin 1 => Vec m) ∘
        (fun z (r : Fin 1) => sampleToVec z ((fun _ : Fin 1 => i) r)) := by
    ext z k; rfl
  rw [heq, ← Measure.map_map (MeasurableEquiv.piUnique _).measurable
      (measurable_pi_lambda _ fun _ => measurable_sampleToVec i), h1, mp.map_eq]

lemma expectedOpt_eq_sum_of_m_eq_one {n : ℕ} [NeZero n] (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    expectedOpt 1 w = ∑ e, w e := by
  have h_all : ∀ᵐ z ∂law n 1, ∀ i : Fin n, obs z i 0 ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hmap := law_map_single_row (n := n) (m := 1) i
    have hnz : ∀ᵐ v ∂vecMeasure 1, v ∉ ({0} : Set (Vec 1)) := vecMeasure_ne_zero_ae (by norm_num)
    rw [← hmap, ae_map_iff (measurable_sampleToVec i).aemeasurable
      (MeasurableSet.compl (measurableSet_singleton 0))] at hnz
    filter_upwards [hnz] with z hz h0
    apply hz
    ext k
    fin_cases k
    exact h0
  have hae_opt : ∀ᵐ z ∂law n 1, optimum w z = ∑ e, w e := by
    filter_upwards [h_all] with z hz
    let θ : Fin n → ℝ := fun i => (obs z i 0).arg
    have hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi := fun i =>
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hscore : score w z θ = ∑ e, w e := by
      unfold score
      refine Finset.sum_congr rfl fun e _ => ?_
      have hcov : covariance z e.1.1 e.1.2 = obs z e.1.1 0 * conj (obs z e.1.2 0) := by
        unfold OMA.S_mo_492230_c2.covariance
        simp
      have hne1 : obs z e.1.1 0 ≠ 0 := hz e.1.1
      have hne2 : obs z e.1.2 0 ≠ 0 := hz e.1.2
      have hphase : phase (covariance z e.1.1 e.1.2) =
          phase (obs z e.1.1 0) * conj (phase (obs z e.1.2 0)) := by
        rw [hcov, phase_of_ne_zero (mul_ne_zero hne1 (by simpa using hne2)),
          phase_of_ne_zero hne1, phase_of_ne_zero hne2, map_div₀, conj_ofReal, norm_mul, norm_conj]
        push_cast
        ring
      have hcos : Real.cos ((covariance z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)) = 1 := by
        rw [cos_arg_sub_diff_eq_re, hphase]
        have h1 : phase (obs z e.1.1 0) * conj (phase (obs z e.1.1 0)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, ofReal_one]
        have h2 : conj (phase (obs z e.1.2 0)) * phase (obs z e.1.2 0) = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, ofReal_one]
        have heq : phase (obs z e.1.1 0) * conj (phase (obs z e.1.2 0)) *
            conj (phase (obs z e.1.1 0)) * phase (obs z e.1.2 0) = 1 := by
          calc
            phase (obs z e.1.1 0) * conj (phase (obs z e.1.2 0)) *
                conj (phase (obs z e.1.1 0)) * phase (obs z e.1.2 0)
                = (phase (obs z e.1.1 0) * conj (phase (obs z e.1.1 0))) *
                    (conj (phase (obs z e.1.2 0)) * phase (obs z e.1.2 0)) := by ring
            _ = 1 * 1 := by rw [h1, h2]
            _ = 1 := mul_one 1
        rw [heq, Complex.one_re]
      rw [hcos, mul_one]
    exact le_antisymm (optimum_mem_Icc w hw z).2 (hscore ▸ score_le_optimum w z hθ)
  unfold expectedOpt
  rw [integral_congr_ae hae_opt]
  simp

lemma expectedOpt_lower_bound {n m : ℕ} [NeZero n] (hm : 0 < m)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    maxDegree w + coefficient m * ((∑ e, w e) - maxDegree w) ≤ expectedOpt m w := by
  let deg : Fin n → ℝ := fun h => ∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then w e else 0
  have hmax_ex : ∃ h : Fin n, maxDegree w = deg h := by
    unfold maxDegree
    obtain ⟨h, _, hh⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty deg
    exact ⟨h, hh⟩
  obtain ⟨h, hh⟩ := hmax_ex
  let θ : Sample n m → Fin n → ℝ := fun z i => if i = h then 0 else (covariance z i h).arg
  have hθ : ∀ z i, θ z i ∈ Set.Icc (-Real.pi) Real.pi := by
    intro z i
    by_cases hi : i = h
    · simp [θ, hi, Real.pi_pos.le]
    · simp only [θ, hi, if_false]
      exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  let f_edge : Edge n → Sample n m → ℝ := fun e z =>
    w e * Real.cos ((covariance z e.1.1 e.1.2).arg - (θ z e.1.1 - θ z e.1.2))
  have hf_int : ∀ e : Edge n, Integrable (f_edge e) (law n m) := by
    intro e
    refine Integrable.of_bound ?_ (w e) (ae_of_all _ fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.const_mul (Real.continuous_cos.measurable.comp ?_) _
      refine (Complex.measurable_arg.comp (measurable_covariance e.1.1 e.1.2)).sub ?_
      have hm_arg : ∀ i, Measurable (fun z : Sample n m => θ z i) := by
        intro i
        by_cases hi : i = h
        · simp [θ, hi, measurable_const]
        · simp [θ, hi]
          exact Complex.measurable_arg.comp (measurable_covariance i h)
      exact (hm_arg e.1.1).sub (hm_arg e.1.2)
    · dsimp [f_edge]
      rw [abs_mul, abs_of_nonneg (hw e)]
      calc
        w e * |Real.cos ((covariance z e.1.1 e.1.2).arg - (θ z e.1.1 - θ z e.1.2))|
            ≤ w e * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (hw e)
        _ = w e := mul_one _
  have hscore_le : ∫ z : Sample n m, score w z (θ z) ∂law n m ≤ expectedOpt m w := by
    have hint_score : Integrable (fun z : Sample n m => score w z (θ z)) (law n m) :=
      integrable_finsetSum _ fun e _ => hf_int e
    exact integral_mono hint_score (integrable_optimum w hw) fun z => score_le_optimum w z (hθ z)
  have h_sum_edges :
      ∫ z : Sample n m, score w z (θ z) ∂law n m = ∑ e : Edge n, ∫ z : Sample n m, f_edge e z ∂law n m := by
    have heq : (fun z : Sample n m => score w z (θ z)) = fun z => ∑ e : Edge n, f_edge e z := by
      ext z; rfl
    rw [heq]
    exact integral_finsetSum _ fun e _ => hf_int e
  have h_each_edge : ∀ e : Edge n,
      (if e.1.1 = h ∨ e.1.2 = h then w e else w e * coefficient m) ≤
        ∫ z : Sample n m, f_edge e z ∂law n m := by
    intro e
    let i := e.1.1
    let j := e.1.2
    have hij : i ≠ j := e.2.ne
    by_cases hmem : i = h ∨ j = h
    · rw [if_pos hmem]
      have h_all : ∀ z : Sample n m, f_edge e z = w e := by
        intro z
        dsimp [f_edge]
        have hcos : Real.cos ((covariance z i j).arg - (θ z i - θ z j)) = 1 := by
          rcases hmem with hih | hjh
          · have hjh : j ≠ h := fun h' => hij (hih.trans h'.symm)
            have hth : θ z i = 0 := if_pos hih
            have htj : θ z j = (covariance z j i).arg := by
              rw [show θ z j = (covariance z j h).arg from if_neg hjh, hih]
            rw [hth, htj, cos_arg_sub_eq_re]
            have hsub : -Complex.I * ((0 - (covariance z j i).arg : ℝ) : ℂ) =
                Complex.I * ((covariance z j i).arg : ℂ) := by
              push_cast; ring
            rw [hsub, ← phase_eq_exp_arg, covariance_conj_symm, phase_conj,
              mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
            norm_num
          · have hih : i ≠ h := fun h' => hij (h'.trans hjh.symm)
            have hti : θ z i = (covariance z i j).arg := by
              rw [show θ z i = (covariance z i h).arg from if_neg hih, hjh]
            have htj : θ z j = 0 := if_pos hjh
            rw [hti, htj, sub_zero, sub_self, Real.cos_zero]
        rw [hcos, mul_one]
      simp_rw [h_all]
      simp
    · rw [if_neg hmem]
      push Not at hmem
      have hih : i ≠ h := hmem.1
      have hjh : j ≠ h := hmem.2
      let idx : Fin 3 → Fin n := ![i, j, h]
      have hidx : Function.Injective idx := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hij
        · exact absurd hab hih
        · exact absurd hab.symm hij
        · rfl
        · exact absurd hab hjh
        · exact absurd hab.symm hih
        · exact absurd hab.symm hjh
        · rfl
      have hint_cos :
          ∫ z : Sample n m, Real.cos ((covariance z i j).arg - (θ z i - θ z j)) ∂law n m ≥
            coefficient m := by
        have h_cos_eq : ∀ z : Sample n m,
            Real.cos ((covariance z i j).arg - (θ z i - θ z j)) =
              (phase ⟪sampleToVec z (idx 1), sampleToVec z (idx 0)⟫_ℂ *
                conj (phase ⟪sampleToVec z (idx 2), sampleToVec z (idx 0)⟫_ℂ) *
                phase ⟪sampleToVec z (idx 2), sampleToVec z (idx 1)⟫_ℂ).re := by
          intro z
          have hti : θ z i = (covariance z i h).arg := if_neg hih
          have htj : θ z j = (covariance z j h).arg := if_neg hjh
          rw [hti, htj, cos_arg_sub_diff_eq_re]
          rw [phase_covariance_eq hm, phase_covariance_eq hm, phase_covariance_eq hm]
          rfl
        simp_rw [h_cos_eq]
        have hp : Measurable phase := by
          unfold phase
          exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
            (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
        have hmap := law_map_rows (m := m) idx hidx
        have haesm : AEStronglyMeasurable
            (fun y : Fin 3 → Vec m =>
              (phase ⟪y 1, y 0⟫_ℂ * conj (phase ⟪y 2, y 0⟫_ℂ) * phase ⟪y 2, y 1⟫_ℂ).re)
            (Measure.pi fun _ : Fin 3 => vecMeasure m) := by
          refine Measurable.aestronglyMeasurable ?_
          refine Complex.continuous_re.measurable.comp ?_
          refine ((hp.comp ?_).mul (Complex.continuous_conj.measurable.comp (hp.comp ?_))).mul (hp.comp ?_)
          · exact ((continuous_apply 1).inner (continuous_apply 0)).measurable
          · exact ((continuous_apply 2).inner (continuous_apply 0)).measurable
          · exact ((continuous_apply 2).inner (continuous_apply 1)).measurable
        have hmeas_row : Measurable (fun z : Sample n m => fun r : Fin 3 => sampleToVec z (idx r)) := by
          refine measurable_pi_lambda _ fun r => ?_
          unfold sampleToVec toVec
          refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun k => ?_)
          exact measurable_obs (idx r) k
        have haesm' : AEStronglyMeasurable
            (fun y : Fin 3 → Vec m =>
              (phase ⟪y 1, y 0⟫_ℂ * conj (phase ⟪y 2, y 0⟫_ℂ) * phase ⟪y 2, y 1⟫_ℂ).re)
            ((law n m).map (fun z : Sample n m => fun r : Fin 3 => sampleToVec z (idx r))) := by
          rw [hmap]; exact haesm
        change coefficient m ≤
          ∫ z : Sample n m, (fun y : Fin 3 → Vec m =>
            (phase ⟪y 1, y 0⟫_ℂ * conj (phase ⟪y 2, y 0⟫_ℂ) * phase ⟪y 2, y 1⟫_ℂ).re)
            (fun r : Fin 3 => sampleToVec z (idx r)) ∂law n m
        rw [← integral_map hmeas_row.aemeasurable haesm', hmap]
        exact integral_triple_phase_ge hm
      have hf_eq : (fun z : Sample n m => f_edge e z) =
          fun z => w e * Real.cos ((covariance z i j).arg - (θ z i - θ z j)) := rfl
      rw [hf_eq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hint_cos (hw e)
  have h_sum_lb :
      maxDegree w + coefficient m * ((∑ e, w e) - maxDegree w) =
        ∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then w e else w e * coefficient m := by
    rw [hh]
    have hsplit : ∑ e : Edge n, w e =
        (∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then w e else 0) +
          ∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then 0 else w e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hmem : e.1.1 = h ∨ e.1.2 = h <;> simp [hmem]
    have hsplit2 : ∑ e : Edge n, (if e.1.1 = h ∨ e.1.2 = h then w e else w e * coefficient m) =
        (∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then w e else 0) +
          coefficient m * ∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then 0 else w e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hmem : e.1.1 = h ∨ e.1.2 = h <;> simp [hmem, mul_comm]
    dsimp [deg] at hsplit hsplit2 ⊢
    rw [hsplit, hsplit2]
    ring
  calc
    maxDegree w + coefficient m * ((∑ e, w e) - maxDegree w)
        = ∑ e : Edge n, if e.1.1 = h ∨ e.1.2 = h then w e else w e * coefficient m := h_sum_lb
    _ ≤ ∑ e : Edge n, ∫ z : Sample n m, f_edge e z ∂law n m :=
      Finset.sum_le_sum fun e _ => h_each_edge e
    _ = ∫ z : Sample n m, score w z (θ z) ∂law n m := h_sum_edges.symm
    _ ≤ expectedOpt m w := hscore_le

lemma coefficient_nonneg (m : ℕ) : 0 ≤ coefficient m := by
  unfold coefficient
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => by positivity)

lemma prod_ratio_sq_ge (r : ℕ) :
    (1 : ℝ) / (2 * (r : ℝ) + 1) ≤
      (∏ k ∈ Finset.range r, (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have h2 : (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3) ≤
        ((2 * (r : ℝ) + 2) / (2 * (r : ℝ) + 3)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (r : ℝ)]
    have h3 : (1 : ℝ) / (2 * ((r + 1 : ℕ) : ℝ) + 1) =
        ((1 : ℝ) / (2 * (r : ℝ) + 1)) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3)) := by
      push_cast
      have hpos : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    calc
      (1 : ℝ) / (2 * ((r + 1 : ℕ) : ℝ) + 1)
          = ((1 : ℝ) / (2 * (r : ℝ) + 1)) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 3)) := h3
      _ ≤ (∏ k ∈ Finset.range r, (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 *
            ((2 * (r : ℝ) + 2) / (2 * (r : ℝ) + 3)) ^ 2 :=
          mul_le_mul ih h2 (by positivity) (sq_nonneg _)

lemma coefficient_sq_ge {m : ℕ} (hm : 1 ≤ m) :
    (Real.pi / 4) ^ 2 / (2 * (m : ℝ)) ≤ coefficient m ^ 2 := by
  unfold coefficient
  rw [mul_pow]
  have hr : (1 : ℝ) / (2 * (m : ℝ)) ≤
      (∏ k ∈ Finset.range (m - 1), (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 := by
    have hle : 2 * ((m - 1 : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      linarith
    calc
      (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / (2 * ((m - 1 : ℕ) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      _ ≤ _ := prod_ratio_sq_ge (m - 1)
  have hprod_eq : (∏ k ∈ Finset.range (m - 1), (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) =
      ∏ k ∈ Finset.range (m - 1), (2 * ((k : ℝ) + 1)) / (2 * ((k : ℝ) + 1) + 1) :=
    Finset.prod_congr rfl fun k _ => by ring
  calc
    (Real.pi / 4) ^ 2 / (2 * (m : ℝ)) = (Real.pi / 4) ^ 2 * (1 / (2 * (m : ℝ))) := by ring
    _ ≤ (Real.pi / 4) ^ 2 *
          (∏ k ∈ Finset.range (m - 1), (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = (Real.pi / 4) ^ 2 *
          (∏ k ∈ Finset.range (m - 1), (2 * ((k : ℝ) + 1)) / (2 * ((k : ℝ) + 1) + 1)) ^ 2 := by
        rw [hprod_eq]

lemma card_edge_eq_choose_two (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have h1 : Fintype.card (Edge n) = ∑ j : Fin n, Fintype.card {i : Fin n // i < j} := by
    let e : Edge n ≃ Σ j : Fin n, {i : Fin n // i < j} :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ => ⟨j, ⟨i, hij⟩⟩
        invFun := fun ⟨j, ⟨i, hij⟩⟩ => ⟨(i, j), hij⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have h2 : ∀ j : Fin n, Fintype.card {i : Fin n // i < j} = (j : ℕ) := by
    intro j
    let e : {i : Fin n // i < j} ≃ Fin (j : ℕ) :=
      { toFun := fun ⟨i, hij⟩ => ⟨i.1, hij⟩
        invFun := fun k => ⟨⟨k.1, k.2.trans j.2⟩, k.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [h1]
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x) n, Finset.sum_range_id, Nat.choose_two_right]

lemma maxDegree_ones {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    maxDegree (fun _ : Edge n => (1 : ℝ)) = (n : ℝ) - 1 := by
  unfold maxDegree
  have hdeg : ∀ i : Fin n,
      (∑ e : Edge n, if e.1.1 = i ∨ e.1.2 = i then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
    intro i
    let s := (Finset.univ : Finset (Fin n)).erase i
    have hcard : s.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hbij : (∑ e : Edge n, if e.1.1 = i ∨ e.1.2 = i then (1 : ℝ) else 0) = (s.card : ℝ) := by
      let f : Edge n → Fin n := fun e => if e.1.1 = i then e.1.2 else e.1.1
      rw [← Finset.sum_filter (p := fun e : Edge n => e.1.1 = i ∨ e.1.2 = i)]
      have hcard_eq : (Finset.univ.filter fun e : Edge n => e.1.1 = i ∨ e.1.2 = i).card = s.card := by
        refine Finset.card_bij (fun e _ => if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
          rcases he with h1 | h2
          · rw [if_pos h1, ← h1]; exact e.2.ne'
          · have h1 : e.1.1 ≠ i := h2 ▸ e.2.ne
            rw [if_neg h1, ← h2]; exact e.2.ne
        · intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          ext1
          rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
          · rw [if_pos h1, if_pos h2] at heq
            exact Prod.ext (h1.trans h2.symm) heq
          · have h2' : e₂.1.1 ≠ i := h2 ▸ e₂.2.ne
            rw [if_pos h1, if_neg h2'] at heq
            exact absurd (heq ▸ h1 ▸ e₁.2) (not_lt.mpr (h2 ▸ e₂.2).le)
          · have h1' : e₁.1.1 ≠ i := h1 ▸ e₁.2.ne
            rw [if_neg h1', if_pos h2] at heq
            exact absurd (h1 ▸ e₁.2) (not_lt.mpr (heq ▸ h2 ▸ e₂.2).le)
          · have h1' : e₁.1.1 ≠ i := h1 ▸ e₁.2.ne
            have h2' : e₂.1.1 ≠ i := h2 ▸ e₂.2.ne
            rw [if_neg h1', if_neg h2'] at heq
            exact Prod.ext heq (h1.trans h2.symm)
        · intro k hk
          simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · refine ⟨⟨(k, i), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
            simp [hlt.ne]
          · refine ⟨⟨(i, k), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
            simp
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq]
    rw [hbij, hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [hdeg]
  exact Finset.sup'_const _ _

lemma meanFraction_lower_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    2 / (n : ℝ) + coefficient m * (1 - 2 / (n : ℝ)) ≤ meanFraction n m := by
  have : NeZero n := ⟨by omega⟩
  unfold meanFraction
  have hlb := expectedOpt_lower_bound hm (fun _ : Edge n => (1 : ℝ)) (fun _ => zero_le_one)
  have hsum : (∑ _ : Edge n, (1 : ℝ)) = (n.choose 2 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_edge_eq_choose_two]
  have hmax : maxDegree (fun _ : Edge n => (1 : ℝ)) = (n : ℝ) - 1 := maxDegree_ones hn
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    norm_num
  have hc_pos : 0 < (n.choose 2 : ℝ) := by
    rw [hc2]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hsum, hmax] at hlb
  have hdiv : ((n : ℝ) - 1 + coefficient m * ((n.choose 2 : ℝ) - ((n : ℝ) - 1))) / (n.choose 2 : ℝ) =
      2 / (n : ℝ) + coefficient m * (1 - 2 / (n : ℝ)) := by
    rw [hc2]
    field_simp
  rw [← hdiv]
  exact div_le_div_of_nonneg_right hlb hc_pos.le

lemma score_ones_pow_four_le_trace {n m : ℕ} (hm : 0 < m) (z : Sample n m) (θ : Fin n → ℝ) :
    (2 * score (fun _ : Edge n => (1 : ℝ)) z θ) ^ 4 ≤
      (n : ℝ) ^ 4 *
        (((Matrix.of fun i j : Fin n => if i = j then (0 : ℂ) else phase (covariance z i j)) ^ 4).trace).re := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if i = j then 0 else phase (covariance z i j)
  let x : Fin n → ℂ := fun i => Complex.exp (Complex.I * (θ i : ℂ))
  have hx_norm : ∀ i, ‖x i‖ = 1 := fun i => by
    dsimp [x]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hA_symm : ∀ i j, A j i = conj (A i j) := by
    intro i j
    dsimp [A]
    by_cases hij : i = j
    · simp [hij]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, if_false]
      rw [covariance_conj_symm, phase_conj]
  have hsum_x : (∑ i : Fin n, conj (x i) * ∑ j : Fin n, A i j * x j).re =
      2 * score (fun _ : Edge n => (1 : ℝ)) z θ := by
    have hsplit : (∑ i : Fin n, conj (x i) * ∑ j : Fin n, A i j * x j).re =
        ∑ p : Fin n × Fin n, (conj (x p.1) * (A p.1 p.2 * x p.2)).re := by
      simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type', Complex.re_sum]
    rw [hsplit]
    let f : Fin n × Fin n → ℝ := fun p => (conj (x p.1) * (A p.1 p.2 * x p.2)).re
    have hsym : ∀ i j : Fin n, f (j, i) = f (i, j) := by
      intro i j
      dsimp [f]
      rw [← Complex.conj_re]
      congr 1
      rw [map_mul, map_mul, conj_conj, hA_symm i j, conj_conj]
      ring
    have hlt_eq : (∑ p : Fin n × Fin n with p.1 < p.2, f p) =
        score (fun _ : Edge n => (1 : ℝ)) z θ := by
      unfold score
      refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : Edge n)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_univ _
      · intro p hp q hq h
        exact congrArg Subtype.val h
      · intro e _
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        dsimp [f, A, x]
        rw [if_neg he.ne, one_mul, cos_arg_sub_eq_re]
        have heq_exp : conj (Complex.exp (Complex.I * (θ e.1 : ℂ))) *
            (phase (covariance z e.1 e.2) * Complex.exp (Complex.I * (θ e.2 : ℂ))) =
            phase (covariance z e.1 e.2) * Complex.exp (-Complex.I * ((θ e.1 - θ e.2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_conj]
          have hcj : conj (Complex.I * (θ e.1 : ℂ)) = -Complex.I * (θ e.1 : ℂ) := by
            simp [mul_comm]
          rw [hcj, mul_left_comm, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [heq_exp]
    have hgt_eq : (∑ p : Fin n × Fin n with p.2 < p.1, f p) =
        ∑ p : Fin n × Fin n with p.1 < p.2, f p := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hp |>.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hq |>.2⟩, rfl⟩
      · intro p _
        exact hsym p.2 p.1
    have heq_diag : (∑ p : Fin n × Fin n with p.1 = p.2, f p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpe : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      dsimp [f, A]
      simp [hpe]
    have hpart : ∑ p : Fin n × Fin n, f p =
        (∑ p : Fin n × Fin n with p.1 < p.2, f p) +
          (∑ p : Fin n × Fin n with p.2 < p.1, f p) +
          (∑ p : Fin n × Fin n with p.1 = p.2, f p) := by
      have hdisj1 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
          (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact absurd h1 (not_lt.mpr h2.le)
      have hdisj2 : Disjoint ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1))
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_union] at hp1
        have hpe : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
        rcases hp1 with h | h
        · exact (Finset.mem_filter.mp h).2.ne hpe
        · exact (Finset.mem_filter.mp h).2.ne' hpe
      have hunion : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      conv_lhs => rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    rw [hpart, hlt_eq, hgt_eq, hlt_eq, heq_diag]
    ring
  let y : Fin n → ℂ := fun i => ∑ j : Fin n, A i j * x j
  have hcs1 : (2 * score (fun _ : Edge n => (1 : ℝ)) z θ) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
    rw [← hsum_x]
    calc
      ((∑ i : Fin n, conj (x i) * y i).re) ^ 2
          = |(∑ i : Fin n, conj (x i) * y i).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖∑ i : Fin n, conj (x i) * y i‖ ^ 2 := by
        gcongr
        exact Complex.abs_re_le_norm _
      _ ≤ (∑ i : Fin n, ‖conj (x i) * y i‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ = (∑ i : Fin n, ‖x i‖ * ‖y i‖) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_conj]
      _ ≤ (∑ i : Fin n, ‖x i‖ ^ 2) * (∑ i : Fin n, ‖y i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
        congr 1
        simp [hx_norm]
  let B : Matrix (Fin n) (Fin n) ℂ := A * A
  have hB_symm : ∀ j k, B j k = conj (B k j) := by
    intro j k
    dsimp [B]
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hA_symm, ← hA_symm, mul_comm]
  have hy_norm_eq : (∑ i : Fin n, ‖y i‖ ^ 2 : ℝ) =
      (∑ k : Fin n, conj (x k) * ∑ j : Fin n, B k j * x j).re := by
    have hC : (∑ i : Fin n, ((‖y i‖ ^ 2 : ℝ) : ℂ)) =
        ∑ k : Fin n, conj (x k) * ∑ j : Fin n, B k j * x j := by
      have h1 : ∀ i : Fin n, ((‖y i‖ ^ 2 : ℝ) : ℂ) = y i * conj (y i) := by
        intro i
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
      simp_rw [h1]
      dsimp [y, B]
      simp_rw [Matrix.mul_apply, map_sum, map_mul, ← hA_symm, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have := congr_arg Complex.re hC
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using this
  have hcs2 : (∑ i : Fin n, ‖y i‖ ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, ‖∑ j : Fin n, B k j * x j‖ ^ 2 := by
    rw [hy_norm_eq]
    calc
      ((∑ k : Fin n, conj (x k) * ∑ j : Fin n, B k j * x j).re) ^ 2
          = |(∑ k : Fin n, conj (x k) * ∑ j : Fin n, B k j * x j).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖∑ k : Fin n, conj (x k) * ∑ j : Fin n, B k j * x j‖ ^ 2 := by
        gcongr
        exact Complex.abs_re_le_norm _
      _ ≤ (∑ k : Fin n, ‖conj (x k) * ∑ j : Fin n, B k j * x j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ = (∑ k : Fin n, ‖x k‖ * ‖∑ j : Fin n, B k j * x j‖) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_conj]
      _ ≤ (∑ k : Fin n, ‖x k‖ ^ 2) * (∑ k : Fin n, ‖∑ j : Fin n, B k j * x j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (n : ℝ) * ∑ k : Fin n, ‖∑ j : Fin n, B k j * x j‖ ^ 2 := by
        congr 1
        simp [hx_norm]
  have hcs3 : ∀ k : Fin n,
      ‖∑ j : Fin n, B k j * x j‖ ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖B k j‖ ^ 2 := by
    intro k
    calc
      ‖∑ j : Fin n, B k j * x j‖ ^ 2 ≤ (∑ j : Fin n, ‖B k j * x j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ = (∑ j : Fin n, ‖B k j‖ * ‖x j‖) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [norm_mul]
      _ ≤ (∑ j : Fin n, ‖B k j‖ ^ 2) * (∑ j : Fin n, ‖x j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (n : ℝ) * ∑ j : Fin n, ‖B k j‖ ^ 2 := by
        rw [mul_comm]
        congr 1
        simp [hx_norm]
  have htrace_eq : ∑ k : Fin n, ∑ j : Fin n, ‖B k j‖ ^ 2 = ((A ^ 4).trace).re := by
    have hpow : A ^ 4 = B * B := by
      dsimp [B]
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    rw [hpow]
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB_symm j k, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  calc
    (2 * score (fun _ : Edge n => (1 : ℝ)) z θ) ^ 4
        = ((2 * score (fun _ : Edge n => (1 : ℝ)) z θ) ^ 2) ^ 2 := by ring
    _ ≤ ((n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2) ^ 2 := by
        gcongr
    _ = (n : ℝ) ^ 2 * (∑ i : Fin n, ‖y i‖ ^ 2) ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * ∑ k : Fin n, ‖∑ j : Fin n, B k j * x j‖ ^ 2) := by
        gcongr
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * ∑ k : Fin n, ((n : ℝ) * ∑ j : Fin n, ‖B k j‖ ^ 2)) := by
        gcongr with k _
        exact hcs3 k
    _ = (n : ℝ) ^ 4 * ∑ k : Fin n, ∑ j : Fin n, ‖B k j‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring
    _ = (n : ℝ) ^ 4 * ((A ^ 4).trace).re := by rw [htrace_eq]

lemma card_not_injective_fin4 (n : ℕ) :
    (Finset.univ.filter fun p : Fin 4 → Fin n => ¬Function.Injective p).card ≤ 6 * n ^ 3 := by
  let S (a b : Fin 4) : Finset (Fin 4 → Fin n) := Finset.univ.filter fun p => p a = p b
  have hsub : (Finset.univ.filter fun p : Fin 4 → Fin n => ¬Function.Injective p) ⊆
      S 0 1 ∪ (S 0 2 ∪ (S 0 3 ∪ (S 1 2 ∪ (S 1 3 ∪ S 2 3)))) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hex : ∃ a b : Fin 4, a ≠ b ∧ p a = p b := by
      by_contra h
      push Not at h
      apply hp
      intro a b hab
      by_contra hne
      exact h a b hne hab
    obtain ⟨a, b, hab, hpab⟩ := hex
    fin_cases a <;> fin_cases b <;> simp_all [S, eq_comm]
  have hcardS : ∀ a b : Fin 4, a ≠ b → (S a b).card ≤ n ^ 3 := by
    intro a b hab
    let f : Fin 3 → Fin 4 := Fin.succAbove b
    have hf : Function.Injective f := Fin.succAbove_right_injective
    have hinj : ∀ p₁ ∈ S a b, ∀ p₂ ∈ S a b, (fun r => p₁ (f r)) = (fun r => p₂ (f r)) → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ a = p₁ b := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂ a = p₂ b := (Finset.mem_filter.mp hp₂).2
      funext c
      by_cases hc : c = b
      · rw [hc, ← h1, ← h2]
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hab
        simpa [f, hr] using congr_fun heq r
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hc
        simpa [f, hr] using congr_fun heq r
    calc
      (S a b).card ≤ Fintype.card (Fin 3 → Fin n) := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = n ^ 3 := by simp
  calc
    (Finset.univ.filter fun p : Fin 4 → Fin n => ¬Function.Injective p).card
        ≤ (S 0 1 ∪ (S 0 2 ∪ (S 0 3 ∪ (S 1 2 ∪ (S 1 3 ∪ S 2 3))))).card := Finset.card_le_card hsub
    _ ≤ (S 0 1).card + ((S 0 2).card + ((S 0 3).card + ((S 1 2).card + ((S 1 3).card + (S 2 3).card)))) := by
        refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)
        exact Finset.card_union_le _ _
    _ ≤ n ^ 3 + (n ^ 3 + (n ^ 3 + (n ^ 3 + (n ^ 3 + n ^ 3)))) := by
        refine add_le_add (hcardS 0 1 (by decide)) (add_le_add (hcardS 0 2 (by decide))
          (add_le_add (hcardS 0 3 (by decide)) (add_le_add (hcardS 1 2 (by decide))
            (add_le_add (hcardS 1 3 (by decide)) (hcardS 2 3 (by decide))))))
    _ = 6 * n ^ 3 := by ring

lemma meanFraction_pow_four_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    meanFraction n m ^ 4 ≤ 16 * (Real.pi ^ 2 / (m : ℝ) + 6 / (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  let w₁ : Edge n → ℝ := fun _ => 1
  let A : Sample n m → Matrix (Fin n) (Fin n) ℂ := fun z =>
    Matrix.of fun i j => if i = j then 0 else phase (covariance z i j)
  let T : (Fin 4 → Fin n) → Sample n m → ℝ := fun p z =>
    (A z (p 0) (p 1) * A z (p 1) (p 2) * A z (p 2) (p 3) * A z (p 3) (p 0)).re
  have hp : Measurable phase := by
    unfold phase
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
  have hT_int : ∀ p : Fin 4 → Fin n, Integrable (T p) (law n m) := by
    intro p
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine Complex.continuous_re.measurable.comp ?_
      have hA_meas : ∀ i j : Fin n, Measurable (fun z : Sample n m => A z i j) := by
        intro i j
        dsimp [A]
        by_cases hij : i = j
        · simp [hij, measurable_const]
        · simp [hij]
          exact hp.comp (measurable_covariance i j)
      exact (((hA_meas _ _).mul (hA_meas _ _)).mul (hA_meas _ _)).mul (hA_meas _ _)
    · dsimp [T]
      have hnormA : ∀ i j, ‖A z i j‖ ≤ 1 := by
        intro i j
        dsimp [A]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, norm_phase]
      calc
        ‖(A z (p 0) (p 1) * A z (p 1) (p 2) * A z (p 2) (p 3) * A z (p 3) (p 0)).re‖
            ≤ ‖A z (p 0) (p 1) * A z (p 1) (p 2) * A z (p 2) (p 3) * A z (p 3) (p 0)‖ :=
          Complex.abs_re_le_norm _
        _ = ‖A z (p 0) (p 1)‖ * ‖A z (p 1) (p 2)‖ * ‖A z (p 2) (p 3)‖ * ‖A z (p 3) (p 0)‖ := by
          simp only [norm_mul]
        _ ≤ 1 * 1 * 1 * 1 := by
          gcongr <;> exact hnormA _ _
        _ = 1 := by norm_num
  have htrace_expand : ∀ z : Sample n m, (((A z) ^ 4).trace).re = ∑ p : Fin 4 → Fin n, T p z := by
    intro z
    have hpow : (A z) ^ 4 = ((A z) * (A z)) * ((A z) * (A z)) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    rw [hpow]
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    let e4 : (Fin 4 → Fin n) ≃ Fin n × Fin n × Fin n × Fin n :=
      { toFun := fun p => (p 0, p 1, p 2, p 3)
        invFun := fun ⟨i, j, k, l⟩ => ![i, j, k, l]
        left_inv := fun p => by funext a; fin_cases a <;> rfl
        right_inv := fun ⟨i, j, k, l⟩ => rfl }
    rw [Fintype.sum_equiv e4 _ (fun q => (A z q.1 q.2.1 * A z q.2.1 q.2.2.1 * A z q.2.2.1 q.2.2.2 * A z q.2.2.2 q.1).re) (fun p => by
      dsimp [T, e4])]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ring
  have hopt_pow4 : ∀ z : Sample n m,
      (2 * optimum w₁ z) ^ 4 ≤ (n : ℝ) ^ 4 * (((A z) ^ 4).trace).re := by
    intro z
    obtain ⟨⟨θ, _, hθ⟩, _⟩ := isGreatest_scores w₁ z
    rw [← hθ]
    exact score_ones_pow_four_le_trace hm z θ
  have hint_opt : Integrable (fun z : Sample n m => 2 * optimum w₁ z) (law n m) :=
    (integrable_optimum w₁ (fun _ => zero_le_one)).const_mul 2
  have hint_opt4 : Integrable (fun z : Sample n m => (2 * optimum w₁ z) ^ 4) (law n m) := by
    refine Integrable.of_bound ?_ ((2 * ∑ e : Edge n, w₁ e) ^ 4) (ae_of_all _ fun z => ?_)
    · exact ((measurable_optimum w₁).const_mul 2 |>.pow_const 4).aestronglyMeasurable
    · have hbd : |2 * optimum w₁ z| ≤ 2 * ∑ e : Edge n, w₁ e := by
        have := optimum_mem_Icc w₁ (fun _ => zero_le_one) z
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 4
  have hjensen : (2 * expectedOpt m w₁) ^ 4 ≤ ∫ z : Sample n m, (2 * optimum w₁ z) ^ 4 ∂law n m := by
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 4) :=
      Even.convexOn_pow (by decide : Even 4)
    have h := hconv.map_integral_le (continuous_pow 4).continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hint_opt hint_opt4
    have heq : (∫ z : Sample n m, 2 * optimum w₁ z ∂law n m) = 2 * expectedOpt m w₁ := by
      unfold expectedOpt
      exact integral_const_mul 2 (optimum w₁)
    simpa [heq] using h
  have hint_trace : Integrable (fun z : Sample n m => (((A z) ^ 4).trace).re) (law n m) := by
    simp_rw [htrace_expand]
    exact integrable_finsetSum _ fun p _ => hT_int p
  have hT_bound : ∀ p : Fin 4 → Fin n,
      ∫ z : Sample n m, T p z ∂law n m ≤
        if Function.Injective p then Real.pi ^ 2 / (m : ℝ) else 1 := by
    intro p
    by_cases hp_inj : Function.Injective p
    · rw [if_pos hp_inj]
      have h_eq : ∀ z : Sample n m, T p z =
          (phase ⟪sampleToVec z (p 1), sampleToVec z (p 0)⟫_ℂ *
            phase ⟪sampleToVec z (p 2), sampleToVec z (p 1)⟫_ℂ *
            phase ⟪sampleToVec z (p 3), sampleToVec z (p 2)⟫_ℂ *
            phase ⟪sampleToVec z (p 0), sampleToVec z (p 3)⟫_ℂ).re := by
        intro z
        dsimp [T, A]
        have h01 : p 0 ≠ p 1 := hp_inj.ne (by decide)
        have h12 : p 1 ≠ p 2 := hp_inj.ne (by decide)
        have h23 : p 2 ≠ p 3 := hp_inj.ne (by decide)
        have h30 : p 3 ≠ p 0 := hp_inj.ne (by decide)
        simp only [h01, h12, h23, h30, if_false]
        rw [phase_covariance_eq hm, phase_covariance_eq hm,
          phase_covariance_eq hm, phase_covariance_eq hm]
      simp_rw [h_eq]
      have hmap := law_map_rows (m := m) p hp_inj
      have haesm : AEStronglyMeasurable
          (fun y : Fin 4 → Vec m =>
            (phase ⟪y 1, y 0⟫_ℂ * phase ⟪y 2, y 1⟫_ℂ * phase ⟪y 3, y 2⟫_ℂ * phase ⟪y 0, y 3⟫_ℂ).re)
          (Measure.pi fun _ : Fin 4 => vecMeasure m) := by
        refine Measurable.aestronglyMeasurable ?_
        refine Complex.continuous_re.measurable.comp ?_
        refine (((hp.comp ?_).mul (hp.comp ?_)).mul (hp.comp ?_)).mul (hp.comp ?_)
        · exact ((continuous_apply 1).inner (continuous_apply 0)).measurable
        · exact ((continuous_apply 2).inner (continuous_apply 1)).measurable
        · exact ((continuous_apply 3).inner (continuous_apply 2)).measurable
        · exact ((continuous_apply 0).inner (continuous_apply 3)).measurable
      have hmeas_row : Measurable (fun z : Sample n m => fun r : Fin 4 => sampleToVec z (p r)) := by
        refine measurable_pi_lambda _ fun r => ?_
        unfold sampleToVec toVec
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun k => ?_)
        exact measurable_obs (p r) k
      have haesm' : AEStronglyMeasurable
          (fun y : Fin 4 → Vec m =>
            (phase ⟪y 1, y 0⟫_ℂ * phase ⟪y 2, y 1⟫_ℂ * phase ⟪y 3, y 2⟫_ℂ * phase ⟪y 0, y 3⟫_ℂ).re)
          ((law n m).map (fun z : Sample n m => fun r : Fin 4 => sampleToVec z (p r))) := by
        rw [hmap]; exact haesm
      change (∫ z : Sample n m, (fun y : Fin 4 → Vec m =>
        (phase ⟪y 1, y 0⟫_ℂ * phase ⟪y 2, y 1⟫_ℂ * phase ⟪y 3, y 2⟫_ℂ * phase ⟪y 0, y 3⟫_ℂ).re)
        (fun r : Fin 4 => sampleToVec z (p r)) ∂law n m) ≤ Real.pi ^ 2 / (m : ℝ)
      rw [← integral_map hmeas_row.aemeasurable haesm', hmap]
      exact integral_quad_phase_le hm
    · rw [if_neg hp_inj]
      calc
        ∫ z : Sample n m, T p z ∂law n m ≤ ∫ _ : Sample n m, (1 : ℝ) ∂law n m := by
          refine integral_mono (hT_int p) (integrable_const _) fun z => ?_
          dsimp [T]
          have hnormA : ∀ i j, ‖A z i j‖ ≤ 1 := by
            intro i j
            dsimp [A]
            by_cases hij : i = j
            · simp [hij]
            · simp [hij, norm_phase]
          calc
            (A z (p 0) (p 1) * A z (p 1) (p 2) * A z (p 2) (p 3) * A z (p 3) (p 0)).re
                ≤ ‖A z (p 0) (p 1) * A z (p 1) (p 2) * A z (p 2) (p 3) * A z (p 3) (p 0)‖ :=
              Complex.re_le_norm _
            _ = ‖A z (p 0) (p 1)‖ * ‖A z (p 1) (p 2)‖ * ‖A z (p 2) (p 3)‖ * ‖A z (p 3) (p 0)‖ := by
              simp only [norm_mul]
            _ ≤ 1 * 1 * 1 * 1 := by gcongr <;> exact hnormA _ _
            _ = 1 := by norm_num
        _ = 1 := by simp
  have h_sum_T : (∫ z : Sample n m, (((A z) ^ 4).trace).re ∂law n m) ≤
      (n : ℝ) ^ 4 * (Real.pi ^ 2 / (m : ℝ)) + 6 * (n : ℝ) ^ 3 := by
    simp_rw [htrace_expand]
    rw [integral_finsetSum _ fun p _ => hT_int p]
    calc
      ∑ p : Fin 4 → Fin n, ∫ z : Sample n m, T p z ∂law n m
          ≤ ∑ p : Fin 4 → Fin n, (if Function.Injective p then Real.pi ^ 2 / (m : ℝ) else 1) :=
        Finset.sum_le_sum fun p _ => hT_bound p
      _ ≤ (∑ _ : Fin 4 → Fin n, Real.pi ^ 2 / (m : ℝ)) +
            ∑ p : Fin 4 → Fin n with ¬Function.Injective p, (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin 4 → Fin n => Function.Injective p)]
        refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun p hp => by
          rw [if_neg (Finset.mem_filter.mp hp).2]))
        calc
          ∑ p ∈ Finset.univ.filter (fun p : Fin 4 → Fin n => Function.Injective p),
              (if Function.Injective p then Real.pi ^ 2 / (m : ℝ) else 1)
              = ∑ _ ∈ Finset.univ.filter (fun p : Fin 4 → Fin n => Function.Injective p),
                  Real.pi ^ 2 / (m : ℝ) := by
                refine Finset.sum_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
          _ ≤ ∑ _ : Fin 4 → Fin n, Real.pi ^ 2 / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (n : ℝ) ^ 4 * (Real.pi ^ 2 / (m : ℝ)) +
            ((Finset.univ.filter fun p : Fin 4 → Fin n => ¬Function.Injective p).card : ℝ) := by
        simp
      _ ≤ (n : ℝ) ^ 4 * (Real.pi ^ 2 / (m : ℝ)) + 6 * (n : ℝ) ^ 3 := by
        gcongr
        exact_mod_cast card_not_injective_fin4 n
  have h_opt4_bound : (2 * expectedOpt m w₁) ^ 4 ≤
      (n : ℝ) ^ 8 * (Real.pi ^ 2 / (m : ℝ) + 6 / (n : ℝ)) := by
    calc
      (2 * expectedOpt m w₁) ^ 4 ≤ ∫ z : Sample n m, (2 * optimum w₁ z) ^ 4 ∂law n m := hjensen
      _ ≤ ∫ z : Sample n m, (n : ℝ) ^ 4 * (((A z) ^ 4).trace).re ∂law n m :=
        integral_mono hint_opt4 (hint_trace.const_mul _) hopt_pow4
      _ = (n : ℝ) ^ 4 * ∫ z : Sample n m, (((A z) ^ 4).trace).re ∂law n m :=
        integral_const_mul _ _
      _ ≤ (n : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (Real.pi ^ 2 / (m : ℝ)) + 6 * (n : ℝ) ^ 3) := by
        gcongr
      _ = (n : ℝ) ^ 8 * (Real.pi ^ 2 / (m : ℝ) + 6 / (n : ℝ)) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    norm_num
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrac_eq : 2 * expectedOpt m w₁ = ((n : ℝ) * ((n : ℝ) - 1)) * meanFraction n m := by
    unfold meanFraction
    change 2 * expectedOpt m w₁ = ((n : ℝ) * ((n : ℝ) - 1)) * (expectedOpt m w₁ / (n.choose 2 : ℝ))
    rw [hc2]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hfrac_eq, mul_pow] at h_opt4_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_ge : (n : ℝ) ^ 8 / 16 ≤ ((n : ℝ) * ((n : ℝ) - 1)) ^ 4 := by
    have h2n : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
    have hpow : (n : ℝ) ^ 4 ≤ (2 * ((n : ℝ) - 1)) ^ 4 := pow_le_pow_left₀ hn_pos.le h2n 4
    have h24 : (2 * ((n : ℝ) - 1)) ^ 4 = 16 * ((n : ℝ) - 1) ^ 4 := by ring
    have hmul : (n : ℝ) ^ 4 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * (16 * ((n : ℝ) - 1) ^ 4) :=
      mul_le_mul_of_nonneg_left (h24 ▸ hpow) (pow_nonneg hn_pos.le 4)
    linarith [show (n : ℝ) ^ 4 * (n : ℝ) ^ 4 = (n : ℝ) ^ 8 by ring,
      show (n : ℝ) ^ 4 * (16 * ((n : ℝ) - 1) ^ 4) = 16 * ((n : ℝ) * ((n : ℝ) - 1)) ^ 4 by ring]
  have hn8_pos : (0 : ℝ) < (n : ℝ) ^ 8 := pow_pos hn_pos 8
  have hm_mf : 0 ≤ meanFraction n m := by
    have hlb := meanFraction_lower_bound hn hm
    have hcm := coefficient_nonneg m
    have h1 : 0 ≤ 1 - 2 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]
      exact hn2
    linarith [mul_nonneg hcm h1, show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity]
  have hmf4 : 0 ≤ meanFraction n m ^ 4 := pow_nonneg hm_mf 4
  have hstep : ((n : ℝ) ^ 8 / 16) * meanFraction n m ^ 4 ≤
      (n : ℝ) ^ 8 * (Real.pi ^ 2 / (m : ℝ) + 6 / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right hden_ge hmf4).trans h_opt4_bound
  have hcancel := le_of_mul_le_mul_left (by nlinarith : (n : ℝ) ^ 8 * (meanFraction n m ^ 4 / 16) ≤ (n : ℝ) ^ 8 * (Real.pi ^ 2 / (m : ℝ) + 6 / (n : ℝ))) hn8_pos
  linarith

lemma main_proof :
    (∀ (n m : ℕ) [NeZero n], 0 < m → ∀ w : Edge n → ℝ, (∀ e, 0 ≤ w e) →
      (∀ z : Sample n m, IsGreatest (scores w z) (optimum w z)) ∧
      Integrable (optimum w) (law n m) ∧
      maxDegree w + coefficient m * ((∑ e, w e) - maxDegree w) ≤ expectedOpt m w ∧
      expectedOpt m w ≤ ∑ e, w e ∧
      (m = 1 → expectedOpt m w = ∑ e, w e)) ∧
    (∀ n m : ℕ → ℕ, (∀ j, 2 ≤ n j) → (∀ j, 1 ≤ m j) →
      (Tendsto (fun j => meanFraction (n j) (m j)) atTop (𝓝 0) ↔
        Tendsto n atTop atTop ∧ Tendsto m atTop atTop)) := by
  refine ⟨fun n m _ hm w hw => ?_, fun n m hn hm => ?_⟩
  · refine ⟨fun z => isGreatest_scores w z, integrable_optimum w hw,
      expectedOpt_lower_bound hm w hw, expectedOpt_le_sum w hw, fun hm1 => ?_⟩
    subst hm1
    exact expectedOpt_eq_sum_of_m_eq_one w hw
  · have hn_pos : ∀ j, (0 : ℝ) < (n j : ℝ) := fun j => Nat.cast_pos.mpr (by have := hn j; omega)
    have hm_pos : ∀ j, (0 : ℝ) < (m j : ℝ) := fun j => Nat.cast_pos.mpr (by have := hm j; omega)
    constructor
    · intro ht
      have h_nonneg : ∀ j, 0 ≤ meanFraction (n j) (m j) := fun j => by
        have hlb := meanFraction_lower_bound (hn j) (hm j)
        have h1 : 0 ≤ 1 - 2 / (n j : ℝ) := by
          rw [sub_nonneg, div_le_one (hn_pos j)]
          exact_mod_cast hn j
        linarith [mul_nonneg (coefficient_nonneg (m j)) h1, show (0 : ℝ) ≤ 2 / (n j : ℝ) by positivity]
      have hn_top : Tendsto n atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro N
        have hε : (0 : ℝ) < 2 / ((N : ℝ) + 1) := by positivity
        obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp ht (2 / ((N : ℝ) + 1)) hε
        refine ⟨J, fun j hj => ?_⟩
        have hmf := hJ j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg j)] at hmf
        have hlb : 2 / (n j : ℝ) ≤ meanFraction (n j) (m j) := by
          have := meanFraction_lower_bound (hn j) (hm j)
          have h1 : 0 ≤ 1 - 2 / (n j : ℝ) := by
            rw [sub_nonneg, div_le_one (hn_pos j)]
            exact_mod_cast hn j
          linarith [mul_nonneg (coefficient_nonneg (m j)) h1]
        have hlt : 2 / (n j : ℝ) < 2 / ((N : ℝ) + 1) := lt_of_le_of_lt hlb hmf
        have hN_lt : (N : ℝ) + 1 < (n j : ℝ) := by
          rw [div_lt_div_iff₀ (hn_pos j) (by positivity)] at hlt
          linarith
        have hN_lt_nat : N + 1 < n j := by exact_mod_cast hN_lt
        omega
      have hm_top : Tendsto m atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro M
        have h_pi_pos : 0 < (Real.pi / 4) ^ 2 := by positivity
        let ε : ℝ := Real.sqrt ((Real.pi / 4) ^ 2 / (8 * ((M : ℝ) + 1)))
        have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
        obtain ⟨J1, hJ1⟩ := Metric.tendsto_atTop.mp ht ε hε
        obtain ⟨J2, hJ2⟩ := Filter.tendsto_atTop_atTop.mp hn_top 4
        refine ⟨max J1 J2, fun j hj => ?_⟩
        have hmf := hJ1 j (le_trans (le_max_left _ _) hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg j)] at hmf
        have hn4 : 4 ≤ n j := hJ2 j (le_trans (le_max_right _ _) hj)
        have hn4r : (4 : ℝ) ≤ n j := by exact_mod_cast hn4
        have h12 : (1 / 2 : ℝ) ≤ 1 - 2 / (n j : ℝ) := by
          have : 2 / (n j : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (hn_pos j) (by norm_num)]
            linarith
          linarith
        have hlb := meanFraction_lower_bound (hn j) (hm j)
        have hc_le : (1 / 2 : ℝ) * coefficient (m j) ≤ meanFraction (n j) (m j) := by
          have := mul_le_mul_of_nonneg_left h12 (coefficient_nonneg (m j))
          linarith [show (0 : ℝ) ≤ 2 / (n j : ℝ) by positivity]
        have hcoef_lt : coefficient (m j) < 2 * ε := by linarith
        have hsq_lt : coefficient (m j) ^ 2 < 4 * ε ^ 2 := by
          have hc0 := coefficient_nonneg (m j)
          nlinarith
        have hε2 : 4 * ε ^ 2 = (Real.pi / 4) ^ 2 / (2 * ((M : ℝ) + 1)) := by
          dsimp [ε]
          rw [Real.sq_sqrt (by positivity)]
          field_simp
          ring
        have hm_sq := coefficient_sq_ge (hm j)
        have hlt_m : (Real.pi / 4) ^ 2 / (2 * (m j : ℝ)) < (Real.pi / 4) ^ 2 / (2 * ((M : ℝ) + 1)) := by
          linarith
        have hM_lt : (M : ℝ) + 1 < (m j : ℝ) := by
          rw [div_lt_div_iff₀ (mul_pos two_pos (hm_pos j)) (by positivity)] at hlt_m
          nlinarith [h_pi_pos]
        have hM_lt_nat : M + 1 < m j := by exact_mod_cast hM_lt
        omega
      exact ⟨hn_top, hm_top⟩
    · rintro ⟨hn_top, hm_top⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_pi_pos : 0 < Real.pi ^ 2 := by positivity
      let δ : ℝ := ε ^ 4 / 32
      have hδ : 0 < δ := by positivity
      obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hn_top (Nat.ceil (6 / δ) + 1)
      obtain ⟨J2, hJ2⟩ := Filter.tendsto_atTop_atTop.mp hm_top (Nat.ceil (Real.pi ^ 2 / δ) + 1)
      refine ⟨max J1 J2, fun j hj => ?_⟩
      have hnj : Nat.ceil (6 / δ) + 1 ≤ n j := hJ1 j (le_trans (le_max_left _ _) hj)
      have hmj : Nat.ceil (Real.pi ^ 2 / δ) + 1 ≤ m j := hJ2 j (le_trans (le_max_right _ _) hj)
      have hn_lt : 6 / δ < (n j : ℝ) := by
        have h1 : 6 / δ ≤ (Nat.ceil (6 / δ) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (6 / δ) : ℝ) + 1 ≤ (n j : ℝ) := by exact_mod_cast hnj
        linarith
      have hm_lt : Real.pi ^ 2 / δ < (m j : ℝ) := by
        have h1 : Real.pi ^ 2 / δ ≤ (Nat.ceil (Real.pi ^ 2 / δ) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.pi ^ 2 / δ) : ℝ) + 1 ≤ (m j : ℝ) := by exact_mod_cast hmj
        linarith
      have hn_div : 6 / (n j : ℝ) < δ :=
        (div_lt_iff₀ (hn_pos j)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn_lt)
      have hm_div : Real.pi ^ 2 / (m j : ℝ) < δ :=
        (div_lt_iff₀ (hm_pos j)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hm_lt)
      have hpow4 : meanFraction (n j) (m j) ^ 4 < ε ^ 4 := by
        have hbd := meanFraction_pow_four_le (hn j) (hm j)
        have h32 : 16 * (δ + δ) = ε ^ 4 := by dsimp [δ]; ring
        linarith
      have hnonneg : 0 ≤ meanFraction (n j) (m j) := by
        have hlb := meanFraction_lower_bound (hn j) (hm j)
        have h1 : 0 ≤ 1 - 2 / (n j : ℝ) := by
          rw [sub_nonneg, div_le_one (hn_pos j)]
          exact_mod_cast hn j
        linarith [mul_nonneg (coefficient_nonneg (m j)) h1, show (0 : ℝ) ≤ 2 / (n j : ℝ) by positivity]
      have hlt_mf : meanFraction (n j) (m j) < ε :=
        lt_of_pow_lt_pow_left₀ 4 hε.le hpow4
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      exact hlt_mf

end

end OMA.P_mo_492230_c2

theorem OMA.solution : type_of% @OMA.S_mo_492230_c2.main :=
  OMA.P_mo_492230_c2.main_proof
