import OMAReductions.R_NLSCritical_NLS_apriori_R2_H2_R1_H3_R1_H2_R1

section H1Slice
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)
open ENNReal renaming ofReal → eR, ofReal_rpow_of_nonneg → eRp
open MeasureTheory renaming ofReal_integral_eq_lintegral_ofReal → eRi
open NLSCritical renaming LocalSchwartzSolution → LSS
namespace NLSCriticalH1Proof
section RealInterpolation
lemma p88 {α : Type*} [MeasurableSpace α]
  (μ : Measure α) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_m : AEMeasurable f μ)
  {r : ℝ} (hr : 0 < r) :
  ∫⁻ x, eR ((f x) ^ r) ∂μ =
   ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} * eR (r * t ^ (r - 1)) := by
 have hg_int : ∀ t > (0 : ℝ), IntervalIntegrable (fun s : ℝ => r * s ^ (r - 1)) volume 0 t := by
  intro t ht
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (r - 1)) volume 0 t :=
   intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact h1.const_mul r
 have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ r * t ^ (r - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg hr.le (rpow_nonneg (le_of_lt ht) _)
 have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (of_forall hf_nn) hf_m hg_int hg_nn
 convert hlc using 1
 refine lintegral_congr fun x => ?_
 congr 1
 rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
 rw [sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
 field_simp [hr.ne']
lemma p115 {r B : ℝ} (hr : 2 < r) (hB : 0 ≤ B) :
  ∫⁻ t in Ioi (0 : ℝ),
   (if t ≤ B then eR (t ^ (r - 3)) else 0) =
   eR (B ^ (r - 2) / (r - 2)) := by
 have hsub : ∀ t : ℝ, (if t ≤ B then eR (t ^ (r - 3)) else 0) =
   (Iic B).indicator (fun t => eR (t ^ (r - 3))) t := fun t => by
  simp [Set.indicator]
 simp_rw [hsub]
 rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
 have hinter : Iic B ∩ Ioi (0 : ℝ) = Ioc 0 B := Set.inter_comm _ _
 rw [hinter]
 have hint : IntervalIntegrable (fun t : ℝ => t ^ (r - 3)) volume 0 B :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)
 have hnn : ∀ t ∈ Ioc (0 : ℝ) B, 0 ≤ t ^ (r - 3) := fun t ht => rpow_nonneg ht.1.le _
 rw [← eRi hint.1
  (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
 congr 1
 rw [← intervalIntegral.integral_of_le hB, integral_rpow (Or.inl (by linarith))]
 have hrm : r - 3 + 1 = r - 2 := by ring
 rw [hrm, Real.zero_rpow (by linarith), sub_zero]
lemma p137 {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
  {T : (α → ℂ) → (α → ℂ)} {M r : ℝ} (hM : 0 < M) (hr : 2 < r)
  (hT_m : ∀ g : α → ℂ, AEStronglyMeasurable g μ → AEStronglyMeasurable (T g) μ)
  (hsub : ∀ f₁ f₂ : α → ℂ, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
   ∀ᵐ x ∂μ, ‖T (f₁ + f₂) x‖ ≤ ‖T f₁ x‖ + ‖T f₂ x‖)
  (h1 : ∀ g : α → ℂ, Integrable g μ → MemLp g 2 μ → ∀ᵐ x ∂μ, ‖T g x‖ ≤ M * ∫ y, ‖g y‖ ∂μ)
  (h2 : ∀ g : α → ℂ, MemLp g 2 μ →
   ∫⁻ x, eR (‖T g x‖ ^ 2) ∂μ ≤ ∫⁻ x, eR (‖g x‖ ^ 2) ∂μ)
  {f : α → ℂ} (hf_L2 : MemLp f 2 μ)
  (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) μ) :
  ∫⁻ x, eR (‖T f x‖ ^ r) ∂μ ≤
   eR (4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) *
    (∫ x, ‖f x‖ ^ (r / (r - 1)) ∂μ) ^ (r - 1)) := by
 have hf_m : AEStronglyMeasurable f μ := hf_L2.aestronglyMeasurable
 have hTf_m : AEStronglyMeasurable (T f) μ := hT_m f hf_m
 set r' : ℝ := r / (r - 1) with hr'_def
 have hr1 : 0 < r - 1 := by linarith
 have hr2 : 0 < r - 2 := by linarith
 have hr_pos : 0 < r := by linarith
 have hr'_gt1 : 1 < r' := by
  rw [hr'_def, one_lt_div hr1]; linarith
 have hr'_lt2 : r' < 2 := by
  rw [hr'_def, div_lt_iff₀ hr1]; linarith
 have hr'_sub1 : r' - 1 = 1 / (r - 1) := by
  rw [hr'_def]; field_simp [hr1.ne']; ring
 have h1_sub_r' : 1 - r' = -1 / (r - 1) := by
  rw [hr'_def]; field_simp [hr1.ne']; ring
 set A : ℝ := ∫ x, ‖f x‖ ^ r' ∂μ with hA_def
 have hA_nn : 0 ≤ A := integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
 by_cases hA0 : A = 0
 ·have hfn_ae : (fun x => ‖f x‖ ^ r') =ᵐ[μ] 0 :=
   (integral_eq_zero_iff_of_nonneg (fun x => rpow_nonneg (norm_nonneg _) _) hf_int).mp hA0
  have hf_ae0 : f =ᵐ[μ] 0 := by
   filter_upwards [hfn_ae] with x hx
   simp only [Pi.zero_apply] at hx ⊢
   by_contra hne
   have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hne
   exact (rpow_pos_of_pos hpos r').ne' hx
  have hf_int1 : Integrable f μ := (integrable_zero α ℂ μ).congr hf_ae0.symm
  have hT0 : ∀ᵐ x ∂μ, ‖T f x‖ = 0 := by
   filter_upwards [h1 f hf_int1 hf_L2] with x hx
   have hint0 : ∫ y, ‖f y‖ ∂μ = 0 := by
    rw [integral_congr_ae (hf_ae0.mono fun y hy => show ‖f y‖ = (0 : ℝ) by simp [hy])]
    exact integral_zero _ _
   rw [hint0, mul_zero] at hx
   exact le_antisymm hx (norm_nonneg _)
  have hzero : ∫⁻ x, eR (‖T f x‖ ^ r) ∂μ = 0 := by
   rw [lintegral_eq_zero_iff' (hTf_m.norm.aemeasurable.pow_const r |>.ennreal_ofReal)]
   filter_upwards [hT0] with x hx
   simp [hx, Real.zero_rpow hr_pos.ne']
  rw [hzero]; exact bot_le
 have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
 rw [p88 μ (fun x => norm_nonneg _) hTf_m.norm.aemeasurable hr_pos]
 let c : ℝ → ℝ := fun t => (2 * M * A / t) ^ (r - 1)
 have hc_pos : ∀ {t : ℝ}, 0 < t → 0 < c t := fun {t} ht =>
  rpow_pos_of_pos (by positivity) _
 have hc_pow : ∀ {t : ℝ}, 0 < t → (c t) ^ (1 - r') * A = t / (2 * M) := by
  intro t ht
  have hbase : 0 < 2 * M * A / t := by positivity
  dsimp only [c]
  rw [← rpow_mul hbase.le, h1_sub_r']
  have hexp : (r - 1) * (-1 / (r - 1)) = -1 := by field_simp [hr1.ne']
  rw [hexp, rpow_neg_one, inv_div]
  field_simp [hM.ne', hA_pos.ne', ht.ne']
 have hmeas_bound : ∀ t ∈ Ioi (0 : ℝ),
   μ {x | t < ‖T f x‖} ≤
    eR (4 / t ^ 2) *
     ∫⁻ x, (if ‖f x‖ ≤ c t then eR (‖f x‖ ^ 2) else 0) ∂μ := by
  intro t ht
  have ht_pos : 0 < t := ht
  have hct_pos : 0 < c t := hc_pos ht_pos
  let f0 := hf_m.mk f
  have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
  have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
  let S : Set α := {x | c t < ‖f0 x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf0_m.norm.measurable
  let f₁ : α → ℂ := fun x => if x ∈ S then f x else 0
  let f₂ : α → ℂ := fun x => if x ∈ S then 0 else f x
  have hf_split : f = f₁ + f₂ := by
   ext x; simp only [Pi.add_apply, f₁, f₂]; split_ifs <;> simp
  have hf₁_m : AEStronglyMeasurable f₁ μ := by
   refine (hf_m.indicator hS).congr ?_
   exact of_forall fun x => by simp [f₁, Set.indicator]
  have hf₂_m : AEStronglyMeasurable f₂ μ := by
   refine (hf_m.indicator hS.compl).congr ?_
   exact of_forall fun x => by simp [f₂, Set.indicator]
  have hf₁_dom : ∀ᵐ x ∂μ, ‖f₁ x‖ ≤ (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
   filter_upwards [hf0_ae] with x hx
   simp only [f₁, S, Set.mem_ofPred_eq, ← hx]
   split_ifs with hlt
   ·have h1le : 1 ≤ (‖f x‖ / c t) ^ (r' - 1) :=
     one_le_rpow (by rw [one_le_div hct_pos]; exact hlt.le) (by linarith)
    have hfx_pos : 0 < ‖f x‖ := hct_pos.trans hlt
    rw [div_rpow hfx_pos.le hct_pos.le, one_le_div (rpow_pos_of_pos hct_pos _)] at h1le
    have hmul := mul_le_mul_of_nonneg_left h1le (rpow_nonneg hct_pos.le (1 - r'))
    rw [← rpow_add hct_pos, show (1 - r') + (r' - 1) = 0 by ring, rpow_zero] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hfx_pos.le
    rw [mul_one] at hmul2
    calc ‖f x‖ ≤ ‖f x‖ * ((c t) ^ (1 - r') * ‖f x‖ ^ (r' - 1)) := hmul2
     _ = (c t) ^ (1 - r') * (‖f x‖ ^ (1 : ℝ) * ‖f x‖ ^ (r' - 1)) := by
       rw [rpow_one]; ring
     _ = (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
       rw [← rpow_add hfx_pos, show (1 : ℝ) + (r' - 1) = r' by ring]
   ·rw [norm_zero]; exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
  have hf₁_int : Integrable f₁ μ :=
   (hf_int.const_mul ((c t) ^ (1 - r'))).mono' hf₁_m hf₁_dom
  have hf₁_int_le : M * ∫ y, ‖f₁ y‖ ∂μ ≤ t / 2 := by
   have hint_le : ∫ y, ‖f₁ y‖ ∂μ ≤ (c t) ^ (1 - r') * A := by
    calc ∫ y, ‖f₁ y‖ ∂μ ≤ ∫ y, (c t) ^ (1 - r') * ‖f y‖ ^ r' ∂μ :=
       integral_mono_ae hf₁_int.norm (hf_int.const_mul _) hf₁_dom
     _ = (c t) ^ (1 - r') * A := integral_const_mul _ _
   calc M * ∫ y, ‖f₁ y‖ ∂μ ≤ M * ((c t) ^ (1 - r') * A) :=
      mul_le_mul_of_nonneg_left hint_le hM.le
    _ = M * (t / (2 * M)) := by rw [hc_pow ht_pos]
    _ = t / 2 := by field_simp [hM.ne']
  have hf₂_dom : ∀ᵐ x ∂μ, ‖f₂ x‖ ^ 2 ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' := by
   filter_upwards [hf0_ae] with x hx
   simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
   split_ifs with hlt
   ·rw [norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
   ·push Not at hlt
    by_cases hfx0 : ‖f x‖ = 0
    ·rw [hfx0, zero_pow (by norm_num), Real.zero_rpow (by linarith), mul_zero]
    ·have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
     have hpow : ‖f x‖ ^ (2 - r') ≤ (c t) ^ (2 - r') :=
      rpow_le_rpow hfx_pos.le hlt (by linarith)
     calc ‖f x‖ ^ 2 = ‖f x‖ ^ (2 : ℝ) := (rpow_natCast _ 2).symm
      _ = ‖f x‖ ^ (2 - r') * ‖f x‖ ^ r' := by
        rw [← rpow_add hfx_pos, show (2 - r') + r' = 2 by ring]
      _ ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' :=
        mul_le_mul_of_nonneg_right hpow (rpow_nonneg hfx_pos.le _)
  have hf₂_int : Integrable (fun x => ‖f₂ x‖ ^ 2) μ := by
   refine (hf_int.const_mul ((c t) ^ (2 - r'))).mono' ?_ ?_
   ·exact (hf₂_m.norm.pow 2)
   ·filter_upwards [hf₂_dom] with x hx
    rw [norm_of_nonneg (sq_nonneg _)]; exact hx
  have hf₁_L2 : MemLp f₁ 2 μ := by
   refine (hf_L2.indicator hS).ae_eq ?_
   exact of_forall fun x => by simp [f₁, Set.indicator]
  have hf₂_L2 : MemLp f₂ 2 μ := by
   refine (hf_L2.indicator hS.compl).ae_eq ?_
   exact of_forall fun x => by simp [f₂, Set.indicator]
  have hae_sub : ∀ᵐ x ∂μ, t < ‖T f x‖ → (t / 2) ^ 2 ≤ ‖T f₂ x‖ ^ 2 := by
   filter_upwards [hsub f₁ f₂ hf₁_L2 hf₂_L2, h1 f₁ hf₁_int hf₁_L2] with x htr hT1 hlt
   rw [← hf_split] at htr
   have hT1' : ‖T f₁ x‖ ≤ t / 2 := hT1.trans hf₁_int_le
   have hT2 : t / 2 ≤ ‖T f₂ x‖ := by linarith
   exact pow_le_pow_left₀ (by linarith) hT2 2
  have hμ_le : μ {x | t < ‖T f x‖} ≤ μ {x | eR ((t / 2) ^ 2) ≤ eR (‖T f₂ x‖ ^ 2)} := by
   apply measure_mono_ae
   filter_upwards [hae_sub] with x hx hlt
   exact ofReal_le_ofReal (hx hlt)
  have hmarkov : eR ((t / 2) ^ 2) *
    μ {x | eR ((t / 2) ^ 2) ≤ eR (‖T f₂ x‖ ^ 2)} ≤
    ∫⁻ x, eR (‖T f₂ x‖ ^ 2) ∂μ :=
   mul_meas_ge_le_lintegral₀ ((hT_m f₂ hf₂_m).norm.pow 2 |>.aemeasurable.ennreal_ofReal) _
  have h4t : eR (4 / t ^ 2) * eR ((t / 2) ^ 2) = 1 := by
   rw [← ENNReal.ofReal_mul (by positivity)]
   have h1 : (4 / t ^ 2) * (t / 2) ^ 2 = 1 := by field_simp [ht_pos.ne']; norm_num
   rw [h1, ENNReal.ofReal_one]
  have hstep1 : μ {x | t < ‖T f x‖} ≤
    eR (4 / t ^ 2) * ∫⁻ x, eR (‖f₂ x‖ ^ 2) ∂μ := by
   calc μ {x | t < ‖T f x‖}
     ≤ μ {x | eR ((t / 2) ^ 2) ≤ eR (‖T f₂ x‖ ^ 2)} := hμ_le
    _ = 1 * μ {x | eR ((t / 2) ^ 2) ≤ eR (‖T f₂ x‖ ^ 2)} := (one_mul _).symm
    _ = eR (4 / t ^ 2) * (eR ((t / 2) ^ 2) *
       μ {x | eR ((t / 2) ^ 2) ≤ eR (‖T f₂ x‖ ^ 2)}) := by
       rw [← mul_assoc, h4t]
    _ ≤ eR (4 / t ^ 2) * ∫⁻ x, eR (‖T f₂ x‖ ^ 2) ∂μ :=
       mul_le_mul' le_rfl hmarkov
    _ ≤ eR (4 / t ^ 2) * ∫⁻ x, eR (‖f₂ x‖ ^ 2) ∂μ :=
       mul_le_mul' le_rfl (h2 f₂ hf₂_L2)
  refine hstep1.trans (mul_le_mul' le_rfl (le_of_eq (lintegral_congr_ae ?_)))
  filter_upwards [hf0_ae] with x hx
  simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
  by_cases hle : ‖f x‖ ≤ c t
  ·rw [if_neg (not_lt.mpr hle), if_pos hle]
  ·rw [if_pos (lt_of_not_ge hle), if_neg hle, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
 let f0 := hf_m.mk f
 have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
 have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
 have h1_step : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * eR (r * t ^ (r - 1)) ≤
   ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
    (if ‖f0 x‖ ≤ c t then eR (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) ∂μ := by
  refine setLIntegral_mono_ae' measurableSet_Ioi (of_forall fun t ht => ?_)
  have ht_pos : 0 < t := ht
  have hm := hmeas_bound t ht
  have hmul : μ {x | t < ‖T f x‖} * eR (r * t ^ (r - 1)) ≤
    (eR (4 / t ^ 2) *
     ∫⁻ x, (if ‖f x‖ ≤ c t then eR (‖f x‖ ^ 2) else 0) ∂μ) *
    eR (r * t ^ (r - 1)) := by gcongr
  refine hmul.trans_eq ?_
  rw [mul_comm (eR (4 / t ^ 2)), mul_assoc,
   ← ENNReal.ofReal_mul (by positivity), mul_comm _ (eR _),
   ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf0_ae] with x hx
  rw [hx]
  split_ifs
  ·rw [← ENNReal.ofReal_mul (by positivity)]
   congr 1
   have hpow : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
    rw [← rpow_natCast t 2, ← rpow_sub ht_pos]
    congr 1; ring
   calc (4 / t ^ 2 * (r * t ^ (r - 1))) * ‖f0 x‖ ^ 2
     = 4 * r * (t ^ (r - 1) / t ^ 2) * ‖f0 x‖ ^ 2 := by ring
    _ = 4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2 := by rw [hpow]
  ·simp
 refine h1_step.trans ?_
 have hmeas_prod : Measurable (fun p : ℝ × α =>
   if ‖f0 p.2‖ ≤ c p.1 then eR (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2) else 0) := by
  have hc_m : Measurable c :=
   ((measurable_const.div measurable_id).pow_const (r - 1))
  have hset : MeasurableSet {p : ℝ × α | ‖f0 p.2‖ ≤ c p.1} :=
   measurableSet_le (hf0_m.norm.measurable.comp measurable_snd) (hc_m.comp measurable_fst)
  have hval : Measurable (fun p : ℝ × α =>
    eR (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2)) :=
   (((measurable_const.mul (measurable_fst.pow_const (r - 3))).mul
    ((hf0_m.norm.measurable.comp measurable_snd).pow_const 2))).ennreal_ofReal
  exact hval.ite hset measurable_const
 rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
 have hinner : ∀ x : α,
   ∫⁻ t in Ioi (0 : ℝ),
    (if ‖f0 x‖ ≤ c t then eR (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
   eR (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') := by
  intro x
  by_cases hx0 : ‖f0 x‖ = 0
  ·simp [hx0, Real.zero_rpow (show r' ≠ 0 by linarith)]
  have hx_pos : 0 < ‖f0 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  set B : ℝ := 2 * M * A * ‖f0 x‖ ^ (1 - r') with hB_def
  have hB_pos : 0 < B := by positivity
  have hiff : ∀ t ∈ Ioi (0 : ℝ), (‖f0 x‖ ≤ c t ↔ t ≤ B) := by
   intro t ht
   have ht_pos : 0 < t := ht
   dsimp only [c, B]
   constructor
   ·intro hle
    have h1 := rpow_le_rpow hx_pos.le hle (inv_nonneg.mpr hr1.le)
    rw [← rpow_mul (by positivity), mul_inv_cancel₀ hr1.ne', rpow_one] at h1
    rw [le_div_iff₀ ht_pos] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hx_pos.le (-1 / (r - 1)))
    rw [mul_right_comm, ← rpow_add hx_pos, show (r - 1)⁻¹ + -1 / (r - 1) = 0 by field_simp [hr1.ne']; ring,
     rpow_zero, one_mul] at h2
    simpa [h1_sub_r'] using h2
   ·intro hle
    have h1 : ‖f0 x‖ ^ (1 / (r - 1)) ≤ 2 * M * A / t := by
     rw [le_div_iff₀ ht_pos]
     have h2 := mul_le_mul_of_nonneg_right hle (rpow_nonneg hx_pos.le (1 / (r - 1)))
     rw [mul_assoc, ← rpow_add hx_pos, h1_sub_r',
      show -1 / (r - 1) + 1 / (r - 1) = 0 by ring, rpow_zero, mul_one] at h2
     linarith [mul_comm t (‖f0 x‖ ^ (1 / (r - 1)))]
    have h2 := rpow_le_rpow (rpow_nonneg hx_pos.le _) h1 hr1.le
    rw [← rpow_mul hx_pos.le, one_div_mul_cancel hr1.ne', rpow_one] at h2
    exact h2
  have hcongr : ∫⁻ t in Ioi (0 : ℝ),
    (if ‖f0 x‖ ≤ c t then eR (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
    eR (4 * r * ‖f0 x‖ ^ 2) *
     ∫⁻ t in Ioi (0 : ℝ), (if t ≤ B then eR (t ^ (r - 3)) else 0) := by
   rw [← lintegral_const_mul' _ _ ofReal_ne_top]
   refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   simp only [hiff t ht]
   by_cases hle : t ≤ B
   ·rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
   ·rw [if_neg hle, if_neg hle, mul_zero]
  rw [hcongr, p115 hr hB_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hB_def, mul_rpow (by positivity) (rpow_nonneg hx_pos.le _), ← rpow_mul hx_pos.le]
  have hexp : 2 + (1 - r') * (r - 2) = r' := by
   rw [hr'_def]; field_simp [hr1.ne']; ring
  calc 4 * r * ‖f0 x‖ ^ 2 * ((2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ ((1 - r') * (r - 2)) / (r - 2))
    = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) *
     (‖f0 x‖ ^ 2 * ‖f0 x‖ ^ ((1 - r') * (r - 2))) := by ring
   _ = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r' := by
     rw [← rpow_natCast ‖f0 x‖ 2, ← rpow_add hx_pos, show ((2 : ℕ) : ℝ) + (1 - r') * (r - 2) = r' by
      norm_num; exact hexp]
 simp_rw [hinner]
 have hconst_out : ∫⁻ x, eR (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') ∂μ =
   eR (4 * r / (r - 2) * (2 * M * A) ^ (r - 2)) *
    ∫⁻ x, eR (‖f x‖ ^ r') ∂μ := by
  rw [← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf0_ae] with x hx
  rw [hx, ← ENNReal.ofReal_mul (by positivity)]
 rw [hconst_out, ← eRi hf_int
  (of_forall fun x => rpow_nonneg (norm_nonneg _) _),
  ← hA_def, ← ENNReal.ofReal_mul (by positivity)]
 refine le_of_eq (congrArg eR ?_)
 rw [mul_rpow (by positivity) hA_pos.le, mul_rpow (by norm_num) hM.le]
 have hApow : A ^ (r - 2) * A = A ^ (r - 1) := by
  calc A ^ (r - 2) * A = A ^ (r - 2) * A ^ (1 : ℝ) := by rw [rpow_one]
   _ = A ^ ((r - 2) + 1) := (rpow_add hA_pos _ _).symm
   _ = A ^ (r - 1) := by congr 1; ring
 calc 4 * r / (r - 2) * (2 ^ (r - 2) * M ^ (r - 2) * A ^ (r - 2)) * A
   = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * (A ^ (r - 2) * A) := by ring
  _ = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * A ^ (r - 1) := by rw [hApow]
end RealInterpolation
section HardyLittlewoodSobolev1D
noncomputable def p14 (α : ℝ) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
 ∫⁻ s, eR (|t - s| ^ (-α)) * g s
lemma p119 (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
  Measurable (p14 α g) := by
 unfold p14
 have h1 : Measurable (fun p : ℝ × ℝ => eR (|p.1 - p.2| ^ (-α)) * g p.2) :=
  ((((measurable_fst.sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
   (hg.comp measurable_snd))
 exact h1.lintegral_prod_right'
lemma p99 {α R : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
  ∫⁻ u : ℝ, (if |u| ≤ R then eR (|u| ^ (-α)) else 0) =
   eR (2 / (1 - α) * R ^ (1 - α)) := by
 have hsub : ∀ u : ℝ, (if |u| ≤ R then eR (|u| ^ (-α)) else 0) =
   (Icc (-R) R).indicator (fun u => eR (|u| ^ (-α))) u := fun u => by
  simp [Set.indicator, abs_le]
 simp_rw [hsub]
 rw [lintegral_indicator measurableSet_Icc]
 have hsplit : ∫⁻ u in Icc (-R) R, eR (|u| ^ (-α)) =
   (∫⁻ u in Ioc (-R) 0, eR (|u| ^ (-α))) +
   (∫⁻ u in Ioc 0 R, eR (|u| ^ (-α))) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
   ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
   Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR.le) hR.le]
 rw [hsplit]
 have hpos_int : ∫⁻ u in Ioc (0 : ℝ) R, eR (|u| ^ (-α)) =
   eR (R ^ (1 - α) / (1 - α)) := by
  have hcongr : ∫⁻ u in Ioc (0 : ℝ) R, eR (|u| ^ (-α)) =
    ∫⁻ u in Ioc (0 : ℝ) R, eR (u ^ (-α)) :=
   setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_pos hu.1]
  rw [hcongr]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 R :=
   intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← eRi hint.1
   (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => rpow_nonneg hu.1.le _)]
  congr 1
  rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
  rw [show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
 have hneg_int : ∫⁻ u in Ioc (-R) 0, eR (|u| ^ (-α)) =
   ∫⁻ u in Ioc (0 : ℝ) R, eR (|u| ^ (-α)) := by
  have h1 : ∫⁻ u in Ioc (-R) 0, eR (|u| ^ (-α)) =
    ∫⁻ u in Ioo (-R) 0, eR (|u| ^ (-α)) := by
   rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
  have h2 : ∫⁻ u in Ioc (0 : ℝ) R, eR (|u| ^ (-α)) =
    ∫⁻ u in Ioo (0 : ℝ) R, eR (|u| ^ (-α)) := by
   rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
  rw [h1, h2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
   ← lintegral_neg_eq_self]
  refine lintegral_congr fun u => ?_
  simp only [Set.indicator, Set.mem_Ioo, abs_neg]
  by_cases h : 0 < u ∧ u < R
  ·rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
  ·have h' : ¬(-R < -u ∧ -u < 0) := fun ⟨ha, hb⟩ => h ⟨by linarith, by linarith⟩
   rw [if_neg h', if_neg h]
 rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
 congr 1; ring
lemma p153 {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) :
  ∫⁻ u : ℝ, (if R < |u| then eR (|u| ^ (-β)) else 0) =
   eR (2 / (β - 1) * R ^ (1 - β)) := by
 have hsub : ∀ u : ℝ, (if R < |u| then eR (|u| ^ (-β)) else 0) =
   (Iio (-R) ∪ Ioi R).indicator (fun u => eR (|u| ^ (-β))) u := fun u => by
  simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
  by_cases h : R < u ∨ R < -u
  ·have h' : u < -R ∨ R < u := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
   rw [if_pos h, if_pos h']
  ·have h' : ¬(u < -R ∨ R < u) := by
    rintro (h1 | h2)
    ·exact h (Or.inr (by linarith))
    ·exact h (Or.inl h2)
   rw [if_neg h, if_neg h']
 simp_rw [hsub]
 rw [lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi),
  lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun u hu1 hu2 => by
   simp only [Set.mem_Iio, Set.mem_Ioi] at hu1 hu2; linarith)]
 have hpos : ∫⁻ u in Ioi R, eR (|u| ^ (-β)) =
   eR (R ^ (1 - β) / (β - 1)) := by
  have hcongr : ∫⁻ u in Ioi R, eR (|u| ^ (-β)) =
    ∫⁻ u in Ioi R, eR (u ^ (-β)) :=
   setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (hR.trans hu)]
  rw [hcongr]
  have hint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Ioi R) volume :=
   integrableOn_Ioi_rpow_of_lt (by linarith) hR
  rw [← eRi hint
   (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => rpow_nonneg (hR.trans hu).le _)]
  congr 1
  rw [integral_Ioi_rpow_of_lt (by linarith) hR]
  rw [show -β + 1 = 1 - β by ring]
  field_simp [show β - 1 ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]
  ring
 have hneg : ∫⁻ u in Iio (-R), eR (|u| ^ (-β)) =
   ∫⁻ u in Ioi R, eR (|u| ^ (-β)) := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
   ← lintegral_neg_eq_self]
  refine lintegral_congr fun u => ?_
  simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, abs_neg]
  by_cases h : R < u
  ·rw [if_pos (by linarith), if_pos h]
  ·rw [if_neg (by linarith), if_neg h]
 rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
 congr 1; ring
lemma p110 {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g)
  {p : ℝ} (hp : 1 ≤ p) :
  ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p ≤ (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
 by_cases hp1 : p = 1
 ·subst hp1
  simp only [ENNReal.rpow_one]
  have hm : Measurable (fun p : ℝ × ℝ => K (p.1 - p.2) * g p.2) :=
   (hK.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * g s = (∫⁻ u, K u) * g s := fun s => by
   have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
   rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
  simp_rw [hshift]
  rw [lintegral_const_mul _ hg]
 have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
 set p' : ℝ := p / (p - 1)
 have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
  dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
 have hpoint : ∀ t : ℝ,
   (∫⁻ s, K (t - s) * g s) ^ p ≤
    (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := by
  intro t
  have hsplit : ∀ s : ℝ, K (t - s) * g s =
    (K (t - s) ^ (1 / p')) * (K (t - s) ^ (1 / p) * g s) := fun s => by
   rw [← mul_assoc]
   congr 1
   have hp'_pos : 0 < p' := hp_conj.symm.pos
   have hadd : K (t - s) ^ (1 / p' + 1 / p) = K (t - s) ^ (1 / p') * K (t - s) ^ (1 / p) :=
    ENNReal.rpow_add_of_nonneg (x := K (t - s)) (1 / p') (1 / p) (by positivity) (by positivity)
   rw [← hadd, show 1 / p' + 1 / p = 1 by
     rw [add_comm, one_div, one_div]; exact hp_conj.inv_add_inv_eq_one,
    ENNReal.rpow_one]
  simp_rw [hsplit]
  have hm1 : AEMeasurable (fun s => K (t - s) ^ (1 / p')) volume :=
   ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
  have hm2 : AEMeasurable (fun s => K (t - s) ^ (1 / p) * g s) volume :=
   (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hg).aemeasurable
  have hH := lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm hm1 hm2
  have hH' := ENNReal.rpow_le_rpow hH (by linarith : 0 ≤ p)
  rw [mul_rpow_of_nonneg _ _ (by linarith)] at hH'
  have h1 : ((∫⁻ s, (K (t - s) ^ (1 / p')) ^ p') ^ (1 / p')) ^ p =
    (∫⁻ u, K u) ^ (p - 1) := by
   have hp'_pos : 0 < p' := hp_conj.symm.pos
   have hp'_ne : p' ≠ 0 := hp'_pos.ne'
   have hpow : ∀ s, (K (t - s) ^ (1 / p')) ^ p' = K (t - s) := fun s => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_ne, ENNReal.rpow_one]
   simp_rw [hpow]
   rw [lintegral_sub_left_eq_self K t, ← ENNReal.rpow_mul]
   congr 1
   dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
  have h2 : ((∫⁻ s, (K (t - s) ^ (1 / p) * g s) ^ p) ^ (1 / p)) ^ p =
    ∫⁻ s, K (t - s) * (g s) ^ p := by
   rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
   refine lintegral_congr fun s => ?_
   rw [mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  rw [h1, h2] at hH'
  exact hH'
 calc ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p
   ≤ ∫⁻ t, (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := lintegral_mono hpoint
  _ = (∫⁻ u, K u) ^ (p - 1) * ∫⁻ t, ∫⁻ s, K (t - s) * (g s) ^ p := by
    rw [lintegral_const_mul _]
    exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
     ((hg.pow_const p).comp measurable_snd)).lintegral_prod_right'
  _ = (∫⁻ u, K u) ^ (p - 1) * ((∫⁻ u, K u) * ∫⁻ s, (g s) ^ p) := by
    congr 1
    have hm : Measurable (fun q : ℝ × ℝ => K (q.1 - q.2) * (g q.2) ^ p) :=
     (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.pow_const p).comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * (g s) ^ p = (∫⁻ u, K u) * (g s) ^ p := fun s => by
     have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
     rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
    simp_rw [hshift]
    rw [lintegral_const_mul _ (hg.pow_const p)]
  _ = (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
    rw [← mul_assoc]
    congr 1
    have hadd : (∫⁻ u, K u) ^ ((p - 1) + 1) = (∫⁻ u, K u) ^ (p - 1) * (∫⁻ u, K u) ^ (1 : ℝ) :=
     ENNReal.rpow_add_of_nonneg (x := ∫⁻ u, K u) (p - 1) 1 (by linarith) zero_le_one
    rw [show (∫⁻ u, K u) ^ p = (∫⁻ u, K u) ^ ((p - 1) + 1) by rw [sub_add_cancel],
     hadd, ENNReal.rpow_one]
lemma p175 {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
  {M : ℝ} (hM : 0 < M) (hg1 : ∫⁻ s, g s ≤ eR M) {lam : ℝ} (hlam : 0 < lam) :
  volume {t : ℝ | eR lam < p14 (2 / q) g t} ≤
   eR (4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2)) := by
 set α : ℝ := 2 / q with hα_def
 have hα0 : 0 < α := by positivity
 have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
 set R : ℝ := (2 * M / lam) ^ (q / 2) with hR_def
 have hR_pos : 0 < R := by positivity
 let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then eR (|u| ^ (-α)) else 0
 let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then eR (|u| ^ (-α)) else 0
 have hK₁_m : Measurable K₁ :=
  (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
   (measurableSet_le measurable_id.abs measurable_const) measurable_const
 have hsplit : ∀ t : ℝ, p14 α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
  intro t
  have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
   (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
  rw [p14, ← lintegral_add_left hm1]
  refine lintegral_congr fun s => ?_
  simp only [K₁, K₂]
  by_cases hle : |t - s| ≤ R
  ·rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
  ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
 have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ eR (lam / 2) := by
  intro t
  have hK₂_le : ∀ s, K₂ (t - s) ≤ eR (R ^ (-α)) := fun s => by
   simp only [K₂]
   split_ifs with hgt
   ·exact ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
   ·exact bot_le
  calc ∫⁻ s, K₂ (t - s) * g s
    ≤ ∫⁻ s, eR (R ^ (-α)) * g s := lintegral_mono fun s => mul_le_mul' (hK₂_le s) le_rfl
   _ = eR (R ^ (-α)) * ∫⁻ s, g s := lintegral_const_mul _ hg
   _ ≤ eR (R ^ (-α)) * eR M := mul_le_mul' le_rfl hg1
   _ = eR (R ^ (-α) * M) := (ENNReal.ofReal_mul (by positivity)).symm
   _ = eR (lam / 2) := by
     congr 1
     rw [hR_def, ← rpow_mul (by positivity), hα_def]
     have hexp : q / 2 * -(2 / q) = -1 := by field_simp [show q ≠ 0 by linarith]
     rw [hexp, rpow_neg_one, inv_div]
     field_simp [hM.ne', hlam.ne']
 have hsub_set : {t : ℝ | eR lam < p14 α g t} ⊆
   {t : ℝ | eR (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [hsplit t] at ht
  by_contra hlt
  push Not at hlt
  have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
    eR (lam / 2) + eR (lam / 2) := add_le_add hlt.le (houter t)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
  exact not_le.mpr ht hsum
 have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
  ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
 have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable (eR (lam / 2))
 have hyoung := p110 hK₁_m hg le_rfl
 simp only [ENNReal.rpow_one] at hyoung
 have hK₁_int : ∫⁻ u, K₁ u = eR (2 / (1 - α) * R ^ (1 - α)) :=
  p99 hα0 hα1 hR_pos
 have hinv : eR (2 / lam) * eR (lam / 2) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
  rw [h1, ENNReal.ofReal_one]
 calc volume {t : ℝ | eR lam < p14 α g t}
   ≤ volume {t : ℝ | eR (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
  _ = eR (2 / lam) * (eR (lam / 2) *
     volume {t : ℝ | eR (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
     rw [← mul_assoc, hinv, one_mul]
  _ ≤ eR (2 / lam) * ∫⁻ t, ∫⁻ s, K₁ (t - s) * g s := mul_le_mul' le_rfl hmarkov
  _ ≤ eR (2 / lam) * ((∫⁻ u, K₁ u) * ∫⁻ s, g s) := mul_le_mul' le_rfl hyoung
  _ ≤ eR (2 / lam) * (eR (2 / (1 - α) * R ^ (1 - α)) * eR M) := by
     rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
  _ = eR (4 * 2 ^ (q / 2 - 1) / (1 - α) * (M / lam) ^ (q / 2)) := by
     rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
     congr 1
     rw [hR_def, ← rpow_mul (by positivity), hα_def]
     have hexp : q / 2 * (1 - 2 / q) = q / 2 - 1 := by field_simp [show q ≠ 0 by linarith]
     rw [hexp, mul_div_assoc, mul_rpow (by norm_num) (by positivity)]
     have hpow : (M / lam) ^ (q / 2 - 1) * (M / lam) = (M / lam) ^ (q / 2) := by
      calc (M / lam) ^ (q / 2 - 1) * (M / lam)
        = (M / lam) ^ (q / 2 - 1) * (M / lam) ^ (1 : ℝ) := by rw [rpow_one]
       _ = (M / lam) ^ (q / 2) := by rw [← rpow_add (by positivity), sub_add_cancel]
     calc 2 / lam * (2 / (1 - 2 / q) * (2 ^ (q / 2 - 1) * (M / lam) ^ (q / 2 - 1)) * M)
       = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * ((M / lam) ^ (q / 2 - 1) * (M / lam)) := by ring
      _ = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2) := by rw [hpow]
lemma p71 {α : Type*} [MeasurableSpace α]
  (μ : Measure α) [SigmaFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 0 < q) :
  ∫⁻ x, (F x) ^ q ∂μ =
   ∫⁻ lam in Ioi (0 : ℝ), μ {x | eR lam < F x} *
    eR (q * lam ^ (q - 1)) := by
 have hpoint : ∀ y : ℝ≥0∞,
   y ^ q = ∫⁻ lam in Ioi (0 : ℝ),
    (if eR lam < y then eR (q * lam ^ (q - 1)) else 0) := by
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  ·rw [top_rpow_of_pos hq]
   have hall : ∀ lam ∈ Ioi (0 : ℝ),
     (if eR lam < (⊤ : ℝ≥0∞) then eR (q * lam ^ (q - 1)) else 0) =
     eR (q * lam ^ (q - 1)) := fun lam _ => if_pos ofReal_lt_top
   rw [setLIntegral_congr_fun measurableSet_Ioi hall]
   symm; rw [eq_top_iff]
   refine le_of_forall_lt fun c hc => ?_
   rcases lt_or_ge c ⊤ with hc_top | _
   ·set B : ℝ := (c.toReal + 1) ^ (1 / q) + 1
    have hB_pos : 0 < B := by positivity
    have hle : ∫⁻ lam in Ioc (0 : ℝ) B, eR (q * lam ^ (q - 1)) ≤
      ∫⁻ lam in Ioi (0 : ℝ), eR (q * lam ^ (q - 1)) :=
     lintegral_mono_set Ioc_subset_Ioi_self
    have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 B :=
     (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
    have hval : ∫⁻ lam in Ioc (0 : ℝ) B, eR (q * lam ^ (q - 1)) =
      eR (B ^ q) := by
     rw [← eRi hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
       mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
     congr 1
     rw [← intervalIntegral.integral_of_le hB_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
     field_simp [hq.ne']
    have hlt : c < eR (B ^ q) := by
     rw [← ofReal_toReal hc_top.ne]
     apply ofReal_lt_ofReal_iff (rpow_pos_of_pos hB_pos q) |>.mpr
     have h1 : (c.toReal + 1) ^ (1 / q) < B := by dsimp [B]; linarith
     have h2 : c.toReal + 1 < B ^ q := by
      calc
       c.toReal + 1 = ((c.toReal + 1) ^ (1 / q)) ^ q := by
         rw [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one]
       _ < B ^ q := rpow_lt_rpow (by positivity) h1 hq
     linarith
    exact hlt.trans_le (hval ▸ hle)
   ·exact False.elim (not_lt.mpr (le_refl ⊤) (lt_of_le_of_lt (by assumption) hc))
  ·set a : ℝ := y.toReal
   have ha_nn : 0 ≤ a := toReal_nonneg
   have hy_eq : y = eR a := (ofReal_toReal hy_top).symm
   rw [hy_eq, eRp ha_nn hq.le]
   have hsub : ∀ lam ∈ Ioi (0 : ℝ),
     (if eR lam < eR a then eR (q * lam ^ (q - 1)) else 0) =
     (Iio a).indicator (fun lam => eR (q * lam ^ (q - 1))) lam := fun lam hlam => by
    simp only [Set.indicator, Set.mem_Iio]
    have hiff : eR lam < eR a ↔ lam < a := by
     constructor
     ·intro h
      by_contra hge
      push Not at hge
      exact not_le.mpr h (ofReal_le_ofReal hge)
     ·intro h
      exact (ofReal_lt_ofReal_iff (lt_trans hlam h)).mpr h
    simp only [hiff]
   rw [setLIntegral_congr_fun measurableSet_Ioi hsub,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
   have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := Set.inter_comm _ _
   rw [hinter, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
   have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
   rw [← eRi hint.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
     mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
   congr 1
   rw [← intervalIntegral.integral_of_le ha_nn, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
   field_simp [hq.ne']
 have hmeas_prod : Measurable (fun p : α × ℝ =>
   if eR p.2 < F p.1 then eR (q * p.2 ^ (q - 1)) else 0) := by
  have hset : MeasurableSet {p : α × ℝ | eR p.2 < F p.1} :=
   measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
  have hval : Measurable (fun p : α × ℝ => eR (q * p.2 ^ (q - 1))) :=
   ((measurable_const.mul (measurable_snd.pow_const (q - 1))).ennreal_ofReal)
  exact hval.ite hset measurable_const
 calc ∫⁻ x, (F x) ^ q ∂μ
   = ∫⁻ x, (∫⁻ lam in Ioi (0 : ℝ),
     if eR lam < F x then eR (q * lam ^ (q - 1)) else 0) ∂μ :=
     lintegral_congr fun x => hpoint (F x)
  _ = ∫⁻ lam in Ioi (0 : ℝ), (∫⁻ x,
     (if eR lam < F x then eR (q * lam ^ (q - 1)) else 0) ∂μ) :=
     lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_prod.aemeasurable
  _ = ∫⁻ lam in Ioi (0 : ℝ), μ {x | eR lam < F x} *
     eR (q * lam ^ (q - 1)) := by
     refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ => ?_
     have hmset : MeasurableSet {x : α | eR lam < F x} :=
      measurableSet_lt measurable_const hF
     have hind : ∀ x : α,
       (if eR lam < F x then eR (q * lam ^ (q - 1)) else 0) =
       {x : α | eR lam < F x}.indicator
        (fun _ => eR (q * lam ^ (q - 1))) x := fun x => by
      simp [Set.indicator]
     simp_rw [hind]
     rw [lintegral_indicator hmset, setLIntegral_const, mul_comm]
lemma p180 {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
  {M : ℝ} (hM : 0 < M)
  (hgp : ∫⁻ s, (g s) ^ (2 * q / (2 * q - 3)) ≤ eR M)
  {lam : ℝ} (hlam : 0 < lam) :
  volume {t : ℝ | eR lam < p14 (2 / q) g t} ≤
   eR ((2 / (1 - 2 / q)) ^ (2 * q / (2 * q - 3)) *
    6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
    M ^ (2 * q - 3) / lam ^ (2 * q)) := by
 set α : ℝ := 2 / q with hα_def
 set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
 set p₁' : ℝ := 2 * q / 3 with hp₁'_def
 have h2q3 : 0 < 2 * q - 3 := by linarith
 have hα0 : 0 < α := by positivity
 have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
 have hp₁_gt1 : 1 < p₁ := by rw [hp₁_def, one_lt_div h2q3]; linarith
 have hp₁_conj : p₁.HolderConjugate p₁' := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
  rw [hp₁_def, hp₁'_def]; field_simp [h2q3.ne', show q ≠ 0 by linarith]; ring⟩
 set N : ℝ := M ^ (1 / p₁) with hN_def
 have hN_pos : 0 < N := by positivity
 set R : ℝ := 6 ^ 3 * (2 * N / lam) ^ (2 * q) with hR_def
 have hR_pos : 0 < R := by positivity
 let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then eR (|u| ^ (-α)) else 0
 let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then eR (|u| ^ (-α)) else 0
 have hK₁_m : Measurable K₁ :=
  (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
   (measurableSet_le measurable_id.abs measurable_const) measurable_const
 have hK₂_m : Measurable K₂ :=
  (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
   (measurableSet_lt measurable_const measurable_id.abs) measurable_const
 have hsplit : ∀ t : ℝ, p14 α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
  intro t
  have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
   (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
  rw [p14, ← lintegral_add_left hm1]
  refine lintegral_congr fun s => ?_
  simp only [K₁, K₂]
  by_cases hle : |t - s| ≤ R
  ·rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
  ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
 have hK₂_norm : ∫⁻ u, (K₂ u) ^ p₁' = eR (6 * R ^ (-1 / 3 : ℝ)) := by
  have hrew : ∀ u : ℝ, (K₂ u) ^ p₁' =
    if R < |u| then eR (|u| ^ (-(4 / 3 : ℝ))) else 0 := fun u => by
   simp only [K₂]
   split_ifs with hgt
   ·rw [eRp (rpow_nonneg (abs_nonneg _) _) (by positivity),
     ← rpow_mul (abs_nonneg _), hα_def, hp₁'_def]
    congr 2
    field_simp [show q ≠ 0 by linarith]; ring
   ·rw [zero_rpow_of_pos (by positivity)]
  simp_rw [hrew]
  rw [p153 (by norm_num : (1 : ℝ) < 4 / 3) hR_pos]
  congr 1; norm_num
 have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ eR (lam / 2) := by
  intro t
  have hmK₂ : Measurable (fun s : ℝ => K₂ (t - s)) :=
   hK₂_m.comp (measurable_const.sub measurable_id)
  have hH := lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm hmK₂.aemeasurable hg.aemeasurable
  have hshift : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' :=
   lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') t
  rw [hshift, hK₂_norm] at hH
  calc ∫⁻ s, K₂ (t - s) * g s
    ≤ (eR (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) := hH
   _ ≤ (eR (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (eR M) ^ (1 / p₁) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgp (by positivity))
   _ = eR ((6 * R ^ (-1 / 3 : ℝ)) ^ (1 / p₁') * N) := by
      rw [eRp (by positivity) (by positivity),
       eRp hM.le (by positivity),
       ← ENNReal.ofReal_mul (by positivity), hN_def]
   _ = eR (lam / 2) := by
      congr 1
      have hinner : 6 * R ^ (-1 / 3 : ℝ) = (2 * N / lam) ^ (-(2 * q / 3)) := by
       rw [hR_def, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
       have h6 : (6 : ℝ) * ((6 : ℝ) ^ 3) ^ (-1 / 3 : ℝ) = 1 := by
        rw [← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num)]
        norm_num
       rw [← mul_assoc, h6, one_mul]
       congr 1; ring
      rw [hinner, ← rpow_mul (by positivity)]
      have hexp2 : -(2 * q / 3) * (1 / p₁') = -1 := by
       rw [hp₁'_def]; field_simp [show q ≠ 0 by linarith]
      rw [hexp2, rpow_neg_one, inv_div]
      field_simp [hN_pos.ne', hlam.ne']
 have hsub_set : {t : ℝ | eR lam < p14 α g t} ⊆
   {t : ℝ | eR ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [hsplit t] at ht
  have hge : eR (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s := by
   by_contra hlt
   push Not at hlt
   have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
     eR (lam / 2) + eR (lam / 2) := add_le_add hlt.le (houter t)
   rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
   exact not_le.mpr ht hsum
  rw [← eRp (by positivity) (by positivity)]
  exact ENNReal.rpow_le_rpow hge (by positivity)
 have hm_conv : Measurable (fun t => (∫⁻ s, K₁ (t - s) * g s) ^ p₁) :=
  (((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul
   (hg.comp measurable_snd)).lintegral_prod_right').pow_const p₁
 have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable
  (eR ((lam / 2) ^ p₁))
 have hyoung := p110 hK₁_m hg hp₁_gt1.le
 have hK₁_int : ∫⁻ u, K₁ u = eR (2 / (1 - α) * R ^ (1 - α)) :=
  p99 hα0 hα1 hR_pos
 have hinv : eR ((2 / lam) ^ p₁) * eR ((lam / 2) ^ p₁) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity)]
  have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
  rw [h1, one_rpow, ENNReal.ofReal_one]
 calc volume {t : ℝ | eR lam < p14 α g t}
   ≤ volume {t : ℝ | eR ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} :=
     measure_mono hsub_set
  _ = eR ((2 / lam) ^ p₁) * (eR ((lam / 2) ^ p₁) *
     volume {t : ℝ | eR ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁}) := by
     rw [← mul_assoc, hinv, one_mul]
  _ ≤ eR ((2 / lam) ^ p₁) * ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ :=
     mul_le_mul' le_rfl hmarkov
  _ ≤ eR ((2 / lam) ^ p₁) * ((∫⁻ u, K₁ u) ^ p₁ * ∫⁻ s, (g s) ^ p₁) :=
     mul_le_mul' le_rfl hyoung
  _ ≤ eR ((2 / lam) ^ p₁) *
     ((eR (2 / (1 - α) * R ^ (1 - α))) ^ p₁ * eR M) := by
     rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hgp)
  _ = eR ((2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
     2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by
     rw [eRp (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
     congr 1
     have h1a : 1 - α = (q - 2) / q := by rw [hα_def]; field_simp [show q ≠ 0 by linarith]
     have h2a_p1 : (1 - α) * p₁ = (2 * q - 4) / (2 * q - 3) := by
      rw [h1a, hp₁_def]; field_simp [show q ≠ 0 by linarith, h2q3.ne']; ring
     have hsum_exp : p₁ + 2 * q * ((1 - α) * p₁) = 2 * q := by
      rw [h2a_p1, hp₁_def]; field_simp [h2q3.ne']; ring
     have hR_pow : (R ^ (1 - α)) ^ p₁ =
       6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
       (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by
      rw [← rpow_mul hR_pos.le, hR_def, mul_rpow (by positivity) (by positivity),
       ← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num), ← rpow_mul (by positivity),
       h2a_p1]
      congr 2; ring
     rw [mul_rpow (by positivity) (by positivity), hR_pow, hα_def]
     have hM_eq : M = N ^ p₁ := by
      rw [hN_def, ← rpow_mul hM.le, one_div_mul_cancel (by positivity), rpow_one]
     have hN_pow : N ^ (2 * q) = M ^ (2 * q - 3) := by
      rw [hN_def, ← rpow_mul hM.le, hp₁_def]
      congr 1; field_simp [show q ≠ 0 by linarith, h2q3.ne']
     have hcomb : (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M =
       2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by
      have h1 : (2 / lam) ^ p₁ * M = (2 * N / lam) ^ p₁ := by
       rw [hM_eq, mul_div_right_comm, mul_rpow (by positivity) hN_pos.le]
      calc (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M
        = ((2 / lam) ^ p₁ * M) * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by ring
       _ = (2 * N / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by rw [h1]
       _ = (2 * N / lam) ^ (p₁ + 2 * q * ((1 - α) * p₁)) := (rpow_add (by positivity) _ _).symm
       _ = (2 * N / lam) ^ (2 * q) := by rw [hsum_exp]
       _ = 2 ^ (2 * q) * N ^ (2 * q) / lam ^ (2 * q) := by
         rw [div_rpow (by positivity) hlam.le, mul_rpow (by norm_num) hN_pos.le]
       _ = 2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by rw [hN_pow]
     have hα_back : 1 - 2 / q = 1 - α := rfl
     calc (2 / lam) ^ p₁ * ((2 / (1 - 2 / q)) ^ p₁ *
        (6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
         (2 * N / lam) ^ (2 * q * ((1 - α) * p₁))) * M)
       = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
        ((2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M) := by ring
      _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
        (2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by rw [hcomb]
      _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
        2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by ring
lemma p184 {q : ℝ} (hq : 2 < q) :
  ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
   Integrable (fun s => (g s) ^ (q / (q - 1))) volume →
   ∫⁻ t, (p14 (2 / q) (fun s => eR (g s)) t) ^ q ≤
    eR (C * (∫ s, (g s) ^ (q / (q - 1))) ^ (q - 1)) := by
 set α : ℝ := 2 / q with hα_def
 set p : ℝ := q / (q - 1) with hp_def
 set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
 have hq1 : 0 < q - 1 := by linarith
 have hq2 : 0 < q - 2 := by linarith
 have h2q3 : 0 < 2 * q - 3 := by linarith
 have hq_pos : 0 < q := by linarith
 have hα0 : 0 < α := by positivity
 have hα1 : α < 1 := by rw [hα_def, div_lt_one hq_pos]; linarith
 have hp_gt1 : 1 < p := by rw [hp_def, one_lt_div hq1]; linarith
 have hp1_gt_p : p < p₁ := by
  rw [hp_def, hp₁_def, div_lt_div_iff₀ hq1 h2q3]; nlinarith
 set K1 : ℝ := 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * 2 ^ (q / 2)
 set K2 : ℝ := (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) * 2 ^ (2 * q)
 set C : ℝ := q * K1 + (2 * q - 3) * K2
 have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
 have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
 have hC_pos : 0 < C := by dsimp only [C]; positivity
 refine ⟨C, hC_pos, ?_⟩
 have hnorm : ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
   Integrable (fun s => (g s) ^ p) volume →
   ∫ s, (g s) ^ p = 1 →
   ∫⁻ t, (p14 α (fun s => eR (g s)) t) ^ q ≤ eR C := by
  intro g hg hg_nn hg_int hg1
  have hG_m : Measurable (fun s => eR (g s)) := ENNReal.measurable_ofReal.comp hg
  rw [p71 volume (p119 α hG_m) hq_pos]
  have htail : ∀ lam ∈ Ioi (0 : ℝ),
    volume {t : ℝ | eR lam < p14 α (fun s => eR (g s)) t} ≤
     (eR (K1 * lam ^ (1 - q)) *
      ∫⁻ s, (if lam ^ (q - 1) < g s then eR (g s) else 0)) +
     (eR (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
      ∫⁻ s, (if g s ≤ lam ^ (q - 1) then eR ((g s) ^ p₁) else 0)) := by
   intro lam hlam
   have hlam_pos : 0 < lam := hlam
   set c : ℝ := lam ^ (q - 1) with hc_def
   have hc_pos : 0 < c := rpow_pos_of_pos hlam_pos _
   let g₁ : ℝ → ℝ≥0∞ := fun s => if c < g s then eR (g s) else 0
   let g₂ : ℝ → ℝ≥0∞ := fun s => if c < g s then 0 else eR (g s)
   have hg₁_m : Measurable g₁ :=
    hG_m.ite (measurableSet_lt measurable_const hg) measurable_const
   have hg₂_m : Measurable g₂ :=
    measurable_const.ite (measurableSet_lt measurable_const hg) hG_m
   have hsplit_r : ∀ t, p14 α (fun s => eR (g s)) t =
     p14 α g₁ t + p14 α g₂ t := fun t => by
    have hm1 : Measurable (fun s => eR (|t - s| ^ (-α)) * g₁ s) :=
     (((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m
    rw [p14, p14, p14, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [g₁, g₂]; split_ifs <;> simp
   have hsub_u : {t : ℝ | eR lam < p14 α (fun s => eR (g s)) t} ⊆
     {t : ℝ | eR (lam / 2) < p14 α g₁ t} ∪
     {t : ℝ | eR (lam / 2) < p14 α g₂ t} := by
    intro t ht
    simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit_r t] at ht
    by_contra hnot
    push Not at hnot
    have hsum := add_le_add hnot.1 hnot.2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
   have hmeas_add : volume {t : ℝ | eR lam < p14 α (fun s => eR (g s)) t} ≤
     volume {t : ℝ | eR (lam / 2) < p14 α g₁ t} +
     volume {t : ℝ | eR (lam / 2) < p14 α g₂ t} :=
    (measure_mono hsub_u).trans (measure_union_le _ _)
   have hg1_dom : ∀ s, g₁ s ≤ eR (c ^ (1 - p) * (g s) ^ p) := fun s => by
    simp only [g₁]
    split_ifs with hgt
    ·apply ofReal_le_ofReal
     have hgs_pos : 0 < g s := hc_pos.trans hgt
     have h1 : 1 ≤ (g s / c) ^ (p - 1) :=
      one_le_rpow (by rw [one_le_div hc_pos]; exact hgt.le) (by linarith)
     rw [div_rpow hgs_pos.le hc_pos.le, one_le_div (rpow_pos_of_pos hc_pos _)] at h1
     have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hc_pos.le (1 - p))
     rw [← rpow_add hc_pos, show (1 - p) + (p - 1) = 0 by ring, rpow_zero] at h2
     have h3 := mul_le_mul_of_nonneg_left h2 hgs_pos.le
     rw [mul_one] at h3
     calc g s ≤ g s * (c ^ (1 - p) * (g s) ^ (p - 1)) := h3
      _ = c ^ (1 - p) * ((g s) ^ (1 : ℝ) * (g s) ^ (p - 1)) := by rw [rpow_one]; ring
      _ = c ^ (1 - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, show (1 : ℝ) + (p - 1) = p by ring]
    ·exact bot_le
   have hc_1p : c ^ (1 - p) = lam⁻¹ := by
    rw [hc_def, ← rpow_mul hlam_pos.le, hp_def]
    have hexp : (q - 1) * (1 - q / (q - 1)) = -1 := by field_simp [hq1.ne']; ring
    rw [hexp, rpow_neg_one]
   have hI1_le : ∫⁻ s, g₁ s ≤ eR (lam⁻¹) := by
    calc ∫⁻ s, g₁ s ≤ ∫⁻ s, eR (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hg1_dom
     _ = eR (c ^ (1 - p)) * ∫⁻ s, eR ((g s) ^ p) := by
       rw [← lintegral_const_mul' _ _ ofReal_ne_top]
       exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
     _ = eR (lam⁻¹) := by
       rw [hc_1p, ← eRi hg_int
        (of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
   have hterm1 : volume {t : ℝ | eR (lam / 2) < p14 α g₁ t} ≤
     eR (K1 * lam ^ (1 - q)) *
      ∫⁻ s, (if c < g s then eR (g s) else 0) := by
    set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
    have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ofReal_lt_top).ne
    have hM1_le : M1 ≤ lam⁻¹ := by
     have := ENNReal.toReal_mono ofReal_ne_top hI1_le
     rwa [toReal_ofReal (by positivity)] at this
    by_cases hM1_0 : M1 = 0
    ·have hg1_zero : ∫⁻ s, g₁ s = 0 := by
      rw [← ofReal_toReal hI1_ne, ← hM1_def, hM1_0, ENNReal.ofReal_zero]
     have hg1_ae0 : g₁ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg₁_m).mp hg1_zero
     have hr_zero : ∀ t, p14 α g₁ t = 0 := fun t => by
      rw [p14]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m).aemeasurable
      ·filter_upwards [hg1_ae0] with s hs; simp [hs]
     have hempty : {t : ℝ | eR (lam / 2) < p14 α g₁ t} = ∅ := by
      ext t; simp [hr_zero t]
     rw [hempty, measure_empty]; exact bot_le
    have hM1_pos : 0 < M1 := lt_of_le_of_ne toReal_nonneg (Ne.symm hM1_0)
    have hwk1 := p175 hq hg₁_m hM1_pos (le_of_eq (ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
    refine hwk1.trans ?_
    rw [show (∫⁻ s, if c < g s then eR (g s) else 0) = eR M1 from
     (ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
    rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
    have hM1_pow : M1 ^ (q / 2) ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 := by
     calc
      M1 ^ (q / 2) = M1 ^ (q / 2 - 1) * M1 := by
        conv_lhs => rw [show q / 2 = (q / 2 - 1) + 1 by ring]
        rw [rpow_add hM1_pos, rpow_one]
      _ ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hM1_pos.le hM1_le (by linarith)) hM1_pos.le
    have hlam_comb : (lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2) = lam ^ (1 - q) := by
     rw [inv_rpow hlam_pos.le, div_eq_mul_inv, ← rpow_neg hlam_pos.le, ← rpow_neg hlam_pos.le,
      ← rpow_add hlam_pos]
     congr 1; ring
    calc 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (2 ^ (q / 2) * (M1 ^ (q / 2) / lam ^ (q / 2)))
      = K1 * (M1 ^ (q / 2) / lam ^ (q / 2)) := by dsimp only [K1]; ring
     _ ≤ K1 * ((lam⁻¹) ^ (q / 2 - 1) * M1 / lam ^ (q / 2)) := by
       gcongr
     _ = K1 * (((lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2)) * M1) := by ring
     _ = K1 * lam ^ (1 - q) * M1 := by rw [hlam_comb]; ring
   have hg2_dom : ∀ s, (g₂ s) ^ p₁ ≤ eR (c ^ (p₁ - p) * (g s) ^ p) := fun s => by
    simp only [g₂]
    split_ifs with hgt
    ·rw [zero_rpow_of_pos (by positivity)]; exact bot_le
    ·push Not at hgt
     rw [eRp (hg_nn s) (by positivity)]
     apply ofReal_le_ofReal
     by_cases hgs0 : g s = 0
     ·rw [hgs0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
     ·have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
      calc
       (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by
         rw [← rpow_add hgs_pos, sub_add_cancel]
       _ ≤ c ^ (p₁ - p) * (g s) ^ p :=
         mul_le_mul_of_nonneg_right (rpow_le_rpow hgs_pos.le hgt (by linarith)) (by positivity)
   have hc_p1p : c ^ (p₁ - p) = lam ^ (q / (2 * q - 3)) := by
    rw [hc_def, ← rpow_mul hlam_pos.le, hp₁_def, hp_def]
    congr 1
    apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
    calc (q - 1) * (2 * q / (2 * q - 3) - q / (q - 1)) * ((q - 1) * (2 * q - 3))
      = (q - 1) * (q - 1) * (2 * q / (2 * q - 3) * (2 * q - 3)) -
       (q - 1) * (2 * q - 3) * (q / (q - 1) * (q - 1)) := by ring
     _ = (q - 1) * (q - 1) * (2 * q) - (q - 1) * (2 * q - 3) * q := by
       rw [div_mul_cancel₀ _ h2q3.ne', div_mul_cancel₀ _ hq1.ne']
     _ = q * (q - 1) := by ring
     _ = q / (2 * q - 3) * (2 * q - 3) * (q - 1) := by rw [div_mul_cancel₀ _ h2q3.ne']
     _ = q / (2 * q - 3) * ((q - 1) * (2 * q - 3)) := by ring
   have hI2_le : ∫⁻ s, (g₂ s) ^ p₁ ≤ eR (lam ^ (q / (2 * q - 3))) := by
    calc ∫⁻ s, (g₂ s) ^ p₁ ≤ ∫⁻ s, eR (c ^ (p₁ - p) * (g s) ^ p) := lintegral_mono hg2_dom
     _ = eR (c ^ (p₁ - p)) * ∫⁻ s, eR ((g s) ^ p) := by
       rw [← lintegral_const_mul' _ _ ofReal_ne_top]
       exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
     _ = eR (lam ^ (q / (2 * q - 3))) := by
       rw [hc_p1p, ← eRi hg_int
        (of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
   have hterm2 : volume {t : ℝ | eR (lam / 2) < p14 α g₂ t} ≤
     eR (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
      ∫⁻ s, (if g s ≤ c then eR ((g s) ^ p₁) else 0) := by
    set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
    have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ofReal_lt_top).ne
    have hM2_le : M2 ≤ lam ^ (q / (2 * q - 3)) := by
     have := ENNReal.toReal_mono ofReal_ne_top hI2_le
     rwa [toReal_ofReal (by positivity)] at this
    have hI2_eq : (∫⁻ s, if g s ≤ c then eR ((g s) ^ p₁) else 0) = eR M2 := by
     rw [hM2_def, ofReal_toReal hI2_ne]
     refine lintegral_congr fun s => ?_
     simp only [g₂]
     by_cases hle : g s ≤ c
     ·rw [if_pos hle, if_neg (not_lt.mpr hle), eRp (hg_nn s) (by positivity)]
     ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_rpow_of_pos (by positivity)]
    by_cases hM2_0 : M2 = 0
    ·have hg2_zero : ∫⁻ s, (g₂ s) ^ p₁ = 0 := by
      rw [← ofReal_toReal hI2_ne, ← hM2_def, hM2_0, ENNReal.ofReal_zero]
     have hg2_ae0 : (fun s => (g₂ s) ^ p₁) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (hg₂_m.pow_const p₁)).mp hg2_zero
     have hg2_ae0' : g₂ =ᵐ[volume] 0 := by
      filter_upwards [hg2_ae0] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
     have hr_zero : ∀ t, p14 α g₂ t = 0 := fun t => by
      rw [p14]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₂_m).aemeasurable
      ·filter_upwards [hg2_ae0'] with s hs; simp [hs]
     have hempty : {t : ℝ | eR (lam / 2) < p14 α g₂ t} = ∅ := by
      ext t; simp [hr_zero t]
     rw [hempty, measure_empty]; exact bot_le
    have hM2_pos : 0 < M2 := lt_of_le_of_ne toReal_nonneg (Ne.symm hM2_0)
    have hwk2 := p180 hq hg₂_m hM2_pos (le_of_eq (ofReal_toReal hI2_ne).symm) (by positivity : 0 < lam / 2)
    refine hwk2.trans ?_
    rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
     div_rpow hlam_pos.le (by norm_num) (2 * q)
    rw [hdiv, div_div_eq_mul_div]
    have hM2_pow : M2 ^ (2 * q - 3) ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 := by
     calc
      M2 ^ (2 * q - 3) = M2 ^ (2 * q - 4) * M2 := by
        conv_lhs => rw [show 2 * q - 3 = (2 * q - 4) + 1 by ring]
        rw [rpow_add hM2_pos, rpow_one]
      _ ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hM2_pos.le hM2_le (by linarith)) hM2_pos.le
    have hlam_comb : (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q) =
      lam ^ (-1 - q / (2 * q - 3) - (q - 1)) := by
     rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
     congr 1
     apply mul_right_cancel₀ h2q3.ne'
     calc (q / (2 * q - 3) * (2 * q - 4) - 2 * q) * (2 * q - 3)
       = (q / (2 * q - 3) * (2 * q - 3)) * (2 * q - 4) - 2 * q * (2 * q - 3) := by ring
      _ = q * (2 * q - 4) - 2 * q * (2 * q - 3) := by rw [div_mul_cancel₀ _ h2q3.ne']
      _ = (-1 - (q - 1)) * (2 * q - 3) - q := by ring
      _ = (-1 - (q - 1)) * (2 * q - 3) - (q / (2 * q - 3) * (2 * q - 3)) := by
        rw [div_mul_cancel₀ _ h2q3.ne']
      _ = (-1 - q / (2 * q - 3) - (q - 1)) * (2 * q - 3) := by ring
    calc (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
       M2 ^ (2 * q - 3) * 2 ^ (2 * q) / lam ^ (2 * q)
      = K2 * (M2 ^ (2 * q - 3) / lam ^ (2 * q)) := by dsimp only [K2]; ring
     _ ≤ K2 * ((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 / lam ^ (2 * q)) := by gcongr
     _ = K2 * (((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q)) * M2) := by ring
     _ = K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * M2 := by rw [hlam_comb]; ring
   exact hmeas_add.trans (add_le_add hterm1 hterm2)
  have hstep : ∫⁻ lam in Ioi (0 : ℝ),
     volume {t : ℝ | eR lam < p14 α (fun s => eR (g s)) t} *
     eR (q * lam ^ (q - 1)) ≤
    (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
     (if lam ^ (q - 1) < g s then eR (q * K1 * g s) else 0)) +
    (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
     (if g s ≤ lam ^ (q - 1) then
      eR (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0)) := by
   have hm_part1 : Measurable (fun lam : ℝ => ∫⁻ s,
     if lam ^ (q - 1) < g s then eR (q * K1 * g s) else 0) := by
    have hprod : Measurable (fun u : ℝ × ℝ =>
      if u.1 ^ (q - 1) < g u.2 then eR (q * K1 * g u.2) else 0) :=
     ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
      (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
      measurable_const
    exact hprod.lintegral_prod_right'
   rw [← lintegral_add_left hm_part1]
   refine setLIntegral_mono_ae' measurableSet_Ioi (of_forall fun lam hlam => ?_)
   have hlam_pos : 0 < lam := hlam
   have ht := mul_le_mul' (htail lam hlam) (le_refl (eR (q * lam ^ (q - 1))))
   refine ht.trans_eq ?_
   rw [add_mul]
   congr 1
   ·rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
     ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    split_ifs
    ·rw [← ENNReal.ofReal_mul (by positivity)]
     congr 1
     have hpow : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
      rw [← rpow_add hlam_pos, show (1 - q) + (q - 1) = 0 by ring, rpow_zero]
     calc K1 * lam ^ (1 - q) * (q * lam ^ (q - 1)) * g s
       = q * K1 * (lam ^ (1 - q) * lam ^ (q - 1)) * g s := by ring
      _ = q * K1 * g s := by rw [hpow, mul_one]
    ·simp
   ·rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
     ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    split_ifs
    ·rw [← ENNReal.ofReal_mul (by positivity)]
     congr 1
     have hpow : lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1) =
       lam ^ (-1 - q / (2 * q - 3)) := by
      rw [← rpow_add hlam_pos, sub_add_cancel]
     calc K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * (q * lam ^ (q - 1)) * (g s) ^ p₁
       = q * K2 * (lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
      _ = q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁ := by rw [hpow]
    ·simp
  refine hstep.trans ?_
  have hP1 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
     if lam ^ (q - 1) < g s then eR (q * K1 * g s) else 0) =
    eR (q * K1) := by
   have hm1 : Measurable (fun u : ℝ × ℝ =>
     if u.1 ^ (q - 1) < g u.2 then eR (q * K1 * g u.2) else 0) :=
    ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
     (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
     measurable_const
   rw [lintegral_lintegral_swap hm1.aemeasurable]
   have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
      if lam ^ (q - 1) < g s then eR (q * K1 * g s) else 0) =
     eR (q * K1 * (g s) ^ p) := by
    intro s
    by_cases hgs0 : g s = 0
    ·have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q - 1) < g s) := fun lam hlam => by
      rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
     rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
      lintegral_zero, hgs0, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]
    have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
    set B : ℝ := (g s) ^ (1 / (q - 1))
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q - 1) < g s ↔ lam < B) := fun lam hlam => by
     have hlam_pos : 0 < lam := hlam
     constructor
     ·intro hlt
      have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < 1 / (q - 1))
      rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
     ·intro hlt
      have h1 := rpow_lt_rpow hlam_pos.le hlt hq1
      rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
    have hind : ∀ lam ∈ Ioi (0 : ℝ),
      (if lam ^ (q - 1) < g s then eR (q * K1 * g s) else 0) =
      (Iio B).indicator (fun _ => eR (q * K1 * g s)) lam := fun lam hlam => by
     simp only [hiff lam hlam, Set.indicator, Set.mem_Iio]
    rw [setLIntegral_congr_fun measurableSet_Ioi hind,
     lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
     show Iio B ∩ Ioi (0 : ℝ) = Ioo 0 B from Set.inter_comm _ _,
     setLIntegral_const, Real.volume_Ioo, sub_zero,
     ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [B]
    calc q * K1 * g s * (g s) ^ (1 / (q - 1))
      = q * K1 * ((g s) ^ (1 : ℝ) * (g s) ^ (1 / (q - 1))) := by rw [rpow_one]; ring
     _ = q * K1 * (g s) ^ p := by
       rw [← rpow_add hgs_pos, hp_def]
       congr 2; field_simp [hq1.ne']; ring
   simp_rw [hinner]
   rw [← eRi (hg_int.const_mul (q * K1))
    (of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
    integral_const_mul, hg1, mul_one]
  have hP2 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
     if g s ≤ lam ^ (q - 1) then
      eR (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
    eR ((2 * q - 3) * K2) := by
   have hm2 : Measurable (fun u : ℝ × ℝ =>
     if g u.2 ≤ u.1 ^ (q - 1) then
      eR (q * K2 * u.1 ^ (-1 - q / (2 * q - 3)) * (g u.2) ^ p₁) else 0) :=
    (((measurable_const.mul (measurable_fst.pow_const (-1 - q / (2 * q - 3)))).mul
     ((hg.comp measurable_snd).pow_const p₁)).ennreal_ofReal).ite
     (measurableSet_le (hg.comp measurable_snd) (measurable_fst.pow_const (q - 1)))
     measurable_const
   rw [lintegral_lintegral_swap hm2.aemeasurable]
   have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
      if g s ≤ lam ^ (q - 1) then
       eR (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
     eR ((2 * q - 3) * K2 * (g s) ^ p) := by
    intro s
    by_cases hgs0 : g s = 0
    ·simp [hgs0, Real.zero_rpow (by positivity : p₁ ≠ 0), Real.zero_rpow (by positivity : p ≠ 0)]
    have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
    set B : ℝ := (g s) ^ (1 / (q - 1))
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q - 1) ↔ B ≤ lam) := fun lam hlam => by
     have hlam_pos : 0 < lam := hlam
     constructor
     ·intro hle
      have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ 1 / (q - 1))
      rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
     ·intro hle
      have h1 := rpow_le_rpow hB_pos.le hle hq1.le
      rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
    have hcongr : (∫⁻ lam in Ioi (0 : ℝ),
      if g s ≤ lam ^ (q - 1) then
       eR (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
      eR (q * K2 * (g s) ^ p₁) *
       ∫⁻ lam in Ioi B, eR (lam ^ (-1 - q / (2 * q - 3))) := by
     have hset_eq : (∫⁻ lam in Ioi B, eR (lam ^ (-1 - q / (2 * q - 3)))) =
       ∫⁻ lam in Ioi (0 : ℝ),
        (if B ≤ lam then eR (lam ^ (-1 - q / (2 * q - 3))) else 0) := by
      have hind : ∀ lam : ℝ,
        (if B ≤ lam then eR (lam ^ (-1 - q / (2 * q - 3))) else 0) =
        (Ici B).indicator (fun lam => eR (lam ^ (-1 - q / (2 * q - 3)))) lam :=
       fun lam => by simp [Set.indicator]
      simp_rw [hind]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
       show Ici B ∩ Ioi (0 : ℝ) = Ici B from Set.inter_eq_left.mpr (fun x hx => hB_pos.trans_le hx),
       Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm]
     rw [hset_eq, ← lintegral_const_mul' _ _ ofReal_ne_top]
     refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
     simp only [hiff lam hlam]
     by_cases hle : B ≤ lam
     ·rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
     ·rw [if_neg hle, if_neg hle, mul_zero]
    rw [hcongr]
    have hlt_m1 : -1 - q / (2 * q - 3) < -1 := by linarith [div_pos hq_pos h2q3]
    have hint_tail : IntegrableOn (fun lam : ℝ => lam ^ (-1 - q / (2 * q - 3))) (Ioi B) volume :=
     integrableOn_Ioi_rpow_of_lt hlt_m1 hB_pos
    rw [← eRi hint_tail
     (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => rpow_nonneg (hB_pos.trans hlam).le _),
     integral_Ioi_rpow_of_lt hlt_m1 hB_pos,
     ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp_t : -1 - q / (2 * q - 3) + 1 = -(q / (2 * q - 3)) := by ring
    rw [hexp_t]
    have hB_pow : B ^ (-(q / (2 * q - 3))) = (g s) ^ (p - p₁) := by
     dsimp only [B]
     rw [← rpow_mul hgs_pos.le, hp_def, hp₁_def]
     congr 1
     apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
     calc 1 / (q - 1) * -(q / (2 * q - 3)) * ((q - 1) * (2 * q - 3))
       = -(1 / (q - 1) * (q - 1)) * (q / (2 * q - 3) * (2 * q - 3)) := by ring
      _ = -q := by rw [one_div_mul_cancel hq1.ne', div_mul_cancel₀ _ h2q3.ne']; ring
      _ = q * (2 * q - 3) - 2 * q * (q - 1) := by ring
      _ = (q / (q - 1) * (q - 1)) * (2 * q - 3) - (2 * q / (2 * q - 3) * (2 * q - 3)) * (q - 1) := by
        rw [div_mul_cancel₀ _ hq1.ne', div_mul_cancel₀ _ h2q3.ne']
      _ = (q / (q - 1) - 2 * q / (2 * q - 3)) * ((q - 1) * (2 * q - 3)) := by ring
    rw [hB_pow]
    have hrat : q * K2 * (g s) ^ p₁ * (-(g s) ^ (p - p₁) / -(q / (2 * q - 3))) =
      (2 * q - 3) * K2 * ((g s) ^ p₁ * (g s) ^ (p - p₁)) := by
     field_simp [hq_pos.ne', h2q3.ne']
    rw [hrat, ← rpow_add hgs_pos, add_sub_cancel]
   simp_rw [hinner]
   rw [← eRi (hg_int.const_mul ((2 * q - 3) * K2))
    (of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
    integral_const_mul, hg1, mul_one]
  rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
 intro g hg hg_nn hg_int
 set A : ℝ := ∫ s, (g s) ^ p with hA_def
 have hA_nn : 0 ≤ A := integral_nonneg fun s => rpow_nonneg (hg_nn s) _
 by_cases hA0 : A = 0
 ·have hgp_ae : (fun s => (g s) ^ p) =ᵐ[volume] 0 :=
   (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hg_nn s) _) hg_int).mp hA0
  have hg_ae0 : g =ᵐ[volume] 0 := by
   filter_upwards [hgp_ae] with s hs
   simp only [Pi.zero_apply] at hs ⊢
   by_contra hne
   have hpos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hne)
   exact (rpow_pos_of_pos hpos p).ne' hs
  have hr0 : ∀ t, p14 α (fun s => eR (g s)) t = 0 := fun t => by
   rw [p14]
   refine (lintegral_eq_zero_iff' ?_).mpr ?_
   ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul
     (ENNReal.measurable_ofReal.comp hg)).aemeasurable
   ·filter_upwards [hg_ae0] with s hs; simp [hs]
  have hzero : ∫⁻ t, (p14 α (fun s => eR (g s)) t) ^ q = 0 := by
   simp_rw [hr0, zero_rpow_of_pos hq_pos, lintegral_zero]
  rw [hzero]; exact bot_le
 have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
 set N : ℝ := A ^ (1 / p) with hN_def
 have hN_pos : 0 < N := by positivity
 let g0 : ℝ → ℝ := fun s => g s / N
 have hg0_m : Measurable g0 := hg.div_const N
 have hg0_nn : ∀ s, 0 ≤ g0 s := fun s => div_nonneg (hg_nn s) hN_pos.le
 have hg0_pow : ∀ s, (g0 s) ^ p = (g s) ^ p / A := fun s => by
  dsimp only [g0]
  rw [div_rpow (hg_nn s) hN_pos.le, hN_def, ← rpow_mul hA_pos.le,
   one_div_mul_cancel (by positivity), rpow_one]
 have hg0_int : Integrable (fun s => (g0 s) ^ p) volume := by
  simp_rw [hg0_pow]; exact hg_int.div_const A
 have hg0_1 : ∫ s, (g0 s) ^ p = 1 := by
  simp_rw [hg0_pow]; rw [integral_div, ← hA_def, div_self hA_pos.ne']
 have hscale : ∀ t, p14 α (fun s => eR (g s)) t =
   eR N * p14 α (fun s => eR (g0 s)) t := fun t => by
  rw [p14, p14, ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hN_pos.le]
  congr 2; dsimp only [g0]; field_simp [hN_pos.ne']
 simp_rw [hscale, mul_rpow_of_nonneg _ _ hq_pos.le]
 rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ofReal_ne_top)]
 calc (eR N) ^ q * ∫⁻ t, (p14 α (fun s => eR (g0 s)) t) ^ q
   ≤ (eR N) ^ q * eR C :=
    mul_le_mul' le_rfl (hnorm g0 hg0_m hg0_nn hg0_int hg0_1)
  _ = eR (C * A ^ (q - 1)) := by
    rw [eRp hN_pos.le hq_pos.le,
     ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hN_def, ← rpow_mul hA_pos.le, hp_def]
    have hexp : 1 / (q / (q - 1)) * q = q - 1 := by field_simp [hq_pos.ne', hq1.ne']
    rw [hexp, mul_comm]
end HardyLittlewoodSobolev1D
section ChristKiselev
def p50 (k j : ℕ) : Set ℝ :=
 {u : ℝ | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ u ∧ u < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)}
def p16 (k j : ℕ) : Set ℝ :=
 {v : ℝ | (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v ∧
  if j + 1 = 2 ^ k then v ≤ 1 else v < (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1)}
lemma p138 (k j : ℕ) : MeasurableSet (p50 k j) :=
 (measurableSet_le measurable_const measurable_id).inter
  (measurableSet_lt measurable_id measurable_const)
lemma p82 (k j : ℕ) : MeasurableSet (p16 k j) := by
 unfold p16
 split_ifs
 ·exact (measurableSet_le measurable_const measurable_id).inter
   (measurableSet_le measurable_id measurable_const)
 ·exact (measurableSet_le measurable_const measurable_id).inter
   (measurableSet_lt measurable_id measurable_const)
lemma p56 (k : ℕ) :
  Set.PairwiseDisjoint (Finset.range (2 ^ k) : Set ℕ) (p16 k) := by
 intro j₁ hj₁ j₂ hj₂ hne
 rw [Function.onFun, Set.disjoint_left]
 intro v hv₁ hv₂
 simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
 rcases lt_or_gt_of_ne hne with hlt | hlt
 ·have hj₁_ne : j₁ + 1 ≠ 2 ^ k := by omega
  have hupper : v < (2 * j₁ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
   have := hv₁.2; rwa [if_neg hj₁_ne] at this
  have hlower : (2 * j₂ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₂.1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hnum : (2 * j₂ + 1 : ℝ) < (2 * j₁ + 2 : ℝ) := by
   have := (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
   exact this
  have hnat : (2 * j₁ + 2 : ℝ) ≤ (2 * j₂ : ℝ) := by exact_mod_cast (show 2 * j₁ + 2 ≤ 2 * j₂ by omega)
  linarith
 ·have hj₂_ne : j₂ + 1 ≠ 2 ^ k := by omega
  have hupper : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
   have := hv₂.2; rwa [if_neg hj₂_ne] at this
  have hlower : (2 * j₁ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₁.1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hnum : (2 * j₁ + 1 : ℝ) < (2 * j₂ + 2 : ℝ) :=
   (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
  have hnat : (2 * j₂ + 2 : ℝ) ≤ (2 * j₁ : ℝ) := by exact_mod_cast (show 2 * j₂ + 2 ≤ 2 * j₁ by omega)
  linarith
lemma p73 {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
  ∃! p : Σ k : ℕ, Fin (2 ^ k), u ∈ p50 p.1 p.2.val ∧ v ∈ p16 p.1 p.2.val := by
 have hex_k : ∃ k : ℕ, ∃ m : ℕ, m < 2 ^ (k + 1) ∧
   u < (m : ℝ) / (2 : ℝ) ^ (k + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := by
  have hgap : 0 < min (v - u) (1 - u) := lt_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hinv : 1 / (2 : ℝ) ^ (k + 1) < min (v - u) (1 - u) := by
   have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
   have h2 : 1 / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div_pow]
   linarith
  have hinv1 : 1 / (2 : ℝ) ^ (k + 1) < v - u := lt_of_lt_of_le hinv (min_le_left _ _)
  have hinv2 : 1 / (2 : ℝ) ^ (k + 1) < 1 - u := lt_of_lt_of_le hinv (min_le_right _ _)
  by_cases hv1 : v = 1
  ·refine ⟨k, 2 ^ (k + 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos, ?_, ?_⟩
   ·have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
     rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; simp
    rw [hcast, sub_div, div_self hpow_pos.ne']; linarith
   ·rw [hv1, div_le_one hpow_pos]
    exact_mod_cast Nat.sub_le (2 ^ (k + 1)) 1
  ·have hv_lt1 : v < 1 := lt_of_le_of_ne hv hv1
   have hv_pos : 0 < v := lt_of_le_of_lt hu huv
   set m : ℕ := ⌊v * (2 : ℝ) ^ (k + 1)⌋₊
   have hm_le : (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := Nat.floor_le (mul_nonneg hv_pos.le hpow_pos.le)
   have hm_gt : v * (2 : ℝ) ^ (k + 1) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (v * (2 : ℝ) ^ (k + 1))
    linarith
   refine ⟨k, m, ?_, ?_, (div_le_iff₀ hpow_pos).mpr hm_le⟩
   ·have hlt_r : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by
     calc (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := hm_le
      _ < 1 * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_right hv_lt1 hpow_pos
      _ = (2 : ℝ) ^ (k + 1) := one_mul _
    exact_mod_cast hlt_r
   ·rw [lt_div_iff₀ hpow_pos]
    have hmul := mul_lt_mul_of_pos_right hinv1 hpow_pos
    rw [one_div_mul_cancel hpow_pos.ne'] at hmul
    linarith
 classical
 set k : ℕ := Nat.find hex_k with hk_def
 have hk_spec : ∃ m : ℕ, m < 2 ^ (k + 1) ∧
   u < (m : ℝ) / (2 : ℝ) ^ (k + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v :=
  hk_def ▸ Nat.find_spec hex_k
 have hk_min : ∀ k' < k, ¬∃ m : ℕ, m < 2 ^ (k' + 1) ∧
   u < (m : ℝ) / (2 : ℝ) ^ (k' + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k' + 1) ≤ v :=
  fun k' hk' => Nat.find_min hex_k (hk_def ▸ hk')
 rcases hk_spec with ⟨m, hm_lt, hu_lt, hv_ge⟩
 have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
 have hm_pos : 0 < m := by
  by_contra hm0
  have : m = 0 := by omega
  rw [this, Nat.cast_zero, zero_div] at hu_lt
  linarith
 have hm_odd : m % 2 = 1 := by
  by_contra hnot
  have heven : m = 2 * (m / 2) := by omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  ·rw [hk0] at hm_lt; norm_num at hm_lt; omega
  ·set k' := k - 1
   have hk_eq : k' + 1 = k := by omega
   apply hk_min k' (by omega)
   refine ⟨m / 2, ?_, ?_, ?_⟩
   ·have hlt' : 2 * (m / 2) < 2 * 2 ^ (k' + 1) := by
     rw [← pow_succ', hk_eq, ← heven]; exact hm_lt
    omega
   ·have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
     have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven
     rw [this, ← hk_eq, pow_succ]; ring
    rwa [hrew]
   ·have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
     have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven
     rw [this, ← hk_eq, pow_succ]; ring
    rwa [hrew]
 set j : ℕ := m / 2
 have hm_eq : m = 2 * j + 1 := by omega
 have hj_lt : j < 2 ^ k := by
  have : 2 * j + 1 < 2 * 2 ^ k := by rw [← pow_succ', ← hm_eq]; exact hm_lt
  omega
 have hu_ge : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ u := by
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  ·rw [hk0] at hj_lt; norm_num at hj_lt
   have hj0 : j = 0 := by omega
   rw [hj0] at hlt; simp at hlt; linarith
  ·set k' := k - 1
   have hk_eq : k' + 1 = k := by omega
   apply hk_min k' (by omega)
   refine ⟨j, hk_eq ▸ hj_lt, ?_, ?_⟩
   ·have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
     rw [← hk_eq, pow_succ]; ring
    rwa [hrew]
   ·have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
     rw [← hk_eq, pow_succ]; ring
    rw [hrew]
    have hstep : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
     apply div_le_div_of_nonneg_right _ (by positivity)
     exact_mod_cast (show 2 * j ≤ m by omega)
    exact hstep.trans hv_ge
 have hu_lt' : u < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
  have : (m : ℝ) = (2 * j + 1 : ℝ) := by exact_mod_cast hm_eq
  rwa [← this]
 have hv_ge' : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := by
  have : (m : ℝ) = (2 * j + 1 : ℝ) := by exact_mod_cast hm_eq
  rwa [← this]
 have hv_right : v ∈ p16 k j := by
  refine ⟨hv_ge', ?_⟩
  split_ifs with hlast
  ·exact hv
  ·by_contra hge
   push Not at hge
   rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
   ·rw [hk0] at hj_lt hlast; norm_num at hj_lt hlast; omega
   ·set k' := k - 1
    have hk_eq : k' + 1 = k := by omega
    apply hk_min k' (by omega)
    refine ⟨j + 1, by rw [hk_eq]; omega, ?_, ?_⟩
    ·have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
     rw [hrew]
     have hstep : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
     exact lt_of_lt_of_le hu_lt' hstep
    ·have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
     rwa [hrew]
 refine ⟨⟨k, ⟨j, hj_lt⟩⟩, ⟨⟨hu_ge, hu_lt'⟩, hv_right⟩, ?_⟩
 rintro ⟨k', ⟨j', hj'⟩⟩ ⟨hu', hv'⟩
 have hk_eq : k' = k := by
  by_contra hne
  have hcontra : ∀ (k₁ k₂ j₁ j₂ : ℕ), k₁ < k₂ → j₁ < 2 ^ k₁ → j₂ < 2 ^ k₂ →
    u ∈ p50 k₁ j₁ → v ∈ p16 k₁ j₁ →
    u ∈ p50 k₂ j₂ → v ∈ p16 k₂ j₂ → False := by
   intro k₁ k₂ j₁ j₂ hlt hj₁ hj₂ hu₁ hv₁ hu₂ hv₂
   set d : ℕ := k₂ - k₁ - 1
   have hd : k₁ + 1 + (d + 1) = k₂ + 1 := by omega
   set M : ℕ := (2 * j₁ + 1) * 2 ^ d
   have hmid_eq : (2 * j₁ + 1 : ℝ) / (2 : ℝ) ^ (k₁ + 1) =
     (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
    rw [← hd, pow_add, pow_succ]
    have hM : (M : ℝ) = (2 * j₁ + 1 : ℝ) * (2 : ℝ) ^ d := by
     dsimp only [M]; push_cast; ring
    rw [hM]; field_simp; rw [pow_add, pow_add, pow_succ]; ring
   have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k₂ + 1) := by positivity
   have hM_gt : j₂ < M := by
    have hlt_r : (2 * j₂ : ℝ) / (2 : ℝ) ^ (k₂ + 1) < (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) :=
     lt_of_le_of_lt hu₂.1 (hmid_eq ▸ hu₁.2)
    have hnum : (2 * j₂ : ℝ) < (2 * M : ℝ) := (div_lt_div_iff_of_pos_right hpos2).mp hlt_r
    have : 2 * j₂ < 2 * M := by exact_mod_cast hnum
    omega
   have hM_lt : M < 2 ^ k₂ := by
    have h1 : 2 * j₁ + 1 < 2 ^ (k₁ + 1) := by rw [pow_succ']; omega
    have h2 : (2 * j₁ + 1) * 2 ^ d < 2 ^ (k₁ + 1) * 2 ^ d := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    rw [← pow_add, show k₁ + 1 + d = k₂ by omega] at h2
    exact h2
   have hle_v : (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) ≤ v := hmid_eq ▸ hv₁.1
   have hv_ub : v ≤ (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
    have h2 := hv₂.2
    split_ifs at h2 with hlast
    ·have h1 : (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) = 1 := by
      have : (2 * j₂ + 2 : ℝ) = 2 * ((j₂ + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, hlast, pow_succ']; push_cast; field_simp
     rw [h1]; exact h2
    ·exact h2.le
   have hnum_le : (2 * M : ℝ) ≤ (2 * j₂ + 2 : ℝ) :=
    (div_le_div_iff_of_pos_right hpos2).mp (hle_v.trans hv_ub)
   have hM_le : 2 * M ≤ 2 * j₂ + 2 := by exact_mod_cast hnum_le
   have hM_eq : M = j₂ + 1 := by omega
   have hne_last : j₂ + 1 ≠ 2 ^ k₂ := by omega
   have hv_strict : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
    have h2 := hv₂.2; rwa [if_neg hne_last] at h2
   have h2M : (2 * M : ℝ) = (2 * j₂ + 2 : ℝ) := by exact_mod_cast (show 2 * M = 2 * j₂ + 2 by omega)
   rw [h2M] at hle_v
   exact not_lt.mpr hle_v hv_strict
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·exact hcontra k' k j' j hlt hj' hj_lt hu' hv' ⟨hu_ge, hu_lt'⟩ hv_right
  ·exact hcontra k k' j j' hlt hj_lt hj' ⟨hu_ge, hu_lt'⟩ hv_right hu' hv'
 subst hk_eq
 have hj_eq : j' = j := by
  by_contra hne
  have hdisj := p56 k
   (Finset.mem_coe.mpr (Finset.mem_range.mpr hj'))
   (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt)) hne
  exact Set.disjoint_left.mp hdisj hv' hv_right
 congr 1; exact Fin.ext hj_eq
lemma p149 {α : Type*} [MeasurableSpace α] (μ : Measure α)
  {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {q : ℝ} (hq : 1 ≤ q) :
  (∫⁻ x, (∑' n, f n x) ^ q ∂μ) ^ (1 / q) ≤ ∑' n, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q) := by
 have hq_pos : 0 < q := by linarith
 have hfin : ∀ N : ℕ,
   (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) ≤
    ∑ n ∈ Finset.range N, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q) := by
  intro N
  induction N with
  | zero =>
   simp only [Finset.range_zero, Finset.sum_empty, zero_rpow_of_pos hq_pos,
    lintegral_zero, zero_rpow_of_pos (by positivity : 0 < 1 / q), le_refl]
  | succ N ih =>
   rw [Finset.sum_range_succ]
   have hadd_eq : ∀ x, ∑ n ∈ Finset.range (N + 1), f n x =
     (∑ n ∈ Finset.range N, f n x) + f N x := fun x => Finset.sum_range_succ _ N
   simp_rw [hadd_eq]
   have hm1 : AEMeasurable (fun x => ∑ n ∈ Finset.range N, f n x) μ :=
    (Finset.measurable_sum _ fun n _ => hf n).aemeasurable
   have hmink := ENNReal.lintegral_Lp_add_le hm1 (hf N).aemeasurable hq
   exact hmink.trans (add_le_add ih le_rfl)
 have hmono : Monotone (fun N x => (∑ n ∈ Finset.range N, f n x) ^ q) := by
  intro m n hmn x
  exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hq_pos.le
 have hsup : ∀ x, (∑' n, f n x) ^ q = ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n x) ^ q := fun x => by
  rw [ENNReal.tsum_eq_iSup_nat]
  have hcont : Continuous (fun y : ℝ≥0∞ => y ^ q) := ENNReal.continuous_rpow_const
  exact (OrderIso.map_iSup (ENNReal.orderIsoRpow q hq_pos) _).symm ▸ rfl
 simp_rw [hsup]
 rw [lintegral_iSup (fun N => (Finset.measurable_sum _ fun n _ => hf n).pow_const q) hmono]
 have hcont : Continuous (fun y : ℝ≥0∞ => y ^ (1 / q)) := ENNReal.continuous_rpow_const
 rw [show (⨆ N, ∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) =
   ⨆ N, (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) from
    OrderIso.map_iSup (ENNReal.orderIsoRpow (1 / q) (by positivity)) _]
 refine iSup_le fun N => (hfin N).trans ?_
 rw [ENNReal.tsum_eq_iSup_nat]
 exact le_iSup (fun M => ∑ n ∈ Finset.range M, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q)) N
lemma p120 {T M a b : ℝ} (hT : 0 < T) (hM : 0 < M)
  (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
  {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s) (hg_int : IntegrableOn g (Icc 0 T) volume)
  (hM_eq : ∫ s in Icc 0 T, g s = M) :
  ∫⁻ s in {s ∈ Icc 0 T | a ≤ (∫ r in Icc 0 s, g r) / M ∧ (∫ r in Icc 0 s, g r) / M < b},
   eR (g s) ≤ eR (M * (b - a)) := by
 let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, g r) / M
 have hΦ_eq_iI : ∀ s ∈ Icc 0 T, Φ s = (∫ r in (0 : ℝ)..s, g r) / M := fun s hs => by
  dsimp only [Φ]
  rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
 have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
  have hcont_iI : ContinuousOn (fun s => (∫ r in (0 : ℝ)..s, g r) / M) (Icc 0 T) := by
   refine ContinuousOn.div_const ?_ M
   have hint_uIcc : ∀ s ∈ Icc 0 T, IntervalIntegrable g volume 0 s := fun s hs => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
    exact hg_int.mono_set (Icc_subset_Icc le_rfl hs.2)
   have hcont_fn : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, g r) (Icc 0 T) := by
    have hI : IntervalIntegrable g volume 0 T :=
     (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg_int
    have := intervalIntegral.continuousOn_primitive_interval' (a := 0) hI left_mem_uIcc
    exact this.mono (by rw [uIcc_of_le hT.le])
   exact hcont_fn
  exact hcont_iI.congr hΦ_eq_iI
 have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp only [Φ]
  apply div_le_div_of_nonneg_right _ hM.le
  exact setIntegral_mono_set (hg_int.mono_set (Icc_subset_Icc le_rfl hs₂.2))
   (of_forall hg_nn) (of_forall (Icc_subset_Icc le_rfl hle))
 have hΦ0 : Φ 0 = 0 := by
  rw [hΦ_eq_iI 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, zero_div]
 have hΦT : Φ T = 1 := by dsimp only [Φ]; rw [hM_eq, div_self hM.ne']
 have hIVT := intermediate_value_Icc hT.le hΦ_cont
 rw [hΦ0, hΦT] at hIVT
 let Sa : Set ℝ := {s ∈ Icc 0 T | a ≤ Φ s}
 let Sb : Set ℝ := {s ∈ Icc 0 T | b ≤ Φ s}
 have hSa_ne : Sa.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hab.trans hb⟩
 have hSb_ne : Sb.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hb⟩
 have hSa_bdd : BddBelow Sa := ⟨0, fun s hs => hs.1.1⟩
 have hSb_bdd : BddBelow Sb := ⟨0, fun s hs => hs.1.1⟩
 set sa : ℝ := sInf Sa
 set sb : ℝ := sInf Sb
 have hsa_mem : sa ∈ Icc 0 T := by
  constructor
  ·exact le_csInf hSa_ne fun s hs => hs.1.1
  ·exact csInf_le hSa_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hab.trans hb⟩
 have hsb_mem : sb ∈ Icc 0 T := by
  constructor
  ·exact le_csInf hSb_ne fun s hs => hs.1.1
  ·exact csInf_le hSb_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hb⟩
 have hSa_closed : IsClosed Sa := by
  have hclosed_Icc : IsClosed (Icc (0 : ℝ) T) := isClosed_Icc
  exact hΦ_cont.preimage_isClosed_of_isClosed hclosed_Icc isClosed_Ici
 have hSb_closed : IsClosed Sb :=
  hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
 have hsa_in : sa ∈ Sa := hSa_closed.csInf_mem hSa_ne hSa_bdd
 have hsb_in : sb ∈ Sb := hSb_closed.csInf_mem hSb_ne hSb_bdd
 have hΦ_sa : Φ sa = a := by
  apply le_antisymm _ hsa_in.2
  obtain ⟨s', hs', hΦs'⟩ := hIVT ⟨ha, hab.trans hb⟩
  have hle : sa ≤ s' := csInf_le hSa_bdd ⟨hs', hΦs'.ge⟩
  exact (hΦ_mono hsa_mem hs' hle).trans hΦs'.le
 have hΦ_sb : Φ sb = b := by
  apply le_antisymm _ hsb_in.2
  obtain ⟨s', hs', hΦs'⟩ := hIVT ⟨ha.trans hab, hb⟩
  have hle : sb ≤ s' := csInf_le hSb_bdd ⟨hs', hΦs'.ge⟩
  exact (hΦ_mono hsb_mem hs' hle).trans hΦs'.le
 have hsab : sa ≤ sb := csInf_le_csInf hSa_bdd hSb_ne fun s hs => ⟨hs.1, hab.trans hs.2⟩
 have hsub : {s ∈ Icc 0 T | a ≤ Φ s ∧ Φ s < b} ⊆ Icc sa sb := by
  intro s ⟨hs, ha_le, hb_lt⟩
  refine ⟨csInf_le hSa_bdd ⟨hs, ha_le⟩, ?_⟩
  by_contra hgt
  push Not at hgt
  have hge : b ≤ Φ s := hΦ_sb ▸ hΦ_mono hsb_mem hs hgt.le
  linarith
 have hdiff : ∫ s in Icc sa sb, g s = M * (b - a) := by
  have h1 := integral_Icc_eq_integral_Ioc (f := g) (μ := volume) (x := sa) (y := sb)
  have h2 : ∫ s in Ioc sa sb, g s = (∫ s in (0 : ℝ)..sb, g s) - (∫ s in (0 : ℝ)..sa, g s) := by
   rw [← intervalIntegral.integral_of_le hsab]
   have hI1 : IntervalIntegrable g volume 0 sa :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsa_mem.1).mpr
     (hg_int.mono_set (Icc_subset_Icc le_rfl hsa_mem.2))
   have hI2 : IntervalIntegrable g volume sa sb :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsab).mpr
     (hg_int.mono_set (Icc_subset_Icc hsa_mem.1 hsb_mem.2))
   linarith [intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  rw [h1, h2]
  have ha' : ∫ r in (0 : ℝ)..sa, g r = M * a := by
   have := hΦ_eq_iI sa hsa_mem; rw [hΦ_sa] at this
   have hmul := (eq_div_iff hM.ne').mp this
   linarith
  have hb' : ∫ r in (0 : ℝ)..sb, g r = M * b := by
   have := hΦ_eq_iI sb hsb_mem; rw [hΦ_sb] at this
   have hmul := (eq_div_iff hM.ne').mp this
   linarith
  rw [ha', hb']; ring
 calc ∫⁻ s in {s ∈ Icc 0 T | a ≤ Φ s ∧ Φ s < b}, eR (g s)
   ≤ ∫⁻ s in Icc sa sb, eR (g s) := lintegral_mono_set hsub
  _ = eR (∫ s in Icc sa sb, g s) :=
    (eRi (hg_int.mono_set (Icc_subset_Icc hsa_mem.1 hsb_mem.2))
     (of_forall hg_nn)).symm
  _ = eR (M * (b - a)) := by rw [hdiff]
open Classical in
lemma p185 {p q T A : ℝ} (hp : 1 ≤ p) (hpq : p < q) (hT : 0 < T) (hA : 0 < A)
  {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
  (hw_int : IntegrableOn (fun s => (w s) ^ p) (Icc 0 T) volume)
  (hM_pos : 0 < ∫ s in Icc 0 T, (w s) ^ p)
  {Op : Set ℝ → ℝ → ℝ≥0∞} {Op_ret : ℝ → ℝ≥0∞}
  (hOp_m : ∀ E, MeasurableSet E → Measurable (Op E))
  (hOp_bdd : ∀ E, MeasurableSet E → E ⊆ Icc 0 T →
   (∫⁻ t in Icc 0 T, (Op E t) ^ q) ^ (1 / q) ≤
    eR A * (∫⁻ s in E, eR ((w s) ^ p)) ^ (1 / p))
  (hsplit : ∀ t ∈ Icc 0 T,
   let M := ∫ s in Icc 0 T, (w s) ^ p
   let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
   Op_ret t ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
    if Φ t ∈ p16 k j then
     Op {s ∈ Icc 0 T | Φ s ∈ p50 k j} t else 0) :
  (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
   eR (A * (2 : ℝ) ^ (-(1 / p)) / (1 - (2 : ℝ) ^ (-(1 / p - 1 / q)))) *
    (∫⁻ s in Icc 0 T, eR ((w s) ^ p)) ^ (1 / p) := by
 set M : ℝ := ∫ s in Icc 0 T, (w s) ^ p with hM_def
 let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
 have hp_pos : 0 < p := by linarith
 have hq_pos : 0 < q := by linarith
 have hq_ge1 : 1 ≤ q := by linarith
 let Φ0 : ℝ → ℝ := fun s => (∫ r in Icc 0 (min s T), (w r) ^ p) / M
 have hΦ_eq_on : ∀ s ∈ Icc 0 T, Φ s = Φ0 s := fun s hs => by
  dsimp only [Φ, Φ0]; rw [min_eq_left hs.2]
 have hΦ0_m : Measurable Φ0 := by
  have h1 : Measurable (fun s : ℝ => ∫ r in Icc 0 (min s T), (w r) ^ p) := by
   have hprod : Measurable (fun u : ℝ × ℝ =>
     if 0 ≤ u.2 ∧ u.2 ≤ min u.1 T then eR ((w u.2) ^ p) else 0) :=
    (((hw_m.comp measurable_snd).pow_const p).ennreal_ofReal).ite
     ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.min measurable_const)))
     measurable_const
   have htoReal : Measurable (fun s : ℝ =>
     (∫⁻ r, if 0 ≤ r ∧ r ≤ min s T then eR ((w r) ^ p) else 0).toReal) :=
    hprod.lintegral_prod_right'.ennreal_toReal
   have hfn_eq : (fun s : ℝ =>
     (∫⁻ r, if 0 ≤ r ∧ r ≤ min s T then eR ((w r) ^ p) else 0).toReal) =
     (fun s : ℝ => ∫ r in Icc 0 (min s T), (w r) ^ p) := by
    ext s
    have hint_s : IntegrableOn (fun r => (w r) ^ p) (Icc 0 (min s T)) volume :=
     hw_int.mono_set (Icc_subset_Icc le_rfl (min_le_right s T))
    have hind : ∀ r, (if 0 ≤ r ∧ r ≤ min s T then eR ((w r) ^ p) else 0) =
      (Icc 0 (min s T)).indicator (fun r => eR ((w r) ^ p)) r := fun r => by
     simp [Set.indicator]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Icc,
     ← eRi hint_s
      (of_forall fun r => rpow_nonneg (hw_nn r) _),
     toReal_ofReal (integral_nonneg fun r => rpow_nonneg (hw_nn r) _)]
   exact hfn_eq ▸ htoReal
  exact h1.div_const M
 let Eset : ℕ → ℕ → Set ℝ := fun k j => {s ∈ Icc 0 T | Φ s ∈ p50 k j}
 have hEset_eq : ∀ k j, Eset k j = Icc 0 T ∩ Φ0 ⁻¹' p50 k j := fun k j => by
  ext s; simp only [Eset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  ·rintro ⟨hs, hΦ⟩; exact ⟨hs, hΦ_eq_on s hs ▸ hΦ⟩
  ·rintro ⟨hs, hΦ⟩; exact ⟨hs, (hΦ_eq_on s hs).symm ▸ hΦ⟩
 have hEset_m : ∀ k j, MeasurableSet (Eset k j) := fun k j => by
  rw [hEset_eq]
  exact measurableSet_Icc.inter (hΦ0_m (p138 k j))
 have hEset_sub : ∀ k j, Eset k j ⊆ Icc 0 T := fun _ _ _ hs => hs.1
 let Fk : ℕ → ℝ → ℝ≥0∞ := fun k t =>
  ∑ j ∈ Finset.range (2 ^ k), if Φ0 t ∈ p16 k j then Op (Eset k j) t else 0
 have hFk_m : ∀ k, Measurable (Fk k) := fun k => by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (hOp_m (Eset k j) (hEset_m k j)).ite (hΦ0_m (p82 k j)) measurable_const
 have hpt_le : ∀ t ∈ Icc 0 T, Op_ret t ≤ ∑' k : ℕ, Fk k t := fun t ht => by
  refine (hsplit t ht).trans_eq ?_
  refine tsum_congr fun k => Finset.sum_congr rfl fun j _ => ?_
  have hΦt : (∫ r in Icc 0 t, (w r) ^ p) / M = Φ0 t := hΦ_eq_on t ht
  simp only [hΦt, Eset, Φ]
 have hstep1 : (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
   ∑' k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) := by
  have hmono : (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
    (∫⁻ t in Icc 0 T, (∑' k : ℕ, Fk k t) ^ q) ^ (1 / q) :=
   ENNReal.rpow_le_rpow
    (setLIntegral_mono_ae' measurableSet_Icc (of_forall fun t ht =>
     ENNReal.rpow_le_rpow (hpt_le t ht) hq_pos.le))
    (by positivity)
  exact hmono.trans (p149 (volume.restrict (Icc 0 T)) hFk_m hq_ge1)
 have hlevel : ∀ k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) ≤
   eR (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) *
    (eR ((2 : ℝ) ^ (-(1 / p - 1 / q)))) ^ k := by
  intro k
  have hFk_pow : ∀ t, (Fk k t) ^ q =
    ∑ j ∈ Finset.range (2 ^ k),
     if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0 := by
   intro t
   by_cases hex : ∃ j ∈ Finset.range (2 ^ k), Φ0 t ∈ p16 k j
   ·rcases hex with ⟨j0, hj0, hmem0⟩
    have hsum1 : Fk k t = Op (Eset k j0) t := by
     dsimp only [Fk]
     rw [Finset.sum_eq_single j0]
     ·exact if_pos hmem0
     ·intro j hj hne
      have hdisj := p56 k
       (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
      exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
     ·intro h; exact False.elim (h hj0)
    have hsum2 : (∑ j ∈ Finset.range (2 ^ k),
      if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0) =
      (Op (Eset k j0) t) ^ q := by
     rw [Finset.sum_eq_single j0]
     ·exact if_pos hmem0
     ·intro j hj hne
      have hdisj := p56 k
       (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
      exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
     ·intro h; exact False.elim (h hj0)
    rw [hsum1, hsum2]
   ·push Not at hex
    have h0 : Fk k t = 0 := Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
    have h0' : (∑ j ∈ Finset.range (2 ^ k),
      if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0) = 0 :=
     Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
    rw [h0, h0', zero_rpow_of_pos hq_pos]
  simp_rw [hFk_pow]
  rw [lintegral_finsetSum _ fun j _ =>
   ((hOp_m (Eset k j) (hEset_m k j)).pow_const q).ite
    (hΦ0_m (p82 k j)) measurable_const]
  have hterm : ∀ j ∈ Finset.range (2 ^ k),
    ∫⁻ t in Icc 0 T, (if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0) ≤
    eR (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
   intro j hj
   have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
   have hdrop : ∫⁻ t in Icc 0 T, (if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0) ≤
     ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q :=
    lintegral_mono fun t => by split_ifs <;> [exact le_rfl; exact bot_le]
   have hbdd_q : ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q ≤
     (eR A * (∫⁻ s in Eset k j, eR ((w s) ^ p)) ^ (1 / p)) ^ q := by
    have h1 := ENNReal.rpow_le_rpow (hOp_bdd (Eset k j) (hEset_m k j) (hEset_sub k j)) hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
   have ha : (0 : ℝ) ≤ (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by positivity
   have hab : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
   have hb : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 2 * j + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
    exact_mod_cast this
   have hmass := p120 hT hM_pos ha hab hb
    (fun s => rpow_nonneg (hw_nn s) p) hw_int hM_def.symm
   have hdiff_eq : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) - (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) =
     1 / (2 : ℝ) ^ (k + 1) := by ring
   rw [hdiff_eq, mul_one_div] at hmass
   have hmass' : ∫⁻ s in Eset k j, eR ((w s) ^ p) ≤
     eR (M / (2 : ℝ) ^ (k + 1)) := hmass
   calc ∫⁻ t in Icc 0 T, (if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0)
     ≤ ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q := hdrop
    _ ≤ (eR A * (∫⁻ s in Eset k j, eR ((w s) ^ p)) ^ (1 / p)) ^ q := hbdd_q
    _ ≤ (eR A * (eR (M / (2 : ℝ) ^ (k + 1))) ^ (1 / p)) ^ q :=
      ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmass' (by positivity))) hq_pos.le
    _ = eR (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
      rw [mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
       one_div_mul_eq_div, eRp hA.le hq_pos.le,
       eRp (by positivity) (by positivity),
       ← ENNReal.ofReal_mul (by positivity)]
  have hsum_le : (∑ j ∈ Finset.range (2 ^ k),
    ∫⁻ t in Icc 0 T, (if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0)) ≤
    eR ((2 : ℝ) ^ k * (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p))) := by
   calc (∑ j ∈ Finset.range (2 ^ k),
       ∫⁻ t in Icc 0 T, (if Φ0 t ∈ p16 k j then (Op (Eset k j) t) ^ q else 0))
     ≤ ∑ _j ∈ Finset.range (2 ^ k), eR (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) :=
      Finset.sum_le_sum hterm
    _ = (2 ^ k : ℕ) * eR (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = eR ((2 : ℝ) ^ k * (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; push_cast; rfl
  refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq ?_
  rw [eRp (by positivity) (by positivity),
   ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
   ← rpow_mul hA.le, mul_one_div_cancel hq_pos.ne', rpow_one,
   ← rpow_mul (by positivity),
   show q / p * (1 / q) = 1 / p by field_simp [hp_pos.ne', hq_pos.ne'],
   div_rpow hM_pos.le (by positivity),
   ← rpow_natCast (2 : ℝ) k, ← rpow_mul (by norm_num),
   ← rpow_natCast (2 : ℝ) (k + 1), ← rpow_mul (by norm_num),
   ← rpow_natCast ((2 : ℝ) ^ (-(1 / p - 1 / q))) k, ← rpow_mul (by norm_num)]
  have h2pow : (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))) =
    M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by
   have hdiv_pow : (2 : ℝ) ^ ((k : ℝ) * (1 / q)) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)) =
     (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by
    rw [← rpow_sub (by norm_num), ← rpow_add (by norm_num)]
    congr 1; push_cast; ring
   calc (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)))
     = M ^ (1 / p) * ((2 : ℝ) ^ ((k : ℝ) * (1 / q)) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))) := by ring
    _ = M ^ (1 / p) * ((2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ))) := by rw [hdiv_pow]
    _ = M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by ring
  calc (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (A * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))))
    = A * ((2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)))) := by ring
   _ = A * (M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ))) := by rw [h2pow]
   _ = A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by ring
 set r : ℝ := (2 : ℝ) ^ (-(1 / p - 1 / q)) with hr_def
 have hr_pos : 0 < r := by positivity
 have hr_lt1 : r < 1 := by
  rw [hr_def]
  have hexp : -(1 / p - 1 / q) < 0 := by
   have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp_pos hpq
   linarith
  exact rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
 have hgeom : ∑' k : ℕ, (eR r) ^ k = eR (1 / (1 - r)) := by
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
   one_div, ENNReal.ofReal_inv_of_pos (by linarith)]
 have hM_lint : (∫⁻ s in Icc 0 T, eR ((w s) ^ p)) ^ (1 / p) =
   eR (M ^ (1 / p)) := by
  rw [← eRi hw_int
   (of_forall fun s => rpow_nonneg (hw_nn s) _),
   ← hM_def, eRp hM_pos.le (by positivity)]
 calc (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q)
   ≤ ∑' k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) := hstep1
  _ ≤ ∑' k : ℕ, eR (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * (eR r) ^ k :=
    ENNReal.tsum_le_tsum hlevel
  _ = eR (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * ∑' k : ℕ, (eR r) ^ k :=
    ENNReal.tsum_mul_left
  _ = eR (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * eR (1 / (1 - r)) := by
    rw [hgeom]
  _ = eR (A * (2 : ℝ) ^ (-(1 / p)) / (1 - r)) *
     (∫⁻ s in Icc 0 T, eR ((w s) ^ p)) ^ (1 / p) := by
    rw [hM_lint, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
end ChristKiselev
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev p8 := Lp (α := R3) ℂ 2 (volume : Measure R3)
noncomputable def p4 (t : ℝ) (ξ : R3) : ℂ :=
 Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)
lemma p11 (t : ℝ) (ξ : R3) : ‖p4 t ξ‖ = 1 := by
 unfold p4
 exact Complex.norm_exp_ofReal_mul_I _
lemma p38 (t : ℝ) : Measurable (p4 t) := by
 unfold p4
 exact Complex.continuous_exp.measurable.comp
  ((continuous_ofReal.measurable.comp
   ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)
lemma p10 (t : ℝ) : Continuous (p4 t) := by
 unfold p4
 exact Complex.continuous_exp.comp
  ((continuous_ofReal.comp
   ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)
lemma p181 (ξ : R3) : p4 0 ξ = 1 := by
 simp [p4]
lemma p186 (t s : ℝ) (ξ : R3) :
  p4 (t + s) ξ = p4 t ξ * p4 s ξ := by
 simp only [p4, ← Complex.exp_add]
 congr 1; push_cast; ring
lemma p144 (t : ℝ) (ξ : R3) :
  starRingEnd ℂ (p4 t ξ) = p4 (-t) ξ := by
 simp only [p4, ← Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring
lemma p27 (t : ℝ) (g : p8) :
  MemLp (fun ξ => p4 t ξ * (g : R3 → ℂ) ξ) 2 volume := by
 refine (Lp.memLp g).mono ?_ ?_
 ·exact (p38 t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
 ·exact of_forall fun ξ => by rw [norm_mul, p11, one_mul]
noncomputable def p9 (t : ℝ) : p8 →ₗᵢ[ℂ] p8 where
 toFun g := (p27 t g).toLp (fun ξ => p4 t ξ * (g : R3 → ℂ) ξ)
 map_add' g₁ g₂ := by
  apply Lp.ext
  filter_upwards [(p27 t (g₁ + g₂)).coeFn_toLp,
   (p27 t g₁).coeFn_toLp, (p27 t g₂).coeFn_toLp,
   Lp.coeFn_add g₁ g₂,
   Lp.coeFn_add ((p27 t g₁).toLp _) ((p27 t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
 map_smul' c g := by
  apply Lp.ext
  filter_upwards [(p27 t (c • g)).coeFn_toLp,
   (p27 t g).coeFn_toLp,
   Lp.coeFn_smul c g,
   Lp.coeFn_smul c ((p27 t g).toLp _)] with ξ h1 h2 h3 h4
  rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
 norm_map' g := by
  simp only [Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine (eLpNorm_congr_ae (p27 t g).coeFn_toLp).trans ?_
  refine eLpNorm_congr_norm_ae (of_forall fun ξ => ?_)
  rw [norm_mul, p11, one_mul]
lemma p24 (t : ℝ) (g : p8) :
  (p9 t g : R3 → ℂ) =ᵐ[volume] fun ξ => p4 t ξ * (g : R3 → ℂ) ξ :=
 (p27 t g).coeFn_toLp
lemma p170 (g : p8) : p9 0 g = g := by
 apply Lp.ext
 filter_upwards [p24 0 g] with ξ hξ
 rw [hξ, p181, one_mul]
lemma p171 (t s : ℝ) (g : p8) :
  p9 t (p9 s g) = p9 (t + s) g := by
 apply Lp.ext
 filter_upwards [p24 t (p9 s g), p24 s g,
  p24 (t + s) g] with ξ h1 h2 h3
 rw [h1, h2, h3, p186, mul_assoc]
lemma p166 (t : ℝ) (g₁ g₂ : p8) :
  inner ℂ (p9 t g₁) g₂ = inner ℂ g₁ (p9 (-t) g₂) := by
 rw [L2.inner_def, L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [p24 t g₁, p24 (-t) g₂] with ξ h1 h2
 rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, p144]
 ring
noncomputable def p0 (t : ℝ) : p8 →ₗᵢ[ℂ] p8 :=
 ((Lp.fourierTransformₗᵢ R3 ℂ).symm.toLinearIsometry.comp (p9 t)).comp
  (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry
lemma p188 (f : p8) : p0 0 f = f := by
 simp [p0, p170]
lemma p59 (t s : ℝ) (f : p8) :
  p0 t (p0 s f) = p0 (t + s) f := by
 simp [p0, p171]
lemma p74 (t : ℝ) (f g : p8) :
  inner ℂ (p0 t f) g = inner ℂ f (p0 (-t) g) := by
 have h1 : p0 t f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
   (p9 t (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl
 have h2 : p0 (-t) g = (Lp.fourierTransformₗᵢ R3 ℂ).symm
   (p9 (-t) (Lp.fourierTransformₗᵢ R3 ℂ g)) := rfl
 rw [h1, h2, ← (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
  LinearIsometryEquiv.apply_symm_apply, p166,
  ← (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map,
  LinearIsometryEquiv.symm_apply_apply]
open Classical in
noncomputable def p62 (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 if h : MemLp f 2 volume then (p0 t (h.toLp f) : R3 → ℂ) else 0
lemma p39 (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  p62 t f = (p0 t (hf.toLp f) : R3 → ℂ) := by
 simp [p62, hf]
lemma p104 (t : ℝ) (f : R3 → ℂ) :
  AEStronglyMeasurable (p62 t f) volume := by
 by_cases h : MemLp f 2 volume
 ·rw [p39 t h]; exact Lp.aestronglyMeasurable _
 ·simp [p62, h]; exact aestronglyMeasurable_zero
lemma p100 (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  ∫⁻ x, eR (‖p62 t f x‖ ^ 2) = ∫⁻ x, eR (‖f x‖ ^ 2) := by
 rw [p39 t hf]
 have hnorm : ‖p0 t (hf.toLp f)‖ = ‖hf.toLp f‖ := (p0 t).norm_map _
 have hsq : ∀ g : p8, ∫⁻ x, eR (‖(g : R3 → ℂ) x‖ ^ 2) =
   eR (‖g‖ ^ 2) := fun g => by
  have he := Lp.norm_def g
  have h2 : eLpNorm (g : R3 → ℂ) 2 volume =
    (∫⁻ x, eR (‖(g : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1
   refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num),
    rpow_two]
  have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
  rw [he, ENNReal.ofReal_pow toReal_nonneg, ofReal_toReal hfin,
   h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [hsq, hnorm, ← hsq]
 refine lintegral_congr_ae ?_
 filter_upwards [hf.coeFn_toLp] with x hx
 rw [hx]
lemma p176 (t : ℝ) {f₁ f₂ : R3 → ℂ} (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) :
  ∀ᵐ x, ‖p62 t (f₁ + f₂) x‖ ≤ ‖p62 t f₁ x‖ + ‖p62 t f₂ x‖ := by
 have h12 : MemLp (f₁ + f₂) 2 volume := h₁.add h₂
 rw [p39 t h12, p39 t h₁, p39 t h₂]
 have hto : h12.toLp (f₁ + f₂) = h₁.toLp f₁ + h₂.toLp f₂ := by
  apply Lp.ext
  filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
   h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc hd
  rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd]
 rw [hto, map_add]
 filter_upwards [Lp.coeFn_add (p0 t (h₁.toLp f₁)) (p0 t (h₂.toLp f₂))] with x hx
 rw [hx, Pi.add_apply]
 exact norm_add_le _ _
lemma p12 (r : ℝ) : ‖(fourierChar r : ℂ)‖ = 1 :=
 mem_sphere_zero_iff_norm.mp (fourierChar r).2
lemma p64 {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ x, fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
    ≤ ∫ x, ‖fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
   _ = ∫ x, ‖f x‖ := by
     refine integral_congr_ae (of_forall fun x => ?_)
     simp [Circle.smul_def, p12]
 have hdiff_loc : LocallyIntegrable
   (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ - 𝓕 f ξ) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
 suffices hzero : (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
  filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp => ?_
 let ψ : SchwartzMap R3 ℂ :=
  (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
 have hψ_apply : ∀ ξ, (ψ : R3 → ℂ) ξ = (g ξ : ℂ) := fun _ => rfl
 have hψ_real : ∀ ξ, starRingEnd ℂ ((ψ : R3 → ℂ) ξ) = (g ξ : ℂ) := fun ξ => by
  rw [hψ_apply, Complex.conj_ofReal]
 have hinner_eq : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
   ∫ ξ, g ξ • 𝓕 f ξ := by
  have hadj : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
    inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
   have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map
    (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))
   rw [LinearIsometryEquiv.symm_apply_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourierInv_eq ψ
  rw [hadj, L2.inner_def]
  have hL2_int : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : R3 → ℂ) x) ((hf2.toLp f : R3 → ℂ) x) =
    ∫ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) * f x := by
   refine integral_congr_ae ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, hf2.coeFn_toLp] with x h1 h2
   rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hL2_int]
  have hconj_finv : ∀ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
    ∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
   rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
   rw [← integral_conj]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
  simp_rw [hconj_finv]
  have hprod_int : Integrable (uncurry fun x ξ : R3 =>
    (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun x ξ : R3 =>
     (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.neg)).smul
      (continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨x, ξ⟩ => ?_)
   simp [uncurry, Circle.smul_def, p12, mul_comm]
  have hfub : ∫ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
    ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
   have hpull : ∀ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
     ∫ ξ, (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
    fun x => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only; rw [Complex.real_smul]
 have hinner_lhs : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
   ∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
  rw [hξ, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
 have hint1 : Integrable (fun ξ => g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ) volume := by
  have h1 : Integrable (fun ξ => (ψ : R3 → ℂ) ξ * ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (of_forall fun ξ => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
  refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
 have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ - 𝓕 f ξ) =
   (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) ξ) -
   ∫ ξ, g ξ • 𝓕 f ξ := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]
lemma p32 {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
  (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
 have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (of_forall fun ξ => ?_)
  simp [Circle.smul_def, p12]
 have hdiff_loc : LocallyIntegrable
   (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x - 𝓕⁻ g x) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
 suffices hzero : (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
  filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp => ?_
 let ψ : SchwartzMap R3 ℂ :=
  (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
 have hψ_apply : ∀ x, (ψ : R3 → ℂ) x = (h x : ℂ) := fun _ => rfl
 have hψ_real : ∀ x, starRingEnd ℂ ((ψ : R3 → ℂ) x) = (h x : ℂ) := fun x => Complex.conj_ofReal _
 have hinner_eq : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
   ∫ x, h x • 𝓕⁻ g x := by
  have hadj : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
    inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g) := by
   have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
    (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g))
   rw [LinearIsometryEquiv.apply_symm_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourier_eq ψ
  rw [hadj, L2.inner_def]
  have hL2_int : ∫ ξ, inner ℂ (((𝓕 ψ).toLp 2 volume : R3 → ℂ) ξ) ((hg2.toLp g : R3 → ℂ) ξ) =
    ∫ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) * g ξ := by
   refine integral_congr_ae ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, hg2.coeFn_toLp] with ξ h1 h2
   rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hL2_int]
  have hconj_f : ∀ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
    ∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
   rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [mul_comm, map_ofNat]
  simp_rw [hconj_f]
  have hprod_int : Integrable (uncurry fun ξ x : R3 =>
    (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun ξ x : R3 =>
     (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
      (continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨ξ, x⟩ => ?_)
   simp [uncurry, Circle.smul_def, p12, mul_comm]
  have hfub : ∫ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
    ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
   have hpull : ∀ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
     ∫ x, (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
    fun ξ => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun x => ?_)
   dsimp only
   rw [Real.fourierInv_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun x => ?_)
  dsimp only; rw [Complex.real_smul]
 have hinner_lhs : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
   ∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
  rw [hx, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
 have hint1 : Integrable (fun x => h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x) volume := by
  have h1 : Integrable (fun x => (ψ : R3 → ℂ) x * (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (of_forall fun x => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
  refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
  ·exact of_forall fun x => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
 have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x - 𝓕⁻ g x) =
   (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : p8) : R3 → ℂ) x) -
   ∫ x, h x • 𝓕⁻ g x := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]
lemma p116 {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ∀ᵐ x, ‖p62 t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
 have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : p8) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
  p64 hf1 hf2
 have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ y, fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
    ≤ ∫ y, ‖fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
   _ = ∫ y, ‖f y‖ := by
     refine integral_congr_ae (of_forall fun y => ?_)
     simp [Circle.smul_def, p12]
 let b : ℕ → ℂ := fun n => ((4 * π ^ 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
 have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
  have hre : (b n).re = 4 * π ^ 2 * (1 / ((n : ℝ) + 1)) := by
   dsimp only [b]
   rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
   ring
  rw [hre]; positivity
 have hb_norm_ge : ∀ n : ℕ, 4 * π ^ 2 * |t| ≤ ‖b n‖ := fun n => by
  dsimp only [b]
  have h1 : ‖((4 * π ^ 2 : ℝ) : ℂ)‖ = 4 * π ^ 2 := by
   rw [norm_real, norm_of_nonneg (by positivity)]
  have h2 : |t| ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
   have him : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
   calc |t| = |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
    _ ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
  rw [norm_mul, h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
 let m : ℕ → R3 → ℂ := fun n ξ => Complex.exp (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
 have hm_norm_le : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
  dsimp only [m]
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have hre : (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -((b n).re * ‖ξ‖ ^ 2) := by
   rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring
  rw [hre]; nlinarith [hb_re n, sq_nonneg ‖ξ‖]
 have hm_int : ∀ n, Integrable (m n) volume := fun n => by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (hb_re n) 0 0
  simpa [m] using h
 have hm_cont : ∀ n, Continuous (m n) := fun n =>
  Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (continuous_norm.pow 2)))
 let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
 have hg1 : ∀ n, Integrable (g n) volume := fun n => by
  refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
  ·exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    dsimp only [g]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
 have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
  refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)
 have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  intro n x
  have hprod_int : Integrable (uncurry fun ξ y : R3 =>
    fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
   have hm_meas : AEStronglyMeasurable (uncurry fun ξ y : R3 =>
     fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 =>
      fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
     have hc_f1 : Continuous (fun p : R3 × R3 => fourierChar ⟪x, p.1⟫_ℝ) :=
      continuous_fourierChar.comp (continuous_const.inner continuous_fst)
     have hc_f2 : Continuous (fun p : R3 × R3 => (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
      continuous_subtype_val.comp
       (continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
     exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
    have heq : (uncurry fun ξ y : R3 =>
      fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
      fun p : R3 × R3 => (fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
     ext ⟨ξ, y⟩; simp [uncurry, Circle.smul_def, mul_assoc]
    rw [heq]
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
   have hdom : Integrable (uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
    (hm_int n).norm.mul_prod hf1.norm
   refine hdom.mono' hm_meas (of_forall fun ⟨ξ, y⟩ => ?_)
   simp [uncurry, Circle.smul_def, p12]
  have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
   rw [Real.fourierInv_eq]
   have hinner : ∀ ξ, fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
     ∫ y, fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
    dsimp only [g]
    rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
     ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (of_forall fun y => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
   simp_rw [hinner]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun y => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_mul_const]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul]
   have hchar : (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
     (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
    push_cast; ring
   calc (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
     = ((fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
    _ = (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
  rw [hfinv_eq]
  have hker_bdd : ∀ w : R3, ‖𝓕 (m n) w‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
   intro w
   have hgf := fourier_gaussian_innerProductSpace (V := R3) (hb_re n) w
   have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
   rw [hdim] at hgf
   have hm_eq : 𝓕 (m n) w = ((π : ℂ) / b n) ^ ((3 : ℂ) / 2) *
     Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n) := by
    simpa [m] using hgf
   rw [hm_eq, norm_mul]
   have hexp_le : ‖Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n).re =
      -(π ^ 2 * ‖w‖ ^ 2 * (b n).re / Complex.normSq (b n)) := by
     have hnum_eq : -(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((-(π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
     rw [div_eq_mul_inv, hnum_eq, Complex.re_ofReal_mul, Complex.inv_re]
     ring
    rw [hre]
    have hnsq : 0 ≤ Complex.normSq (b n) := Complex.normSq_nonneg _
    have hnum : 0 ≤ π ^ 2 * ‖w‖ ^ 2 * (b n).re := mul_nonneg (by positivity) (hb_re n).le
    linarith [div_nonneg hnum hnsq]
   have hpow_le : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
    have hdiv_ne : (π : ℂ) / b n ≠ 0 := by
     apply div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
     intro h0; have := hb_re n; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hnorm_cpow : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ = ‖(π : ℂ) / b n‖ ^ (3 / 2 : ℝ) := by
     rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.norm_exp,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne)]
     congr 1
     have h32 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
     rw [h32, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re]
    rw [hnorm_cpow, norm_div, norm_real, norm_of_nonneg pi_pos.le]
    have hle_base : π / ‖b n‖ ≤ (4 * π * |t|)⁻¹ := by
     have h4t : 0 < 4 * π * |t| := by positivity
     have hbn_pos : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hb_norm_ge n)
     rw [div_le_iff₀ hbn_pos, inv_mul_eq_div, le_div_iff₀ h4t]
     have := hb_norm_ge n
     nlinarith [pi_pos, abs_pos.mpr ht]
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
    exact rpow_le_rpow (by positivity) hle_base (by norm_num)
   exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans hpow_le
  calc ‖∫ y, 𝓕 (m n) (y - x) * f y‖
    ≤ ∫ y, ‖𝓕 (m n) (y - x) * f y‖ := norm_integral_le_integral_norm _
   _ ≤ ∫ y, (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ‖f y‖ := by
     refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hf1.norm.const_mul _) (of_forall fun y => ?_)
     dsimp only; rw [norm_mul]
     exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
   _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _
 have hL2_tendsto : Tendsto (fun n : ℕ =>
   (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n))) atTop
   (𝓝 (p0 t (hf2.toLp f))) := by
  have hmult_eq : p0 t (hf2.toLp f) =
    (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))) := rfl
  rw [hmult_eq]
  refine ((Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.tendsto _).comp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ n : ℕ,
    ‖(hg2 n).toLp (g n) - p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
    ∫ ξ, ‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2 := fun n => by
   have hsub_ae : (((hg2 n).toLp (g n) - p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : p8) : R3 → ℂ) =ᵐ[volume]
     fun ξ => (m n ξ - p4 t ξ) * 𝓕 f ξ := by
    filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _, (hg2 n).coeFn_toLp,
     p24 t _, hFf_eq] with ξ h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
   have hmem_sub := (Lp.memLp ((hg2 n).toLp (g n) - p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)))).ae_eq hsub_ae
   have hsq_eq : ‖(hg2 n).toLp (g n) - p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
     (∫⁻ ξ, eR (‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2)).toReal := by
    have h2 : eLpNorm (((hg2 n).toLp (g n) - p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : p8) : R3 → ℂ) 2 volume =
      (∫⁻ ξ, eR (‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
     rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
     simp only [ENNReal.toReal_ofNat]
     congr 1
     refine lintegral_congr fun ξ => ?_
     rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num),
      rpow_two]
    rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
   rw [hsq_eq]
   have hint_sq : Integrable (fun ξ => ‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
    hmem_sub.norm.integrable_sq
   rw [← eRi hint_sq (of_forall fun _ => sq_nonneg _),
    toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
   have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
   have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
   ·intro n
    exact (((hm_cont n).sub (p10 t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
   ·intro n
    exact of_forall fun ξ => by
     rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
     have hle : ‖m n ξ - p4 t ξ‖ ≤ 2 := by
      calc ‖m n ξ - p4 t ξ‖ ≤ ‖m n ξ‖ + ‖p4 t ξ‖ := norm_sub_le _ _
       _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (p11 t ξ).le
       _ = 2 := by norm_num
     have hsq : ‖m n ξ - p4 t ξ‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (m n ξ - p4 t ξ)]
     exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
   ·refine of_forall fun ξ => ?_
    have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (p4 t ξ)) := by
     have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
       (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
      have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
      have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
       (continuous_ofReal.tendsto 0).comp h1n
      have hb_lim : Tendsto b atTop (𝓝 (((4 * π ^ 2 : ℝ) : ℂ) * ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
       tendsto_const_nhds.mul (h1n_c.add tendsto_const_nhds)
      have hmul := (hb_lim.neg).mul_const ((‖ξ‖ ^ 2 : ℝ) : ℂ)
      convert hmul using 2
      push_cast; ring
     exact (Complex.continuous_exp.tendsto _).comp hexp_lim
    have hsub_lim : Tendsto (fun n : ℕ => ‖(m n ξ - p4 t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
     have h1 := ((hm_lim.sub (tendsto_const_nhds (x := p4 t ξ))).mul_const (𝓕 f ξ)).norm.pow 2
     simpa using h1
    exact hsub_lim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
 have hsubseq : TendstoInMeasure volume
   (fun n : ℕ => (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n)) : p8) : R3 → ℂ))
   atTop ((p0 t (hf2.toLp f) : p8) : R3 → ℂ) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
   (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
 obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hsubseq.exists_seq_tendsto_ae
 rw [p39 t hf2]
 have hfinv_all : ∀ᵐ x, ∀ n : ℕ,
   (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 (φ n)).toLp (g (φ n))) : p8) : R3 → ℂ) x =
   𝓕⁻ (g (φ n)) x :=
  ae_all_iff.mpr fun n => p32 (hg1 (φ n)) (hg2 (φ n))
 filter_upwards [hφ_ae, hfinv_all] with x hx_lim hx_eq
 have hnorm_lim : Tendsto (fun n => ‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(p0 t (hf2.toLp f) : R3 → ℂ) x‖) := by
  refine hx_lim.norm.congr fun n => ?_
  rw [hx_eq n]
 exact le_of_tendsto' hnorm_lim fun n => hpoint_bdd (φ n) x
lemma p142 {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r)
  {f : R3 → ℂ} (hf_L2 : MemLp f 2 volume)
  (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) volume) :
  ∫⁻ x, eR (‖p62 t f x‖ ^ r) ≤
   eR (4 * r * 2 ^ (r - 2) / (r - 2) *
    ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
    (∫ x, ‖f x‖ ^ (r / (r - 1))) ^ (r - 1)) := by
 exact p137 volume
  (M := (4 * π * |t|) ^ (-(3 / 2 : ℝ))) (r := r) (by positivity) hr
  (fun g _ => p104 t g)
  (fun f₁ f₂ h₁ h₂ => p176 t h₁ h₂)
  (fun g hg1 hg2 => p116 ht hg1 hg2)
  (fun g hg2 => (p100 t hg2).le)
  hf_L2 hf_int
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma p30 (f : p8) : Continuous (fun t : ℝ => p0 t f) := by
 rw [continuous_iff_continuousAt]
 intro t₀
 rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
 set g : p8 := Lp.fourierTransformₗᵢ R3 ℂ f
 have hnorm_sq : ∀ t : ℝ, ‖p0 t f - p0 t₀ f‖ ^ 2 =
   ∫ ξ, ‖(p4 t ξ - p4 t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2 := fun t => by
  have h1 : ‖p0 t f - p0 t₀ f‖ = ‖p9 t g - p9 t₀ g‖ := by
   have hsub : p0 t f - p0 t₀ f =
     (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t g - p9 t₀ g) := by
    rw [map_sub]; rfl
   rw [hsub, (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
  rw [h1]
  have hsub_ae : ((p9 t g - p9 t₀ g : p8) : R3 → ℂ) =ᵐ[volume]
    fun ξ => (p4 t ξ - p4 t₀ ξ) * (g : R3 → ℂ) ξ := by
   filter_upwards [Lp.coeFn_sub (p9 t g) (p9 t₀ g),
    p24 t g, p24 t₀ g] with ξ h1 h2 h3
   rw [h1, Pi.sub_apply, h2, h3]; ring
  have hmem := (Lp.memLp (p9 t g - p9 t₀ g)).ae_eq hsub_ae
  have h2 : eLpNorm ((p9 t g - p9 t₀ g : p8) : R3 → ℂ) 2 volume =
    (∫⁻ ξ, eR (‖(p4 t ξ - p4 t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1
   refine lintegral_congr fun ξ => ?_
   rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num), rpow_two]
  have hsq : ‖p9 t g - p9 t₀ g‖ ^ 2 =
    (∫⁻ ξ, eR (‖(p4 t ξ - p4 t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)).toReal := by
   rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
   norm_num
  rw [hsq, ← eRi hmem.norm.integrable_sq
   (of_forall fun _ => sq_nonneg _),
   toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
 have hsq_lim : Tendsto (fun t : ℝ => ∫ ξ, ‖(p4 t ξ - p4 t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)
   (𝓝 t₀) (𝓝 0) := by
  have hdom : Integrable (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2) volume :=
   (Lp.memLp g).norm.integrable_sq.const_mul 4
  have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2)
   ?_ ?_ hdom ?_
  ·exact of_forall fun t =>
    (((p10 t).sub (p10 t₀)).aestronglyMeasurable.mul
     (Lp.aestronglyMeasurable g)).norm.pow 2
  ·exact of_forall fun t => of_forall fun ξ => by
    rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hle : ‖p4 t ξ - p4 t₀ ξ‖ ≤ 2 := by
     calc ‖p4 t ξ - p4 t₀ ξ‖ ≤ ‖p4 t ξ‖ + ‖p4 t₀ ξ‖ := norm_sub_le _ _
      _ = 2 := by rw [p11, p11]; norm_num
    have hsq : ‖p4 t ξ - p4 t₀ ξ‖ ^ 2 ≤ 4 := by
     nlinarith [norm_nonneg (p4 t ξ - p4 t₀ ξ)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  ·refine of_forall fun ξ => ?_
   have hc : Continuous (fun t : ℝ => p4 t ξ) := by
    unfold p4
    exact Complex.continuous_exp.comp
     ((continuous_ofReal.comp
      (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
   have h1 := (((hc.tendsto t₀).sub (tendsto_const_nhds (x := p4 t₀ ξ))).mul_const
    ((g : R3 → ℂ) ξ)).norm.pow 2
   simpa using h1
 have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
 rw [Real.sqrt_zero] at hsqrt
 refine hsqrt.congr fun t => ?_
 dsimp only [Function.comp_apply]
 rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
lemma p121 : Continuous (fun p : ℝ × p8 => p0 p.1 p.2) := by
 rw [Metric.continuous_iff]
 intro ⟨t₀, f₀⟩ ε hε
 have hc := Metric.continuous_iff.mp (p30 f₀) t₀ (ε / 2) (by linarith)
 obtain ⟨δ, hδ, hδ_spec⟩ := hc
 refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun ⟨t, f⟩ hdist => ?_⟩
 rw [Prod.dist_eq, max_lt_iff] at hdist
 have h1 : dist (p0 t f) (p0 t f₀) < ε / 2 := by
  rw [dist_eq_norm, ← map_sub, (p0 t).norm_map, ← dist_eq_norm]
  exact hdist.2.trans_le (min_le_right _ _)
 have h2 : dist (p0 t f₀) (p0 t₀ f₀) < ε / 2 :=
  hδ_spec t (hdist.1.trans_le (min_le_left _ _))
 exact (dist_triangle _ (p0 t f₀) _).trans_lt (by linarith)
lemma p44 {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {t : X → ℝ} {F : X → p8}
  (ht : AEStronglyMeasurable t μ) (hF : AEStronglyMeasurable F μ) :
  AEStronglyMeasurable (fun x => p0 (t x) (F x)) μ := by
 let t₀ := ht.mk t
 let F₀ := hF.mk F
 have ht₀ := ht.stronglyMeasurable_mk
 have hF₀ := hF.stronglyMeasurable_mk
 refine ⟨fun x => p0 (t₀ x) (F₀ x), ?_, ?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop
   (f := fun n x => p0 (ht₀.approx n x) (hF₀.approx n x))
   (fun n => ((ht₀.approx n).pair (hF₀.approx n) |>.map
    (fun p : ℝ × p8 => p0 p.1 p.2)).stronglyMeasurable) ?_
  rw [tendsto_pi_nhds]
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε / 2) (by linarith)
  have h2 := Metric.tendsto_atTop.mp
   (((p30 (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x))
   (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have ha : dist (p0 (ht₀.approx n x) (hF₀.approx n x)) (p0 (ht₀.approx n x) (F₀ x)) < ε / 2 := by
   rw [dist_eq_norm, ← map_sub, (p0 _).norm_map, ← dist_eq_norm]
   exact hN₁ n (le_trans (le_max_left _ _) hn)
  have hb : dist (p0 (ht₀.approx n x) (F₀ x)) (p0 (t₀ x) (F₀ x)) < ε / 2 :=
   hN₂ n (le_trans (le_max_right _ _) hn)
  exact (dist_triangle _ _ _).trans_lt (by linarith)
 ·filter_upwards [ht.ae_eq_mk, hF.ae_eq_mk] with x h1 h2
  rw [h1, h2]
lemma p91 {F : ℝ → p8} {μ : Measure ℝ}
  (hF : AEStronglyMeasurable F μ) :
  AEStronglyMeasurable (fun s => p0 (-s) (F s)) μ :=
 p44 continuous_neg.aestronglyMeasurable hF
lemma p20 {F : ℝ → p8} {E : Set ℝ}
  (hF : IntegrableOn F E volume) :
  IntegrableOn (fun s => p0 (-s) (F s)) E volume :=
 hF.norm.mono' (p91 hF.aestronglyMeasurable)
  (of_forall fun s => by rw [(p0 (-s)).norm_map])
noncomputable def p15 (r : ℝ) (v : p8) : ℝ≥0∞ :=
 ∫⁻ x, eR (‖(v : R3 → ℂ) x‖ ^ r)
noncomputable def p3 (r : ℝ) (v : p8) : ℝ≥0∞ :=
 (p15 r v) ^ (1 / r)
lemma p37 {r : ℝ} {v : p8} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
  p15 r v = ∫⁻ x, eR (‖f x‖ ^ r) := by
 unfold p15
 refine lintegral_congr_ae ?_
 filter_upwards [h] with x hx; rw [hx]
lemma p157 {r : ℝ} {v : p8} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
  p3 r v = (∫⁻ x, eR (‖f x‖ ^ r)) ^ (1 / r) := by
 unfold p3; rw [p37 h]
lemma p167 {r : ℝ} (hr : 0 < r) : p15 r 0 = 0 := by
 rw [p37 (Lp.coeFn_zero ℂ 2 volume)]
 simp [Real.zero_rpow hr.ne']
lemma p127 {r : ℝ} (hr : 0 < r) : p3 r 0 = 0 := by
 unfold p3; rw [p167 hr, zero_rpow_of_pos (by positivity)]
lemma p111 {r : ℝ} (hr : 0 < r) (v : p8) : p15 r v = 0 ↔ v = 0 := by
 constructor
 ·intro h0
  have hm : AEMeasurable (fun x => eR (‖(v : R3 → ℂ) x‖ ^ r)) volume :=
   (((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff' hm).mp h0
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 volume] with x hx hz
  rw [hz, Pi.zero_apply]
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  by_contra hne
  have hpos : 0 < ‖(v : R3 → ℂ) x‖ := norm_pos_iff.mpr hne
  exact not_lt.mpr hx (rpow_pos_of_pos hpos r)
 ·intro h0; rw [h0, p167 hr]
lemma p105 {r : ℝ} (hr : 0 < r) (v : p8) : p3 r v = 0 ↔ v = 0 := by
 unfold p3
 rw [ENNReal.rpow_eq_zero_iff]
 constructor
 ·rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
  ·exact (p111 hr v).mp h0
  ·linarith [show (0 : ℝ) < 1 / r by positivity]
 ·intro h0; left; exact ⟨(p111 hr v).mpr h0, by positivity⟩
lemma p159 {r : ℝ} (hr : 0 < r) (c : ℂ) (v : p8) :
  p3 r (c • v) = eR ‖c‖ * p3 r v := by
 unfold p3
 rw [p37 (Lp.coeFn_smul c v)]
 have h1 : ∀ x, eR (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
   eR (‖c‖ ^ r) * eR (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _),
   ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
 simp_rw [h1]
 rw [lintegral_const_mul' _ _ ofReal_ne_top,
  mul_rpow_of_nonneg _ _ (by positivity),
  eRp (rpow_nonneg (norm_nonneg _) _) (by positivity),
  ← rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', rpow_one]
 rfl
lemma p145 {r : ℝ} (hr : 1 ≤ r) (v₁ v₂ : p8) :
  p3 r (v₁ + v₂) ≤ p3 r v₁ + p3 r v₂ := by
 have hr_pos : 0 < r := by linarith
 have h1 : p3 r (v₁ + v₂) ≤
   (∫⁻ x, (eR ‖(v₁ : R3 → ℂ) x‖ + eR ‖(v₂ : R3 → ℂ) x‖) ^ r) ^ (1 / r) := by
  unfold p3
  rw [p37 (Lp.coeFn_add v₁ v₂)]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
   eRp (by positivity) hr_pos.le]
  exact ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
 have h2 := ENNReal.lintegral_Lp_add_le
  ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
  ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
 have hrewrite : ∀ v : p8,
   (∫⁻ x, (eR ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = p3 r v := fun v => by
  unfold p3 p15
  congr 1
  refine lintegral_congr fun x => ?_
  rw [eRp (norm_nonneg _) hr_pos.le]
 rw [hrewrite v₁, hrewrite v₂] at h2
 exact h1.trans h2
lemma p92 {r : ℝ} (hr : 1 ≤ r) {ι : Type*} (s : Finset ι) (v : ι → p8) :
  p3 r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p3 r (v i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [p127 (by linarith : 0 < r)]
 | insert a s ha ih =>
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (p145 hr _ _).trans (add_le_add le_rfl ih)
lemma p131 {r : ℝ} (hr : 0 < r) {v : ℕ → p8} {w : p8}
  (hlim : Tendsto v atTop (𝓝 w)) :
  p15 r w ≤ atTop.liminf (fun n => p15 r (v n)) := by
 by_cases htop : atTop.liminf (fun n => p15 r (v n)) = ⊤
 ·rw [htop]; exact le_top
 obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => p15 r (v n))
 have hvφ : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.comp hφ_atTop
 have hmeas : TendstoInMeasure volume (fun n => ((v (φ n) : p8) : R3 → ℂ)) atTop ((w : R3 → ℂ)) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
   (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hvφ
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
 obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae
 have hfatou : p15 r w ≤ atTop.liminf (fun n => p15 r (v (φ (ψ n)))) := by
  unfold p15
  have hpt : (fun x => eR (‖(w : R3 → ℂ) x‖ ^ r)) =ᵐ[volume]
    fun x => atTop.liminf (fun n => eR (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
   filter_upwards [hψ_ae] with x hx
   have hc : Continuous (fun z : ℂ => eR (‖z‖ ^ r)) :=
    ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hr.le)
   exact ((hc.tendsto _).comp hx).liminf_eq.symm
  rw [lintegral_congr_ae hpt]
  exact lintegral_liminf_le' fun n =>
   (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
 have hsub_lim : atTop.liminf (fun n => p15 r (v (φ (ψ n)))) =
   atTop.liminf (fun n => p15 r (v n)) :=
  (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
 rw [hsub_lim] at hfatou
 exact hfatou
lemma p122 {r : ℝ} (hr : 0 < r) {v : ℕ → p8} {w : p8}
  (hlim : Tendsto v atTop (𝓝 w)) :
  p3 r w ≤ atTop.liminf (fun n => p3 r (v n)) := by
 have hpow := p131 hr hlim
 have hmono := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / r)
 refine hmono.trans_eq ?_
 have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / r)) := ENNReal.continuous_rpow_const
 exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (1 / r))
  (fun a b hab => ENNReal.rpow_le_rpow hab (by positivity))
  (fun n => p15 r (v n)) hc.continuousAt)
lemma p162 {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) :
  IsClosed {v : p8 | p15 r v ≤ c} := by
 rw [← isSeqClosed_iff_isClosed]
 intro v w hv hlim
 exact (p131 hr hlim).trans (Filter.liminf_le_of_frequently_le' (of_forall hv).frequently)
lemma p23 {r : ℝ} (hr : 0 < r) {X : Type*} [MeasurableSpace X]
  {f : X → p8} (hf : StronglyMeasurable f) :
  Measurable (fun x => p3 r (f x)) := by
 let _ : MeasurableSpace p8 := borel p8
 have _ : BorelSpace p8 := ⟨rfl⟩
 have hm_pow : Measurable (p15 r) := by
  refine measurable_of_Ioi fun c => ?_
  have hopen : IsOpen (p15 r ⁻¹' Ioi c) := by
   have heq : p15 r ⁻¹' Ioi c = {v : p8 | p15 r v ≤ c}ᶜ := by
    ext v; simp [Set.mem_Ioi, not_le]
   rw [heq]
   exact (p162 hr c).isOpen_compl
  exact hopen.measurableSet
 exact (hm_pow.pow_const (1 / r)).comp hf.measurable
lemma p117 {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r) (v : p8) :
  p3 r (p0 t v) ≤
   eR ((4 * r * 2 ^ (r - 2) / (r - 2) *
    (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r) *
    |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r))) *
   p3 (r / (r - 1)) v := by
 have hr_pos : 0 < r := by linarith
 have hr1 : 0 < r - 1 := by linarith
 have hr2 : 0 < r - 2 := by linarith
 set r' : ℝ := r / (r - 1) with hr'_def
 have hr'_pos : 0 < r' := by positivity
 by_cases htop : p3 r' v = ⊤
 ·rw [htop, ENNReal.mul_top]
  ·exact le_top
  ·apply ne_of_gt; rw [ofReal_pos]
   have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
   have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
   have h3 : 0 < |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r)) := rpow_pos_of_pos (abs_pos.mpr ht) _
   positivity
 have hpow_ne_top : p15 r' v ≠ ⊤ := by
  intro h
  apply htop
  unfold p3; rw [h, top_rpow_of_pos (by positivity)]
 have hf_int : Integrable (fun x => ‖(v : R3 → ℂ) x‖ ^ r') volume := by
  refine ⟨(((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r').aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
  exact hpow_ne_top.lt_top
 have hdisp := p142 ht hr (Lp.memLp v) hf_int
 have hv_eq : (Lp.memLp v).toLp (v : R3 → ℂ) = v := Lp.toLp_coeFn v (Lp.memLp v)
 rw [p39 t (Lp.memLp v), hv_eq] at hdisp
 have hpow : p15 r (p0 t v) ≤
   eR (4 * r * 2 ^ (r - 2) / (r - 2) *
    ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
    (∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (r - 1)) := hdisp
 have hint_nn : 0 ≤ ∫ x, ‖(v : R3 → ℂ) x‖ ^ r' :=
  integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
 have hL2LrNorm_v : p3 r' v = eR ((∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (1 / r')) := by
  unfold p3 p15
  rw [← eRi hf_int
   (of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
   eRp hint_nn (by positivity)]
 rw [hL2LrNorm_v]
 unfold p3
 refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
 rw [eRp (by positivity) (by positivity),
  ← ENNReal.ofReal_mul (by positivity)]
 congr 1
 rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
  ← rpow_mul (by positivity), ← rpow_mul hint_nn,
  mul_rpow (by positivity) (abs_nonneg t),
  mul_rpow (by positivity) (by positivity),
  ← rpow_mul (by positivity), ← rpow_mul (abs_nonneg t)]
 conv_rhs =>
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
 have hexp1 : (r - 1) * (1 / r) = 1 / r' := by
  rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']
 have hexp2 : -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) = -(3 / 2 : ℝ) * (1 - 2 / r) := by
  field_simp [hr_pos.ne']
 have hexp3 : -(3 / 2 : ℝ) * (r - 2) * (1 / r) = -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) := by ring
 rw [hexp1, hexp3, hexp2]
 ring
lemma p146 {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
  ∃ C : ℝ, 0 < C ∧ ∀ (E : Set ℝ), MeasurableSet E →
   ∀ (F : ℝ → p8), IntegrableOn F E volume →
    eR ‖∫ s in E, p0 (-s) (F s)‖ ≤
     eR C *
      (∫⁻ s in E, (p3 (r / (r - 1)) (F s)) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := by
 classical
 have hq_pos : 0 < q := by linarith
 have hq1 : 0 < q - 1 := by linarith
 have hr_pos : 0 < r := by linarith
 have hr1 : 0 < r - 1 := by linarith
 have hr2 : 0 < r - 2 := by linarith
 set q' : ℝ := q / (q - 1) with hq'_def
 set r' : ℝ := r / (r - 1) with hr'_def
 have hq'_pos : 0 < q' := by positivity
 have hr'_pos : 0 < r' := by positivity
 have hq'_gt1 : 1 < q' := by rw [hq'_def, one_lt_div hq1]; linarith
 have hr'_gt1 : 1 < r' := by rw [hr'_def, one_lt_div hr1]; linarith
 have hconj_q : q'.HolderConjugate q := by
  refine Real.holderConjugate_iff.mpr ⟨hq'_gt1, ?_⟩
  rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']; ring
 have hconj_r : r.HolderConjugate r' := by
  refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
  rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']; ring
 have hadm_exp : -(3 / 2 : ℝ) * (1 - 2 / r) = -(2 / q) := by
  have : -(3 / 2 : ℝ) * (1 - 2 / r) = -(3 / 2) + 3 / r := by ring
  linarith
 obtain ⟨C_hls, hC_hls_pos, hC_hls⟩ := p184 hq
 set C_disp : ℝ := (4 * r * 2 ^ (r - 2) / (r - 2) * (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r)
 have hC_disp_pos : 0 < C_disp := by
  dsimp only [C_disp]
  have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
  have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
  positivity
 set C : ℝ := Real.sqrt (C_disp * C_hls ^ (1 / q)) with hC_def
 have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
 refine ⟨C, hC_pos, fun E hE F hF_int => ?_⟩
 by_cases htop : (∫⁻ s in E, (p3 r' (F s)) ^ q') ^ (1 / q') = ⊤
 ·rw [htop, ENNReal.mul_top (ofReal_pos.mpr hC_pos).ne']; exact le_top
 have hpow_ne_top : ∫⁻ s in E, (p3 r' (F s)) ^ q' ≠ ⊤ := by
  intro h; apply htop; rw [h, top_rpow_of_pos (by positivity)]
 let F₀ : ℝ → p8 := hF_int.aestronglyMeasurable.mk F
 have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae : F =ᵐ[volume.restrict E] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
 let w : ℝ → ℝ := fun s => if s ∈ E then (p3 r' (F₀ s)).toReal else 0
 have hw_m : Measurable w :=
  ((p23 hr'_pos hF₀_sm).ennreal_toReal).ite hE measurable_const
 have hw_nn : ∀ s, 0 ≤ w s := fun s => by dsimp only [w]; split_ifs <;> [exact toReal_nonneg; exact le_rfl]
 have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict E, p3 r' (F₀ s) ≠ ⊤ := by
  have hfin : ∫⁻ s in E, (p3 r' (F₀ s)) ^ q' < ⊤ := by
   have heq : ∫⁻ s in E, (p3 r' (F₀ s)) ^ q' = ∫⁻ s in E, (p3 r' (F s)) ^ q' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF₀_ae] with s hs; rw [hs]
   rw [heq]; exact hpow_ne_top.lt_top
  have hae := ae_lt_top ((p23 hr'_pos hF₀_sm).pow_const q') hfin.ne
  filter_upwards [hae] with s hs htop_s
  rw [htop_s, top_rpow_of_pos hq'_pos] at hs
  exact lt_irrefl ⊤ hs
 have hw_eq_ae : ∀ᵐ s ∂volume.restrict E, eR (w s) = p3 r' (F s) := by
  filter_upwards [ae_restrict_mem hE, hF₀_ae, hL2_ae_ne_top] with s hs hFs hne
  dsimp only [w]; rw [if_pos hs, hFs, ofReal_toReal hne]
 have hw_int : Integrable (fun s => (w s) ^ q') volume := by
  have hm : AEStronglyMeasurable (fun s => (w s) ^ q') volume := (hw_m.pow_const q').aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hind : ∀ s, eR ((w s) ^ q') = E.indicator (fun s => eR ((w s) ^ q')) s := fun s => by
   by_cases hs : s ∈ E
   ·rw [Set.indicator_of_mem hs]
   ·rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
  have hcongr_ind : (∫⁻ s, eR ((w s) ^ q')) =
    ∫⁻ s, E.indicator (fun s => eR ((w s) ^ q')) s := lintegral_congr hind
  rw [hcongr_ind, lintegral_indicator hE]
  have hcongr : ∫⁻ s in E, eR ((w s) ^ q') = ∫⁻ s in E, (p3 r' (F s)) ^ q' := by
   refine lintegral_congr_ae ?_
   filter_upwards [hw_eq_ae] with s hs
   rw [← eRp (hw_nn s) hq'_pos.le, hs]
  rw [hcongr]
  exact hpow_ne_top.lt_top
 have hw_int_eq : eR (∫ s, (w s) ^ q') = ∫⁻ s in E, (p3 r' (F s)) ^ q' := by
  rw [eRi hw_int (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hind : ∀ s, eR ((w s) ^ q') = E.indicator (fun s => eR ((w s) ^ q')) s := fun s => by
   by_cases hs : s ∈ E
   ·rw [Set.indicator_of_mem hs]
   ·rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
  have hcongr_ind : (∫⁻ s, eR ((w s) ^ q')) =
    ∫⁻ s, E.indicator (fun s => eR ((w s) ^ q')) s := lintegral_congr hind
  rw [hcongr_ind, lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_eq_ae] with s hs
  rw [← eRp (hw_nn s) hq'_pos.le, hs]
 set I : p8 := ∫ s in E, p0 (-s) (F s) with hI_def
 have hG_int : IntegrableOn (fun s => p0 (-s) (F s)) E volume := p20 hF_int
 have hinner_I : inner ℂ I I = ∫ t in E, inner ℂ I (p0 (-t) (F t)) := by
  have h1 := ((innerSL ℂ I).integral_comp_comm hG_int).symm
  simpa [hI_def] using h1
 have hinner_t : ∀ t : ℝ, inner ℂ I (p0 (-t) (F t)) =
   ∫ s in E, inner ℂ (p0 (-s) (F s)) (p0 (-t) (F t)) := fun t => by
  have h1 : inner ℂ (p0 (-t) (F t)) I =
    ∫ s in E, inner ℂ (p0 (-t) (F t)) (p0 (-s) (F s)) := by
   have h0 := ((innerSL ℂ (p0 (-t) (F t))).integral_comp_comm hG_int).symm
   simpa [hI_def] using h0
  have h2 : inner ℂ I (p0 (-t) (F t)) =
    starRingEnd ℂ (inner ℂ (p0 (-t) (F t)) I) := (inner_conj_symm _ _).symm
  rw [h2, h1, ← integral_conj]
  refine integral_congr_ae (of_forall fun s => ?_)
  exact inner_conj_symm _ _
 have hint_t_inner : IntegrableOn (fun t => ∫ s in E, ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) E volume := by
  have hdom : IntegrableOn (fun t => (∫ s in E, ‖F s‖) * ‖F t‖) E volume :=
   hF_int.norm.const_mul _
  have hm_inner : AEStronglyMeasurable
    (fun t => ∫ s in E, ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
   have harg1 : AEStronglyMeasurable
     (fun p : ℝ × ℝ => p0 (p.1 - p.2) (F p.2))
     ((volume.restrict E).prod (volume.restrict E)) :=
    p44
     (continuous_fst.sub continuous_snd).aestronglyMeasurable
     hF_int.aestronglyMeasurable.comp_snd
   have harg2 : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1)
     ((volume.restrict E).prod (volume.restrict E)) :=
    hF_int.aestronglyMeasurable.comp_fst
   have hjoint : AEStronglyMeasurable
     (uncurry fun t s => ‖inner ℂ (p0 (t - s) (F s)) (F t)‖)
     ((volume.restrict E).prod (volume.restrict E)) :=
    (harg1.inner harg2).norm
   exact hjoint.integral_prod_right'
  refine hdom.mono' hm_inner (of_forall fun t => ?_)
  rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
  refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
   (hF_int.norm.mul_const _) (of_forall fun s => ?_)
  calc ‖inner ℂ (p0 (t - s) (F s)) (F t)‖
    ≤ ‖p0 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
   _ = ‖F s‖ * ‖F t‖ := by rw [(p0 (t - s)).norm_map]
 have hnorm_sq_le : ‖I‖ ^ 2 ≤
   ∫ t in E, ∫ s in E, ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ := by
  have h1 : ‖I‖ ^ 2 = ‖inner ℂ I I‖ := by
   rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
  have h2 : ‖inner ℂ I I‖ ≤ ∫ t in E, ‖inner ℂ I (p0 (-t) (F t))‖ := by
   rw [hinner_I]; exact norm_integral_le_integral_norm _
  have h3 : ∀ t, ‖inner ℂ I (p0 (-t) (F t))‖ ≤
    ∫ s in E, ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ := fun t => by
   rw [hinner_t t]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   refine integral_congr_ae (of_forall fun s => ?_)
   dsimp only
   rw [← p74 t, p59, show t + -s = t - s by ring]
  rw [h1]
  exact h2.trans (integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
   hint_t_inner (of_forall h3))
 have hofReal_sq : eR (‖I‖ ^ 2) ≤
   ∫⁻ t in E, ∫⁻ s in E, eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ := by
  have hstep1 : eR (‖I‖ ^ 2) ≤
    eR (∫ t in E, ∫ s in E, ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) :=
   ofReal_le_ofReal hnorm_sq_le
  refine hstep1.trans ?_
  rw [eRi hint_t_inner (of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
  refine lintegral_mono fun t => ?_
  have hint_s : IntegrableOn (fun s => ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) E volume := by
   have hdom : IntegrableOn (fun s => ‖F s‖ * ‖F t‖) E volume := hF_int.norm.mul_const _
   have hm_s : AEStronglyMeasurable (fun s => ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
    have h1 : AEStronglyMeasurable (fun s => p0 (t - s) (F s)) (volume.restrict E) :=
     p44
      (continuous_const.sub continuous_id).aestronglyMeasurable hF_int.aestronglyMeasurable
    exact (h1.inner aestronglyMeasurable_const).norm
   refine hdom.mono' hm_s (of_forall fun s => ?_)
   rw [norm_of_nonneg (norm_nonneg _)]
   calc ‖inner ℂ (p0 (t - s) (F s)) (F t)‖
     ≤ ‖p0 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
    _ = ‖F s‖ * ‖F t‖ := by rw [(p0 (t - s)).norm_map]
  rw [eRi hint_s (of_forall fun _ => norm_nonneg _)]
 have hinner_pt : ∀ t s : ℝ, t - s ≠ 0 →
   eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ ≤
    eR C_disp * eR (|t - s| ^ (-(2 / q))) *
     p3 r' (F s) * p3 r' (F t) := fun t s hts => by
  have hL2 : ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ ≤
    ∫ x, ‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖ := by
   rw [L2.inner_def]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  have hint_prod : Integrable (fun x => ‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) volume :=
   (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
  have hhol : eR (∫ x, ‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) ≤
    p3 r (p0 (t - s) (F s)) * p3 r' (F t) := by
   rw [eRi hint_prod
    (of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
   have heq : (fun x => eR (‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖)) =
     fun x => eR ‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * eR ‖(F t : R3 → ℂ) x‖ := by
    ext x; exact ENNReal.ofReal_mul (norm_nonneg _)
   rw [heq]
   have hhl := lintegral_mul_le_Lp_mul_Lq volume hconj_r
    ((Lp.aestronglyMeasurable (p0 (t - s) (F s))).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable (F t)).norm.aemeasurable.ennreal_ofReal)
   refine hhl.trans_eq ?_
   congr 1
   ·unfold p3 p15; congr 1
    refine lintegral_congr fun x => eRp (norm_nonneg _) hr_pos.le
   ·unfold p3 p15; congr 1
    refine lintegral_congr fun x => eRp (norm_nonneg _) hr'_pos.le
  have hdisp := p117 hts hr (F s)
  rw [hadm_exp] at hdisp
  have hdisp' : p3 r (p0 (t - s) (F s)) ≤
    eR C_disp * eR (|t - s| ^ (-(2 / q))) * p3 r' (F s) := by
   refine hdisp.trans_eq ?_
   rw [ENNReal.ofReal_mul hC_disp_pos.le]
  calc eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖
    ≤ eR (∫ x, ‖(p0 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) :=
     ofReal_le_ofReal hL2
   _ ≤ p3 r (p0 (t - s) (F s)) * p3 r' (F t) := hhol
   _ ≤ (eR C_disp * eR (|t - s| ^ (-(2 / q))) * p3 r' (F s)) *
      p3 r' (F t) := mul_le_mul' hdisp' le_rfl
 have hriesz_step : ∫⁻ t in E, ∫⁻ s in E, eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖ ≤
   eR C_disp * ∫⁻ t, eR (w t) *
    p14 (2 / q) (fun s => eR (w s)) t := by
  have hinner_t_le : ∀ᵐ t ∂volume.restrict E,
    (∫⁻ s in E, eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖) ≤
    eR C_disp * (eR (w t) *
     p14 (2 / q) (fun s => eR (w s)) t) := by
   filter_upwards [hw_eq_ae] with t ht_eq
   have hne_ae : ∀ᵐ s ∂volume.restrict E, t - s ≠ 0 := by
    have h0 : volume ({t} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ s ∂volume, s ≠ t := by
     rw [ae_iff]; simp [h0]
    filter_upwards [ae_restrict_of_ae h1] with s hs
    exact sub_ne_zero.mpr hs.symm
   calc
    ∫⁻ s in E, eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖
     ≤ ∫⁻ s in E, eR C_disp * eR (|t - s| ^ (-(2 / q))) *
       eR (w s) * eR (w t) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hne_ae, hw_eq_ae] with s hts hs_eq
      rw [hs_eq, ht_eq]
      exact hinner_pt t s hts
    _ = eR C_disp * eR (w t) *
       ∫⁻ s in E, eR (|t - s| ^ (-(2 / q))) * eR (w s) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top)]
      refine lintegral_congr fun s => ?_; ring
    _ ≤ eR C_disp * (eR (w t) *
       p14 (2 / q) (fun s => eR (w s)) t) := by
      rw [mul_assoc, p14]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
  calc ∫⁻ t in E, ∫⁻ s in E, eR ‖inner ℂ (p0 (t - s) (F s)) (F t)‖
    ≤ ∫⁻ t in E, eR C_disp * (eR (w t) *
      p14 (2 / q) (fun s => eR (w s)) t) := lintegral_mono_ae hinner_t_le
   _ = eR C_disp * ∫⁻ t in E, eR (w t) *
      p14 (2 / q) (fun s => eR (w s)) t :=
     lintegral_const_mul' _ _ ofReal_ne_top
   _ ≤ eR C_disp * ∫⁻ t, eR (w t) *
      p14 (2 / q) (fun s => eR (w s)) t :=
     mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
 have hholder_t : ∫⁻ t, eR (w t) * p14 (2 / q) (fun s => eR (w s)) t ≤
   (∫⁻ t, (eR (w t)) ^ q') ^ (1 / q') *
   (∫⁻ t, (p14 (2 / q) (fun s => eR (w s)) t) ^ q) ^ (1 / q) :=
  lintegral_mul_le_Lp_mul_Lq volume hconj_q
   (ENNReal.measurable_ofReal.comp hw_m).aemeasurable
   (p119 (2 / q) (ENNReal.measurable_ofReal.comp hw_m)).aemeasurable
 have hhls := hC_hls w hw_m hw_nn hw_int
 have hW_int : ∫⁻ t, (eR (w t)) ^ q' = eR (∫ s, (w s) ^ q') := by
  rw [eRi hw_int (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  refine lintegral_congr fun s => eRp (hw_nn s) hq'_pos.le
 have hI_sq_bound : eR (‖I‖ ^ 2) ≤
   eR (C_disp * C_hls ^ (1 / q)) *
    (eR (∫ s, (w s) ^ q')) ^ (2 / q') := by
  have hA_nn : 0 ≤ ∫ s, (w s) ^ q' := integral_nonneg fun s => rpow_nonneg (hw_nn s) _
  calc eR (‖I‖ ^ 2)
    ≤ eR C_disp * ∫⁻ t, eR (w t) *
      p14 (2 / q) (fun s => eR (w s)) t := hofReal_sq.trans hriesz_step
   _ ≤ eR C_disp * ((eR (∫ s, (w s) ^ q')) ^ (1 / q') *
      (eR (C_hls * (∫ s, (w s) ^ q') ^ (q - 1))) ^ (1 / q)) := by
     refine mul_le_mul' le_rfl (hholder_t.trans ?_)
     rw [hW_int]
     exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hhls (by positivity))
   _ = eR (C_disp * C_hls ^ (1 / q)) *
      (eR (∫ s, (w s) ^ q')) ^ (2 / q') := by
     rw [eRp hA_nn (by positivity),
      eRp (by positivity) (by positivity),
      eRp hA_nn (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_disp_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
     congr 1
     rw [mul_rpow hC_hls_pos.le (rpow_nonneg hA_nn _), ← rpow_mul hA_nn]
     have hexp : (q - 1) * (1 / q) = 1 / q' := by
      rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']
     rw [hexp]
     have hadd : (∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q') =
       (∫ s, (w s) ^ q') ^ (2 / q') := by
      by_cases hA0 : ∫ s, (w s) ^ q' = 0
      ·rw [hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
      ·have hA_pos : 0 < ∫ s, (w s) ^ q' := lt_of_le_of_ne hA_nn (Ne.symm hA0)
       rw [← rpow_add hA_pos]; congr 1; ring
     calc C_disp * ((∫ s, (w s) ^ q') ^ (1 / q') * (C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (1 / q')))
       = C_disp * C_hls ^ (1 / q) * ((∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q')) := by ring
      _ = C_disp * C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (2 / q') := by rw [hadd]
 have hsqrt_le := ENNReal.rpow_le_rpow hI_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
 have hlhs : (eR (‖I‖ ^ 2)) ^ (1 / 2 : ℝ) = eR ‖I‖ := by
  rw [eRp (sq_nonneg _) (by norm_num),
   ← rpow_natCast ‖I‖ 2, ← rpow_mul (norm_nonneg _)]
  norm_num
 have hrhs : (eR (C_disp * C_hls ^ (1 / q)) *
    (eR (∫ s, (w s) ^ q')) ^ (2 / q')) ^ (1 / 2 : ℝ) =
   eR C * (∫⁻ s in E, (p3 r' (F s)) ^ q') ^ (1 / q') := by
  rw [mul_rpow_of_nonneg _ _ (by norm_num),
   eRp (by positivity) (by norm_num),
   ← Real.sqrt_eq_rpow, ← hC_def,
   ← ENNReal.rpow_mul, show 2 / q' * (1 / 2) = 1 / q' by ring, hw_int_eq]
 rw [hlhs, hrhs] at hsqrt_le
 exact hsqrt_le
lemma p68 {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (f : p8),
   (∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q) ^ (1 / q) ≤
    eR C * eR ‖f‖ := by
 have hq_pos : 0 < q := by linarith
 have hq1 : 0 < q - 1 := by linarith
 have hr_pos : 0 < r := by linarith
 have hr1 : 0 < r - 1 := by linarith
 have hr2 : 0 < r - 2 := by linarith
 set q' : ℝ := q / (q - 1) with hq'_def
 set r' : ℝ := r / (r - 1) with hr'_def
 have hq'_pos : 0 < q' := by positivity
 have hr'_pos : 0 < r' := by positivity
 obtain ⟨C, hC_pos, hdual⟩ := p146 hq hr hadm
 refine ⟨C, hC_pos, fun T hT => ?_⟩
 have hschwartz : ∀ ψ : SchwartzMap R3 ℂ,
   (∫⁻ t in Icc (-T) T, (p3 r (p0 t (ψ.toLp 2 volume))) ^ q) ^ (1 / q) ≤
    eR C * eR ‖ψ.toLp 2 volume‖ := by
  intro ψ
  let f : p8 := ψ.toLp 2 volume
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  let U : ℝ → R3 → ℂ := fun t x =>
   ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ • (p4 t ξ * (Fψ : R3 → ℂ) ξ)
  have hU_ae : ∀ t : ℝ, (p0 t f : R3 → ℂ) =ᵐ[volume] U t := fun t => by
   have h1 : p0 t f =
     (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t (Fψ.toLp 2 volume)) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t (Lp.fourierTransformₗᵢ R3 ℂ f)) = _
    congr 2
    exact SchwartzMap.toLp_fourier_eq ψ
   have hg1 : Integrable (fun ξ => p4 t ξ * (Fψ : R3 → ℂ) ξ) volume := by
    refine Fψ.integrable.norm.mono'
     ((p38 t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
     (of_forall fun ξ => ?_)
    rw [norm_mul, p11, one_mul]
   have hg2 : MemLp (fun ξ => p4 t ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
    refine (Fψ.memLp 2 volume).mono
     ((p38 t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
     (of_forall fun ξ => ?_)
    rw [norm_mul, p11, one_mul]
   have heq_lp : p9 t (Fψ.toLp 2 volume) = hg2.toLp (fun ξ => p4 t ξ * (Fψ : R3 → ℂ) ξ) := by
    apply Lp.ext
    filter_upwards [p24 t (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
     hg2.coeFn_toLp] with ξ ha hb hc
    rw [ha, hb, hc]
   rw [h1, heq_lp]
   refine (p32 hg1 hg2).trans (of_forall fun x => ?_)
   exact Real.fourierInv_eq _ _
  have hU_bdd : ∀ t x, ‖U t x‖ ≤ ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖ := fun t x => by
   dsimp only [U]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp [Circle.smul_def, p12, p11]
  have hU_cont : Continuous (uncurry U) := by
   have hdom : Integrable (fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) volume := Fψ.integrable.norm
   refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ hdom ?_
   ·intro ⟨t, x⟩
    have hc : Continuous (fun ξ => fourierChar ⟪ξ, x⟫_ℝ • (p4 t ξ * (Fψ : R3 → ℂ) ξ)) :=
     (continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((p10 t).mul Fψ.continuous)
    exact hc.aestronglyMeasurable
   ·intro ⟨t, x⟩
    exact of_forall fun ξ => by
     simp [Circle.smul_def, p12, p11]
   ·refine of_forall fun ξ => ?_
    have hc_mult : Continuous (fun t : ℝ => p4 t ξ) := by
     unfold p4
     exact Complex.continuous_exp.comp
      ((continuous_ofReal.comp
       (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
     ((hc_mult.comp continuous_fst).mul continuous_const)
  have hU_cont_x : ∀ t : ℝ, Continuous (U t) := fun t => by
   have hc : Continuous (fun x : R3 => uncurry U (t, x)) :=
    hU_cont.comp (continuous_const.prodMk continuous_id)
   exact hc
  have hU_cont_t : ∀ x : R3, Continuous (fun t => U t x) := fun x => by
   have hc : Continuous (fun t : ℝ => uncurry U (t, x)) :=
    hU_cont.comp (continuous_id.prodMk continuous_const)
   exact hc
  set B0 : ℝ := ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖
  have hB0_nn : 0 ≤ B0 := integral_nonneg fun _ => norm_nonneg _
  let uN : ℕ → ℝ → R3 → ℂ := fun N t x => if ‖x‖ ≤ (N : ℝ) + 1 then U t x else 0
  let MN : ℕ → ℝ → ℝ := fun N t => ∫ x, ‖uN N t x‖ ^ r
  have hball_meas : ∀ N : ℕ, volume (Metric.closedBall (0 : R3) ((N : ℝ) + 1)) < ⊤ := fun N =>
   measure_closedBall_lt_top
  have hball_int : ∀ N : ℕ, Integrable (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) volume := fun N => by
   have hind : (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) =
     (Metric.closedBall (0 : R3) ((N : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) := by
    ext x; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
   rw [hind]
   exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (hs := (hball_meas N).ne))
  have huN_int_r : ∀ N t, Integrable (fun x => ‖uN N t x‖ ^ r) volume := fun N t => by
   refine ((hball_int N).const_mul (B0 ^ r)).mono' ?_ ?_
   ·have hm : Measurable (fun x : R3 => ‖uN N t x‖ ^ r) :=
     (((hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const).norm).pow_const r
    exact hm.aestronglyMeasurable
   ·exact of_forall fun x => by
     rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
     dsimp only [uN]
     split_ifs with hx
     ·rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
     ·simp [Real.zero_rpow hr_pos.ne']
  have hMN_cont : ∀ N : ℕ, Continuous (MN N) := fun N => by
   refine continuous_of_dominated (bound := fun x => B0 ^ r * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
    ?_ ?_ ((hball_int N).const_mul (B0 ^ r)) ?_
   ·intro t
    exact (huN_int_r N t).aestronglyMeasurable
   ·intro t
    exact of_forall fun x => by
     rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
     dsimp only [uN]
     split_ifs with hx
     ·rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
     ·simp [Real.zero_rpow hr_pos.ne']
   ·refine of_forall fun x => ?_
    dsimp only [uN]
    by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
    ·simp only [if_pos hx]
     exact ((hU_cont_t x).norm).rpow_const fun _ => Or.inr hr_pos.le
    ·simp only [if_neg hx]; exact continuous_const
  have hMN_nn : ∀ N t, 0 ≤ MN N t := fun N t => integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hN_bound : ∀ N : ℕ,
    let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
    (∫⁻ t in EN, eR ((MN N t) ^ (q / r))) ^ (1 / q) ≤
     eR C * eR ‖f‖ := by
   intro N EN
   have hEN_m : MeasurableSet EN :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
   set εN : ℝ := 1 / ((N : ℝ) + 1)
   have hεN_pos : 0 < εN := by positivity
   let coefN : ℝ → ℝ := fun t => (max (MN N t) εN) ^ ((q - r) / r)
   have hcoefN_cont : Continuous coefN :=
    ((hMN_cont N).max continuous_const).rpow_const fun t =>
     Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
   have hcoefN_pos : ∀ t, 0 < coefN t := fun t =>
    rpow_pos_of_pos (lt_of_lt_of_le hεN_pos (le_max_right _ _)) _
   have hcoefN_eq : ∀ t ∈ EN, coefN t = (MN N t) ^ ((q - r) / r) := fun t ht => by
    dsimp only [coefN]; rw [max_eq_left ht.2]
   let gN : ℝ → R3 → ℂ := fun t x =>
    ((coefN t : ℝ) : ℂ) * (((‖uN N t x‖ ^ (r - 2) : ℝ) : ℂ) * uN N t x)
   have hgN_norm : ∀ t x, ‖gN t x‖ = coefN t * ‖uN N t x‖ ^ (r - 1) := fun t x => by
    dsimp only [gN]
    rw [norm_mul, norm_mul, norm_real, norm_real,
     norm_of_nonneg (hcoefN_pos t).le,
     norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    congr 1
    by_cases h0 : ‖uN N t x‖ = 0
    ·rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr1.ne', zero_mul]
    ·have hpos : 0 < ‖uN N t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
     conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
     rw [rpow_add hpos, rpow_one]
   have hgN_L2 : ∀ t, MemLp (gN t) 2 volume := fun t => by
    have hm : AEStronglyMeasurable (gN t) volume := by
     have hu_m : Measurable (uN N t) :=
      (hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
     exact (measurable_const.mul ((continuous_ofReal.measurable.comp
      (hu_m.norm.pow_const (r - 2))).mul hu_m)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ((hball_int N).const_mul ((coefN t * B0 ^ (r - 1)) ^ 2)).mono'
     (hm.norm.pow 2) (of_forall fun x => ?_)
    rw [norm_of_nonneg (sq_nonneg _), hgN_norm]
    dsimp only [uN]
    split_ifs with hx
    ·rw [mul_one]
     have hle : coefN t * ‖U t x‖ ^ (r - 1) ≤ coefN t * B0 ^ (r - 1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le) (hcoefN_pos t).le
     exact pow_le_pow_left₀ (by positivity) hle 2
    ·simp [Real.zero_rpow hr1.ne']
   let GN : ℝ → p8 := fun t => (hgN_L2 t).toLp (gN t)
   have hGN_cont : Continuous GN := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ t, ‖GN t - GN t₀‖ ^ 2 = ∫ x, ‖gN t x - gN t₀ x‖ ^ 2 := fun t => by
     have hsub_ae : ((GN t - GN t₀ : p8) : R3 → ℂ) =ᵐ[volume] fun x => gN t x - gN t₀ x := by
      filter_upwards [Lp.coeFn_sub (GN t) (GN t₀), (hgN_L2 t).coeFn_toLp,
       (hgN_L2 t₀).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
     have hmem := (Lp.memLp (GN t - GN t₀)).ae_eq hsub_ae
     have h2 : eLpNorm ((GN t - GN t₀ : p8) : R3 → ℂ) 2 volume =
       (∫⁻ x, eR (‖gN t x - gN t₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num), rpow_two]
     rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
      ← eRi hmem.norm.integrable_sq
       (of_forall fun _ => sq_nonneg _),
      toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hcoef_ev : ∀ᶠ t in 𝓝 t₀, coefN t ≤ coefN t₀ + 1 :=
     (hcoefN_cont.tendsto t₀).eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h => h.le
    have hsq_lim : Tendsto (fun t => ∫ x, ‖gN t x - gN t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
     set K := (2 * (coefN t₀ + 1) * B0 ^ (r - 1)) ^ 2
     have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
     rw [h0]
     refine tendsto_integral_filter_of_dominated_convergence
      (fun x => K * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
      ?_ ?_ ((hball_int N).const_mul K) ?_
     ·exact of_forall fun t =>
       (((hgN_L2 t).aestronglyMeasurable.sub (hgN_L2 t₀).aestronglyMeasurable).norm.pow 2)
     ·refine hcoef_ev.mono fun t ht => of_forall fun x => ?_
      rw [norm_of_nonneg (sq_nonneg _)]
      by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
      ·rw [if_pos hx, mul_one]
       have hle : ‖gN t x - gN t₀ x‖ ≤ 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by
        calc ‖gN t x - gN t₀ x‖ ≤ ‖gN t x‖ + ‖gN t₀ x‖ := norm_sub_le _ _
         _ = coefN t * ‖uN N t x‖ ^ (r - 1) + coefN t₀ * ‖uN N t₀ x‖ ^ (r - 1) := by
           rw [hgN_norm, hgN_norm]
         _ ≤ (coefN t₀ + 1) * B0 ^ (r - 1) + (coefN t₀ + 1) * B0 ^ (r - 1) := by
           dsimp only [uN]; rw [if_pos hx, if_pos hx]
           exact add_le_add
            (mul_le_mul ht (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le)
             (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
            (mul_le_mul (by linarith) (rpow_le_rpow (norm_nonneg _) (hU_bdd t₀ x) hr1.le)
             (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
         _ = 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by ring
       exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      ·rw [if_neg hx, mul_zero]
       have h0t : gN t x = 0 := by simp [gN, uN, if_neg hx]
       have h0t0 : gN t₀ x = 0 := by simp [gN, uN, if_neg hx]
       simp [h0t, h0t0]
     ·refine of_forall fun x => ?_
      have hc_g : Continuous (fun t => gN t x) := by
       dsimp only [gN, uN]
       by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
       ·simp only [if_pos hx]
        have hcU : Continuous (fun t => U t x) := hU_cont_t x
        exact (continuous_ofReal.comp hcoefN_cont).mul
         ((continuous_ofReal.comp
          (hcU.norm.rpow_const fun _ => Or.inr hr2.le)).mul hcU)
       ·simp only [if_neg hx, mul_zero]; exact continuous_const
      have h1 := ((hc_g.tendsto t₀).sub (tendsto_const_nhds (x := gN t₀ x))).norm.pow 2
      simpa using h1
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
   have hGN_int : IntegrableOn GN EN volume :=
    (hGN_cont.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1
   have hGN_Lr' : ∀ t ∈ EN, (p3 r' (GN t)) ^ q' = eR ((MN N t) ^ (q / r)) := fun t ht => by
    have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
    rw [p157 (hgN_L2 t).coeFn_toLp]
    have hpt : ∀ x, eR (‖gN t x‖ ^ r') =
      eR ((coefN t) ^ r') * eR (‖uN N t x‖ ^ r) := fun x => by
     rw [hgN_norm, mul_rpow (hcoefN_pos t).le (rpow_nonneg (norm_nonneg _) _),
      ← rpow_mul (norm_nonneg _), show (r - 1) * r' = r by
       rw [hr'_def]; field_simp [hr1.ne'],
      ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _)]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ofReal_ne_top,
     ← eRi (huN_int_r N t)
      (of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
     ← ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _),
     ← ENNReal.rpow_mul, eRp (by positivity) (by positivity)]
    congr 1
    rw [hcoefN_eq t ht, ← rpow_mul hMN_pos.le,
     show (q - r) / r * r' = (q - r) / (r - 1) by rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']]
    conv_lhs =>
     rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t = (MN N t) ^ ((q - 1) / (r - 1)) by
      rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t =
       (MN N t) ^ ((q - r) / (r - 1)) * (MN N t) ^ (1 : ℝ) by rw [rpow_one],
       ← rpow_add hMN_pos]
      congr 1; field_simp [hr1.ne']; ring]
    rw [← rpow_mul hMN_pos.le]
    congr 1
    rw [hq'_def, hr'_def]
    field_simp [hq_pos.ne', hq1.ne', hr_pos.ne', hr1.ne']
   have hGN_inner : ∀ t ∈ EN, inner ℂ (GN t) (p0 t f) = ((MN N t ^ (q / r) : ℝ) : ℂ) := fun t ht => by
    have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
    rw [L2.inner_def]
    have hcongr : ∫ x, inner ℂ ((GN t : R3 → ℂ) x) ((p0 t f : R3 → ℂ) x) =
      ∫ x, (((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) := by
     refine integral_congr_ae ?_
     filter_upwards [(hgN_L2 t).coeFn_toLp, hU_ae t] with x h1 h2
     rw [h1, h2, RCLike.inner_apply]
     dsimp only [gN, uN]
     by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
     ·simp only [if_pos hx, map_mul, Complex.conj_ofReal]
      have hsq : U t x * starRingEnd ℂ (U t x) = ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by
       rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc U t x * ((coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) * starRingEnd ℂ (U t x)))
        = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * (U t x * starRingEnd ℂ (U t x)) := by ring
       _ = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
       _ = ((coefN t * (‖U t x‖ ^ (r - 2) * ‖U t x‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
       _ = ((coefN t * ‖U t x‖ ^ r : ℝ) : ℂ) := by
         congr 2
         by_cases h0 : ‖U t x‖ = 0
         ·rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr_pos.ne', zero_mul]
         ·have hpos : 0 < ‖U t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [← rpow_natCast ‖U t x‖ 2, ← rpow_add hpos]
          congr 1; norm_num
     ·simp [if_neg hx, Real.zero_rpow hr_pos.ne']
    rw [hcongr]
    have hofR : (∫ x, ((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) =
      ((∫ x, coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ) := by
     exact Complex.ofRealCLM.integral_comp_comm ((huN_int_r N t).const_mul (coefN t))
    rw [hofR, integral_const_mul, hcoefN_eq t ht]
    congr 1
    rw [show (MN N t) ^ ((q - r) / r) * MN N t = (MN N t) ^ ((q - r) / r) * (MN N t) ^ (1 : ℝ) by
     rw [rpow_one], ← rpow_add hMN_pos]
    congr 1; field_simp [hr_pos.ne']; ring
   have hMN_qr_int : IntegrableOn (fun t => (MN N t) ^ (q / r)) EN volume := by
    have hc : Continuous (fun t => (max (MN N t) εN) ^ (q / r)) :=
     ((hMN_cont N).max continuous_const).rpow_const fun t =>
      Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
    refine ((hc.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1).congr_fun ?_ hEN_m
    intro t ht; dsimp only; rw [max_eq_left ht.2]
   set J : ℝ := ∫ t in EN, (MN N t) ^ (q / r) with hJ_def
   have hJ_nn : 0 ≤ J := integral_nonneg fun t => rpow_nonneg (hMN_nn N t) _
   have hJ_lint : ∫⁻ t in EN, eR ((MN N t) ^ (q / r)) = eR J :=
    (eRi hMN_qr_int
     (of_forall fun t => rpow_nonneg (hMN_nn N t) _)).symm
   rw [hJ_lint, eRp hJ_nn (by positivity),
    ← ENNReal.ofReal_mul hC_pos.le]
   apply ofReal_le_ofReal
   by_cases hJ0 : J = 0
   ·rw [hJ0, Real.zero_rpow (by positivity)]; positivity
   have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
   have hdual_N := hdual EN hEN_m GN hGN_int
   have hGN_norm_eq : ∫⁻ s in EN, (p3 r' (GN s)) ^ q' = eR J := by
    rw [← hJ_lint]
    exact setLIntegral_congr_fun hEN_m hGN_Lr'
   rw [hGN_norm_eq, eRp hJ_nn (by positivity),
    ← ENNReal.ofReal_mul hC_pos.le] at hdual_N
   have hnorm_dual : ‖∫ s in EN, p0 (-s) (GN s)‖ ≤ C * J ^ (1 / q') :=
    (ofReal_le_ofReal_iff (by positivity)).mp hdual_N
   have hJ_le : J ≤ ‖∫ s in EN, p0 (-s) (GN s)‖ * ‖f‖ := by
    have hI_eq : ((J : ℝ) : ℂ) = inner ℂ (∫ s in EN, p0 (-s) (GN s)) f := by
     have h1 : inner ℂ f (∫ s in EN, p0 (-s) (GN s)) =
       ∫ s in EN, inner ℂ f (p0 (-s) (GN s)) := by
      have h0 := ((innerSL ℂ f).integral_comp_comm (p20 hGN_int)).symm
      simpa using h0
     have h2 : inner ℂ (∫ s in EN, p0 (-s) (GN s)) f =
       starRingEnd ℂ (inner ℂ f (∫ s in EN, p0 (-s) (GN s))) := (inner_conj_symm _ _).symm
     rw [h2, h1, ← integral_conj]
     have h3 : (∫ s in EN, starRingEnd ℂ (inner ℂ f (p0 (-s) (GN s)))) =
       ∫ s in EN, inner ℂ (GN s) (p0 s f) := by
      refine integral_congr_ae (of_forall fun s => ?_)
      dsimp only
      rw [inner_conj_symm, p74 (-s), neg_neg]
     have hofR : ((J : ℝ) : ℂ) = ∫ t in EN, (((MN N t) ^ (q / r) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hMN_qr_int).symm
     rw [h3, hofR]
     exact setIntegral_congr_fun hEN_m fun t ht => (hGN_inner t ht).symm
    calc J = ‖((J : ℝ) : ℂ)‖ := by rw [norm_real, norm_of_nonneg hJ_nn]
     _ = ‖inner ℂ (∫ s in EN, p0 (-s) (GN s)) f‖ := by rw [hI_eq]
     _ ≤ ‖∫ s in EN, p0 (-s) (GN s)‖ * ‖f‖ := norm_inner_le_norm _ _
   have hJ_ineq : J ≤ C * J ^ (1 / q') * ‖f‖ :=
    hJ_le.trans (mul_le_mul_of_nonneg_right hnorm_dual (norm_nonneg _))
   have hJ_div : J ^ (1 / q) = J / J ^ (1 / q') := by
    rw [eq_div_iff (rpow_pos_of_pos hJ_pos _).ne', ← rpow_add hJ_pos, hq'_def]
    have : 1 / q + 1 / (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', hq1.ne']; ring
    rw [this, rpow_one]
   rw [hJ_div, div_le_iff₀ (rpow_pos_of_pos hJ_pos _)]
   linarith
  have hpow_lim : ∀ t ∈ Icc (-T) T,
    (p3 r (p0 t f)) ^ q ≤
     atTop.liminf (fun N : ℕ =>
      if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0) := by
   intro t _
   have hL2_eq : p15 r (p0 t f) = ∫⁻ x, eR (‖U t x‖ ^ r) :=
    p37 (hU_ae t)
   have hMN_tendsto : Tendsto (fun N : ℕ => eR (MN N t)) atTop
     (𝓝 (p15 r (p0 t f))) := by
    rw [hL2_eq]
    have hstep : ∀ N : ℕ, eR (MN N t) =
      ∫⁻ x, (if ‖x‖ ≤ (N : ℝ) + 1 then eR (‖U t x‖ ^ r) else 0) := fun N => by
     rw [eRi (huN_int_r N t)
      (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
     refine lintegral_congr fun x => ?_
     dsimp only [uN]
     split_ifs with hx
     ·rfl
     ·simp [Real.zero_rpow hr_pos.ne']
    simp_rw [hstep]
    have hmono : Monotone (fun N : ℕ => fun x : R3 =>
      if ‖x‖ ≤ (N : ℝ) + 1 then eR (‖U t x‖ ^ r) else 0) := by
     intro n m hnm x
     dsimp only
     split_ifs with h1 h2
     ·exact le_rfl
     ·exfalso; apply h2; linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]
     ·exact bot_le
     ·exact le_rfl
    have hmeas : ∀ N : ℕ, Measurable (fun x : R3 =>
      if ‖x‖ ≤ (N : ℝ) + 1 then eR (‖U t x‖ ^ r) else 0) := fun N =>
     (((hU_cont_x t).norm.measurable.pow_const r).ennreal_ofReal).ite
      (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
    have hsup : (fun x => ⨆ N : ℕ, if ‖x‖ ≤ (N : ℝ) + 1 then eR (‖U t x‖ ^ r) else 0) =
      fun x => eR (‖U t x‖ ^ r) := by
     ext x
     apply le_antisymm
     ·exact iSup_le fun N => by split_ifs <;> [exact le_rfl; exact bot_le]
     ·obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      exact le_iSup_of_le N (by rw [if_pos (by linarith)])
    rw [← hsup, lintegral_iSup hmeas hmono]
    exact tendsto_atTop_iSup fun n m hnm => lintegral_mono (hmono hnm)
   by_cases h0 : p15 r (p0 t f) = 0
   ·unfold p3; rw [h0, zero_rpow_of_pos (by positivity),
     zero_rpow_of_pos hq_pos]
    exact bot_le
   have hpos_pow : 0 < p15 r (p0 t f) := pos_iff_ne_zero.mpr h0
   have hev : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ MN N t := by
    obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ eR c < p15 r (p0 t f) := by
     by_cases htop : p15 r (p0 t f) = ⊤
     ·exact ⟨1, one_pos, by rw [htop]; exact ofReal_lt_top⟩
     ·have htr : 0 < (p15 r (p0 t f)).toReal := toReal_pos h0 htop
      refine ⟨(p15 r (p0 t f)).toReal / 2, by linarith, ?_⟩
      conv_rhs => rw [← ofReal_toReal htop]
      exact (ofReal_lt_ofReal_iff htr).mpr (by linarith)
    have h1 : ∀ᶠ N : ℕ in atTop, eR c < eR (MN N t) :=
     hMN_tendsto.eventually (Ioi_mem_nhds hc_lt)
    have h2 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < c :=
     tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hc_pos)
    filter_upwards [h1, h2] with N h1N h2N
    have hcm : c < MN N t := (ofReal_lt_ofReal_iff (by
     by_contra hle; push Not at hle
     rw [ENNReal.ofReal_eq_zero.mpr hle] at h1N
     exact not_lt.mpr bot_le h1N)).mp h1N
    linarith
   have hlim_pow : Tendsto (fun N : ℕ =>
      if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0)
     atTop (𝓝 ((p3 r (p0 t f)) ^ q)) := by
    have h1 : Tendsto (fun N : ℕ => (eR (MN N t)) ^ (q / r)) atTop
      (𝓝 ((p15 r (p0 t f)) ^ (q / r))) :=
     (ENNReal.continuous_rpow_const.tendsto _).comp hMN_tendsto
    have htarget : (p15 r (p0 t f)) ^ (q / r) = (p3 r (p0 t f)) ^ q := by
     unfold p3; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    rw [htarget] at h1
    refine h1.congr' (hev.mono fun N hN => ?_)
    dsimp only
    rw [if_pos hN, eRp (hMN_nn N t) (by positivity)]
   exact hlim_pow.liminf_eq.ge
  have hfatou : ∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q ≤
    atTop.liminf (fun N : ℕ => ∫⁻ t in Icc (-T) T,
     if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0) := by
   refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpow_lim)).trans ?_
   refine lintegral_liminf_le fun N => ?_
   exact (((hMN_cont N).measurable.pow_const (q / r)).ennreal_ofReal).ite
    (measurableSet_le measurable_const (hMN_cont N).measurable) measurable_const
  have hterm_le : ∀ N : ℕ,
    (∫⁻ t in Icc (-T) T,
     if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0) ≤
    (eR C * eR ‖f‖) ^ q := fun N => by
   let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
   have hEN_m : MeasurableSet EN :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
   have heq : (∫⁻ t in Icc (-T) T,
      if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0) =
     ∫⁻ t in EN, eR ((MN N t) ^ (q / r)) := by
    have hind : ∀ t ∈ Icc (-T) T,
      (if 1 / ((N : ℝ) + 1) ≤ MN N t then eR ((MN N t) ^ (q / r)) else 0) =
      EN.indicator (fun t => eR ((MN N t) ^ (q / r))) t := fun t ht => by
     by_cases h : 1 / ((N : ℝ) + 1) ≤ MN N t
     ·rw [if_pos h, Set.indicator_of_mem (show t ∈ EN from ⟨ht, h⟩)]
     ·rw [if_neg h, Set.indicator_of_notMem (fun hmem => h hmem.2)]
    rw [setLIntegral_congr_fun measurableSet_Icc hind, lintegral_indicator hEN_m,
     Measure.restrict_restrict hEN_m, Set.inter_eq_left.mpr (fun _ h => h.1)]
   rw [heq]
   have h1 := ENNReal.rpow_le_rpow (hN_bound N) hq_pos.le
   rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
  have hlim_le : ∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q ≤
    (eR C * eR ‖f‖) ^ q :=
   hfatou.trans (Filter.liminf_le_of_frequently_le' (of_forall hterm_le).frequently)
  have hroot := ENNReal.rpow_le_rpow hlim_le (by positivity : 0 ≤ 1 / q)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
 intro f
 have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hex_seq : ∀ n : ℕ, ∃ ψ : SchwartzMap R3 ℂ,
   dist (ψ.toLp 2 volume) f < 1 / ((n : ℝ) + 1) := fun n => by
  have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3))) := hdense f
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨ψ, by rwa [dist_comm] at hdist⟩
 choose ψ hψ using hex_seq
 have hψ_lim : Tendsto (fun n : ℕ => (ψ n).toLp 2 volume) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => (hψ n).trans_le ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
 have hpt_lsc : ∀ t, (p3 r (p0 t f)) ^ q ≤
   atTop.liminf (fun n => (p3 r (p0 t ((ψ n).toLp 2 volume))) ^ q) := fun t => by
  have ht_lim : Tendsto (fun n => p0 t ((ψ n).toLp 2 volume)) atTop (𝓝 (p0 t f)) :=
   ((p0 t).continuous.tendsto f).comp hψ_lim
  have h1 := ENNReal.rpow_le_rpow (p122 hr_pos ht_lim) hq_pos.le
  refine h1.trans_eq ?_
  exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ q)
   (fun a b hab => ENNReal.rpow_le_rpow hab hq_pos.le)
   (fun n => p3 r (p0 t ((ψ n).toLp 2 volume)))
   ENNReal.continuous_rpow_const.continuousAt)
 have hfatou : ∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q ≤
   atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (p3 r (p0 t ((ψ n).toLp 2 volume))) ^ q) := by
  refine (lintegral_mono hpt_lsc).trans ?_
  refine lintegral_liminf_le fun n => ?_
  exact (p23 hr_pos (p30 _).stronglyMeasurable).pow_const q
 have hseq_bdd : ∀ n : ℕ,
   ∫⁻ t in Icc (-T) T, (p3 r (p0 t ((ψ n).toLp 2 volume))) ^ q ≤
    (eR C * eR ‖(ψ n).toLp 2 volume‖) ^ q := fun n => by
  have h1 := ENNReal.rpow_le_rpow (hschwartz (ψ n)) hq_pos.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
 have hrhs_lim : Tendsto (fun n : ℕ => (eR C * eR ‖(ψ n).toLp 2 volume‖) ^ q)
   atTop (𝓝 ((eR C * eR ‖f‖) ^ q)) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hψ_lim.norm
  have h2 : Tendsto (fun n : ℕ => eR C * eR ‖(ψ n).toLp 2 volume‖)
    atTop (𝓝 (eR C * eR ‖f‖)) :=
   ENNReal.Tendsto.const_mul h1 (Or.inr (ofReal_ne_top (r := C)))
  exact (ENNReal.continuous_rpow_const.tendsto _).comp h2
 have hle_q : ∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q ≤
   (eR C * eR ‖f‖) ^ q := by
  calc ∫⁻ t in Icc (-T) T, (p3 r (p0 t f)) ^ q
    ≤ atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (p3 r (p0 t ((ψ n).toLp 2 volume))) ^ q) := hfatou
   _ ≤ atTop.liminf (fun n => (eR C * eR ‖(ψ n).toLp 2 volume‖) ^ q) :=
     Filter.liminf_le_liminf (of_forall hseq_bdd)
   _ = (eR C * eR ‖f‖) ^ q := hrhs_lim.liminf_eq
 have hroot := ENNReal.rpow_le_rpow hle_q (by positivity : 0 ≤ 1 / q)
 rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
lemma p143 {q₁ r₁ q₂ r₂ : ℝ}
  (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
  (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2) :
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (E : Set ℝ), MeasurableSet E →
   ∀ (F : ℝ → p8), IntegrableOn F E volume →
    (∫⁻ t in Icc (-T) T,
     (p3 r₁ (p0 t (∫ s in E, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
     eR C *
      (∫⁻ s in E, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
 obtain ⟨C₁, hC₁_pos, hhom⟩ := p68 hq₁ hr₁ hadm₁
 obtain ⟨C₂, hC₂_pos, hdual⟩ := p146 hq₂ hr₂ hadm₂
 refine ⟨C₁ * C₂, by positivity, fun T hT E hE F hF => ?_⟩
 calc (∫⁻ t in Icc (-T) T,
     (p3 r₁ (p0 t (∫ s in E, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁)
   ≤ eR C₁ * eR ‖∫ s in E, p0 (-s) (F s)‖ :=
    hhom T hT (∫ s in E, p0 (-s) (F s))
  _ ≤ eR C₁ * (eR C₂ *
     (∫⁻ s in E, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1)))) :=
    mul_le_mul' le_rfl (hdual E hE F hF)
  _ = eR (C₁ * C₂) *
     (∫⁻ s in E, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
    rw [← mul_assoc, ENNReal.ofReal_mul hC₁_pos.le]
lemma p75 {q₁ r₁ q₂ r₂ : ℝ}
  (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
  (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
  (hck : q₂ / (q₂ - 1) < q₁) :
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → p8), IntegrableOn F (Icc 0 T) volume →
   (∫⁻ t in Icc 0 T,
    (p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
    eR C *
     (∫⁻ s in Icc 0 T, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
 have hq₁_pos : 0 < q₁ := by linarith
 have hr₁_pos : 0 < r₁ := by linarith
 have hq₂_pos : 0 < q₂ := by linarith
 have hq₂1 : 0 < q₂ - 1 := by linarith
 have hr₂1 : 0 < r₂ - 1 := by linarith
 set p : ℝ := q₂ / (q₂ - 1) with hp_def
 set r₂' : ℝ := r₂ / (r₂ - 1) with hr₂'_def
 have hp_ge1 : 1 ≤ p := by rw [hp_def, one_le_div hq₂1]; linarith
 have hp_pos : 0 < p := by positivity
 have hr₂'_pos : 0 < r₂' := by positivity
 obtain ⟨A, hA_pos, hunres⟩ := p143 hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂
 set K : ℝ := A * (2 : ℝ) ^ (-(1 / p)) / (1 - (2 : ℝ) ^ (-(1 / p - 1 / q₁)))
 have hK_pos : 0 < K := by
  dsimp only [K]
  have hsub : 0 < 1 - (2 : ℝ) ^ (-(1 / p - 1 / q₁)) := by
   have hexp : -(1 / p - 1 / q₁) < 0 := by
    have := one_div_lt_one_div_of_lt hp_pos hck; linarith
   linarith [rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hexp]
  positivity
 refine ⟨K, hK_pos, fun T hT F hF_int => ?_⟩
 classical
 by_cases htop : (∫⁻ s in Icc 0 T, (p3 r₂' (F s)) ^ p) ^ (1 / p) = ⊤
 ·rw [htop, ENNReal.mul_top (ofReal_pos.mpr hK_pos).ne']; exact le_top
 have hpow_ne_top : ∫⁻ s in Icc 0 T, (p3 r₂' (F s)) ^ p ≠ ⊤ := by
  intro h; apply htop; rw [h, top_rpow_of_pos (by positivity)]
 let F₀ : ℝ → p8 := hF_int.aestronglyMeasurable.mk F
 have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae : F =ᵐ[volume.restrict (Icc 0 T)] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
 let w : ℝ → ℝ := fun s => (p3 r₂' (F₀ s)).toReal
 have hw_m : Measurable w := (p23 hr₂'_pos hF₀_sm).ennreal_toReal
 have hw_nn : ∀ s, 0 ≤ w s := fun _ => toReal_nonneg
 have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict (Icc 0 T), p3 r₂' (F₀ s) ≠ ⊤ := by
  have hfin : ∫⁻ s in Icc 0 T, (p3 r₂' (F₀ s)) ^ p < ⊤ := by
   have heq : ∫⁻ s in Icc 0 T, (p3 r₂' (F₀ s)) ^ p =
     ∫⁻ s in Icc 0 T, (p3 r₂' (F s)) ^ p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF₀_ae] with s hs; rw [hs]
   rw [heq]; exact hpow_ne_top.lt_top
  have hae := ae_lt_top ((p23 hr₂'_pos hF₀_sm).pow_const p) hfin.ne
  filter_upwards [hae] with s hs htop_s
  rw [htop_s, top_rpow_of_pos hp_pos] at hs
  exact lt_irrefl ⊤ hs
 have hw_eq_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), eR (w s) = p3 r₂' (F s) := by
  filter_upwards [hF₀_ae, hL2_ae_ne_top] with s hFs hne
  dsimp only [w]; rw [hFs, ofReal_toReal hne]
 have hw_int : IntegrableOn (fun s => (w s) ^ p) (Icc 0 T) volume := by
  refine ⟨(hw_m.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hcongr : ∫⁻ s in Icc 0 T, eR ((w s) ^ p) =
    ∫⁻ s in Icc 0 T, (p3 r₂' (F s)) ^ p := by
   refine lintegral_congr_ae ?_
   filter_upwards [hw_eq_ae] with s hs
   rw [← eRp (hw_nn s) hp_pos.le, hs]
  rw [hcongr]
  exact hpow_ne_top.lt_top
 set M : ℝ := ∫ s in Icc 0 T, (w s) ^ p with hM_def
 have hM_nn : 0 ≤ M := integral_nonneg fun s => rpow_nonneg (hw_nn s) _
 by_cases hM0 : M = 0
 ·have hwp_ae0 : (fun s => (w s) ^ p) =ᵐ[volume.restrict (Icc 0 T)] 0 :=
   (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hw_nn s) _) hw_int).mp hM0
  have hF_ae0 : ∀ᵐ s ∂volume.restrict (Icc 0 T), F s = 0 := by
   filter_upwards [hwp_ae0, hw_eq_ae] with s hs hws
   simp only [Pi.zero_apply] at hs
   have hw0 : w s = 0 := by
    by_contra hne
    have hpos : 0 < w s := lt_of_le_of_ne (hw_nn s) (Ne.symm hne)
    exact (rpow_pos_of_pos hpos p).ne' hs
   rw [hw0, ENNReal.ofReal_zero] at hws
   exact (p105 hr₂'_pos (F s)).mp hws.symm
  have hzero_int : ∀ t ∈ Icc 0 T, (∫ s in Icc 0 t, p0 (-s) (F s)) = 0 := fun t ht => by
   have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
   have h0 : ∀ᵐ s ∂volume.restrict (Icc 0 t), p0 (-s) (F s) = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF_ae0] with s hs
    rw [hs, map_zero]
   rw [integral_congr_ae h0, integral_zero]
  have hzero_lhs : (∫⁻ t in Icc 0 T,
    (p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) = 0 := by
   have heq : ∀ t ∈ Icc 0 T,
     (p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) ^ q₁ = 0 := fun t ht => by
    rw [hzero_int t ht, map_zero, p127 hr₁_pos, zero_rpow_of_pos hq₁_pos]
   rw [setLIntegral_congr_fun measurableSet_Icc heq, lintegral_zero,
    zero_rpow_of_pos (by positivity)]
  rw [hzero_lhs]; exact bot_le
 have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
 let Op : Set ℝ → ℝ → ℝ≥0∞ := fun E t =>
  p3 r₁ (p0 t (∫ s in E, p0 (-s) (F s)))
 let Op_ret : ℝ → ℝ≥0∞ := fun t =>
  p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))
 have hOp_m : ∀ E, MeasurableSet E → Measurable (Op E) := fun E _ =>
  p23 hr₁_pos (p30 _).stronglyMeasurable
 have hOp_bdd : ∀ E, MeasurableSet E → E ⊆ Icc 0 T →
   (∫⁻ t in Icc 0 T, (Op E t) ^ q₁) ^ (1 / q₁) ≤
    eR A * (∫⁻ s in E, eR ((w s) ^ p)) ^ (1 / p) := by
  intro E hE hE_sub
  have hF_E : IntegrableOn F E volume := hF_int.mono_set hE_sub
  have h1 := hunres T hT E hE F hF_E
  have hsub_t : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) le_rfl
  have h2 : (∫⁻ t in Icc 0 T, (Op E t) ^ q₁) ^ (1 / q₁) ≤
    (∫⁻ t in Icc (-T) T, (Op E t) ^ q₁) ^ (1 / q₁) :=
   ENNReal.rpow_le_rpow (lintegral_mono_set hsub_t) (by positivity)
  have hcongr : ∫⁻ s in E, (p3 r₂' (F s)) ^ p =
    ∫⁻ s in E, eR ((w s) ^ p) := by
   refine lintegral_congr_ae ?_
   filter_upwards [ae_restrict_of_ae_restrict_of_subset hE_sub hw_eq_ae] with s hs
   rw [← hs, eRp (hw_nn s) hp_pos.le]
  rw [hcongr] at h1
  exact h2.trans h1
 have hsplit : ∀ t ∈ Icc 0 T,
   let M0 := ∫ s in Icc 0 T, (w s) ^ p
   let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M0
   Op_ret t ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
    if Φ t ∈ p16 k j then
     Op {s ∈ Icc 0 T | Φ s ∈ p50 k j} t else 0 := by
  intro t ht
  dsimp only
  let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
   have hI : IntervalIntegrable (fun r => (w r) ^ p) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
   have hc := (intervalIntegral.continuousOn_primitive_interval' (a := 0) hI left_mem_uIcc).div_const M
   rw [Set.uIcc_of_le hT.le] at hc
   refine hc.congr fun s hs => ?_
   dsimp only [Φ]
   rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc (x := 0) (y := s)]
  have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
   intro s₁ hs₁ s₂ hs₂ hle
   dsimp only [Φ]
   apply div_le_div_of_nonneg_right _ hM_pos.le
   exact setIntegral_mono_set (hw_int.mono_set (Icc_subset_Icc le_rfl hs₂.2))
    (of_forall fun r => rpow_nonneg (hw_nn r) _)
    (of_forall (Icc_subset_Icc le_rfl hle))
  have hΦ_bounds : ∀ s ∈ Icc 0 T, 0 ≤ Φ s ∧ Φ s ≤ 1 := fun s hs => by
   constructor
   ·exact div_nonneg (integral_nonneg fun r => rpow_nonneg (hw_nn r) _) hM_pos.le
   ·rw [div_le_one hM_pos]
    exact setIntegral_mono_set hw_int (of_forall fun r => rpow_nonneg (hw_nn r) _)
     (of_forall (Icc_subset_Icc le_rfl hs.2))
  let S_lt : Set ℝ := {s ∈ Icc 0 T | Φ s < Φ t}
  let S_eq : Set ℝ := {s ∈ Icc 0 t | Φ s = Φ t}
  have hS_lt_sub : S_lt ⊆ Icc 0 t := by
   intro s ⟨hs, hlt⟩
   refine ⟨hs.1, ?_⟩
   by_contra hgt; push Not at hgt
   exact not_le.mpr hlt (hΦ_mono ht hs hgt.le)
  have hIcc_eq : Icc 0 t = S_lt ∪ S_eq := by
   ext s
   constructor
   ·intro hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rcases lt_or_eq_of_le (hΦ_mono hsT ht hs.2) with hlt | heq
    ·exact Or.inl ⟨hsT, hlt⟩
    ·exact Or.inr ⟨hs, heq⟩
   ·rintro (h | h)
    ·exact hS_lt_sub h
    ·exact h.1
  have hS_eq_F0 : ∀ᵐ s ∂volume.restrict S_eq, F s = 0 := by
   have hS_eq_ne : S_eq.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
   have hS_eq_bdd : BddBelow S_eq := ⟨0, fun s hs => hs.1.1⟩
   have hS_eq_closed : IsClosed S_eq := by
    have hc' : ContinuousOn Φ (Icc 0 t) := hΦ_cont.mono (Icc_subset_Icc le_rfl ht.2)
    exact hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
   set t₀ : ℝ := sInf S_eq
   have ht₀_in : t₀ ∈ S_eq := hS_eq_closed.csInf_mem hS_eq_ne hS_eq_bdd
   have hS_eq_sub : S_eq ⊆ Icc t₀ t := fun s hs => ⟨csInf_le hS_eq_bdd hs, hs.1.2⟩
   have hint_t₀t : ∫ s in Icc t₀ t, (w s) ^ p = 0 := by
    have hI : IntervalIntegrable (fun r => (w r) ^ p) volume 0 T :=
     (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
    have hadd := intervalIntegral.integral_add_adjacent_intervals
     (hI.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (Set.mem_uIcc_of_le ht₀_in.1.1 (ht₀_in.1.2.trans ht.2))))
     (hI.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le ht₀_in.1.1 (ht₀_in.1.2.trans ht.2))
      (Set.mem_uIcc_of_le ht.1 ht.2)))
    rw [intervalIntegral.integral_of_le ht₀_in.1.1, intervalIntegral.integral_of_le ht₀_in.1.2,
     intervalIntegral.integral_of_le ht.1,
     ← integral_Icc_eq_integral_Ioc (x := 0) (y := t₀),
     ← integral_Icc_eq_integral_Ioc (x := t₀) (y := t),
     ← integral_Icc_eq_integral_Ioc (x := 0) (y := t)] at hadd
    have heq_int : ∫ r in Icc 0 t₀, (w r) ^ p = ∫ r in Icc 0 t, (w r) ^ p := by
     have := ht₀_in.2
     dsimp only [Φ] at this
     exact (div_left_inj' hM_pos.ne').mp this
    linarith
   have hwp_0 : (fun s => (w s) ^ p) =ᵐ[volume.restrict (Icc t₀ t)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hw_nn s) _)
     (hw_int.mono_set (Icc_subset_Icc ht₀_in.1.1 ht.2))).mp hint_t₀t
   have hsub_T : S_eq ⊆ Icc 0 T := fun s hs => ⟨hs.1.1, hs.1.2.trans ht.2⟩
   filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_eq_sub hwp_0,
    ae_restrict_of_ae_restrict_of_subset hsub_T hw_eq_ae] with s hs hws
   simp only [Pi.zero_apply] at hs
   have hw0 : w s = 0 := by
    by_contra hne
    have hpos : 0 < w s := lt_of_le_of_ne (hw_nn s) (Ne.symm hne)
    exact (rpow_pos_of_pos hpos p).ne' hs
   rw [hw0, ENNReal.ofReal_zero] at hws
   exact (p105 hr₂'_pos (F s)).mp hws.symm
  have hS_lt_m : MeasurableSet S_lt := by
   obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hΦ_cont (Iio (Φ t)) isOpen_Iio
   have heq : S_lt = Icc 0 T ∩ U := by
    ext s; simp only [S_lt, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hmem := Set.ext_iff.mp hU_eq s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hmem
    tauto
   rw [heq]
   exact measurableSet_Icc.inter hU_open.measurableSet
  have hS_eq_m : MeasurableSet S_eq := by
   have hc' : ContinuousOn Φ (Icc 0 t) := hΦ_cont.mono (Icc_subset_Icc le_rfl ht.2)
   exact (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet
  have hint_eq_Slt : ∫ s in Icc 0 t, p0 (-s) (F s) = ∫ s in S_lt, p0 (-s) (F s) := by
   have hdisj : Disjoint S_lt S_eq := Set.disjoint_left.mpr fun s h1 h2 => (ne_of_lt h1.2) h2.2
   rw [hIcc_eq, setIntegral_union hdisj hS_eq_m
    (p20 (hF_int.mono_set (fun s hs => hs.1)))
    (p20 (hF_int.mono_set (fun s hs => ⟨hs.1.1, hs.1.2.trans ht.2⟩)))]
   have h0 : ∫ s in S_eq, p0 (-s) (F s) = 0 := by
    have hae : ∀ᵐ s ∂volume.restrict S_eq, p0 (-s) (F s) = 0 := by
     filter_upwards [hS_eq_F0] with s hs; rw [hs, map_zero]
    rw [integral_congr_ae hae, integral_zero]
   rw [h0, add_zero]
  let Eset : ℕ → ℕ → Set ℝ := fun k j => {s ∈ Icc 0 T | Φ s ∈ p50 k j}
  have hEset_m : ∀ k j, MeasurableSet (Eset k j) := fun k j => by
   have hIco : p50 k j = Ico ((2 * j : ℝ) / (2 : ℝ) ^ (k + 1)) ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)) := rfl
   have h1 : IsClosed (Ici ((2 * j : ℝ) / (2 : ℝ) ^ (k + 1))) := isClosed_Ici
   have h2 : IsOpen (Iio ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1))) := isOpen_Iio
   have hc1 : MeasurableSet {s ∈ Icc 0 T | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ Φ s} :=
    (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc h1).measurableSet
   obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hΦ_cont (Iio ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1))) h2
   have hc2 : MeasurableSet {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} := by
    have heq : {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} = Icc 0 T ∩ U := by
     ext s; have hmem := Set.ext_iff.mp hU_eq s
     simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hmem ⊢
     tauto
    rw [heq]; exact measurableSet_Icc.inter hU_open.measurableSet
   have heq : Eset k j = {s ∈ Icc 0 T | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ Φ s} ∩
     {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} := by
    ext s; simp only [Eset, p50, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
   rw [heq]; exact hc1.inter hc2
  let termL2 : ℕ → p8 := fun k =>
   ∑ j ∈ Finset.range (2 ^ k),
    if Φ t ∈ p16 k j then ∫ s in Eset k j, p0 (-s) (F s) else 0
  let partialL2 : ℕ → p8 := fun N => ∑ k ∈ Finset.range N, termL2 k
  have hpartial_tendsto : Tendsto partialL2 atTop (𝓝 (∫ s in S_lt, p0 (-s) (F s))) := by
   let BN : ℕ → Set ℝ := fun N =>
    ⋃ k ∈ Finset.range N, ⋃ j ∈ Finset.range (2 ^ k),
     if Φ t ∈ p16 k j then Eset k j else ∅
   have hBN_sub : ∀ N, BN N ⊆ S_lt := fun N s hs => by
    simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
    obtain ⟨k, _, j, hj, hmem⟩ := hs
    split_ifs at hmem with hR
    ·refine ⟨hmem.1, lt_of_lt_of_le hmem.2.2 hR.1⟩
    ·exact False.elim hmem
   have hdisj_all : ∀ k₁ j₁ k₂ j₂, j₁ < 2 ^ k₁ → j₂ < 2 ^ k₂ →
     Φ t ∈ p16 k₁ j₁ → Φ t ∈ p16 k₂ j₂ →
     (k₁ ≠ k₂ ∨ j₁ ≠ j₂) → Disjoint (Eset k₁ j₁) (Eset k₂ j₂) := by
    intro k₁ j₁ k₂ j₂ hj₁ hj₂ hR₁ hR₂ hne
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    have hlt : Φ s < Φ t := lt_of_lt_of_le hs₁.2.2 hR₁.1
    obtain ⟨p, _, hp_uniq⟩ := p73 (hΦ_bounds s hs₁.1).1 hlt (hΦ_bounds t ht).2
    have h1 : (⟨k₁, ⟨j₁, hj₁⟩⟩ : Σ k : ℕ, Fin (2 ^ k)) = p := hp_uniq _ ⟨hs₁.2, hR₁⟩
    have h2 : (⟨k₂, ⟨j₂, hj₂⟩⟩ : Σ k : ℕ, Fin (2 ^ k)) = p := hp_uniq _ ⟨hs₂.2, hR₂⟩
    have heq := h1.trans h2.symm
    rcases hne with hk | hj
    ·exact hk (congrArg Sigma.fst heq)
    ·cases heq; exact hj rfl
   have hpartial_eq : ∀ N, partialL2 N = ∫ s in BN N, p0 (-s) (F s) := fun N => by
    have hint_E : ∀ k j, IntegrableOn (fun s => p0 (-s) (F s)) (Eset k j) volume := fun k j =>
     p20 (hF_int.mono_set fun _ h => h.1)
    have hsum_ind : ∀ s, (BN N).indicator (fun s => p0 (-s) (F s)) s =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ p16 k j then (Eset k j).indicator (fun s => p0 (-s) (F s)) s else 0 := by
     intro s
     by_cases hs : s ∈ BN N
     ·rw [Set.indicator_of_mem hs]
      simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
      obtain ⟨k₀, hk₀, j₀, hj₀, hmem₀⟩ := hs
      have hR₀ : Φ t ∈ p16 k₀ j₀ := by
       by_contra h; rw [if_neg h] at hmem₀; exact hmem₀
      rw [if_pos hR₀] at hmem₀
      rw [Finset.sum_eq_single k₀]
      ·rw [Finset.sum_eq_single j₀]
       ·rw [if_pos hR₀, Set.indicator_of_mem hmem₀]
       ·intro j hj hne
        split_ifs with hR
        ·exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (hdisj_all k₀ j₀ k₀ j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inr hne.symm)) hmem₀) _
        ·rfl
       ·intro h; exact False.elim (h (Finset.mem_range.mpr hj₀))
      ·intro k hk hne
       refine Finset.sum_eq_zero fun j hj => ?_
       split_ifs with hR
       ·exact Set.indicator_of_notMem
         (Set.disjoint_left.mp (hdisj_all k₀ j₀ k j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inl hne.symm)) hmem₀) _
       ·rfl
      ·intro h; exact False.elim (h (Finset.mem_range.mpr hk₀))
     ·rw [Set.indicator_of_notMem hs]
      symm
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with hR
      ·refine Set.indicator_of_notMem (fun hmem => hs ?_) _
       simp only [BN, Set.mem_iUnion, Finset.mem_range]
       exact ⟨k, Finset.mem_range.mp hk, j, Finset.mem_range.mp hj, by rw [if_pos hR]; exact hmem⟩
      ·rfl
    have hBN_m : MeasurableSet (BN N) :=
     MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
      MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => by
       split_ifs <;> [exact hEset_m k j; exact MeasurableSet.empty]
    rw [← integral_indicator hBN_m]
    simp_rw [hsum_ind]
    rw [integral_finsetSum]
    ·refine Finset.sum_congr rfl fun k _ => ?_
     dsimp only [termL2]
     rw [integral_finsetSum]
     ·refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      ·exact (integral_indicator (hEset_m k j)).symm
      ·exact (integral_zero ℝ p8).symm
     ·intro j _
      split_ifs
      ·exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
      ·exact integrable_zero _ _ _
    ·intro k _
     refine integrable_finsetSum _ fun j _ => ?_
     split_ifs
     ·exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
     ·exact integrable_zero _ _ _
   have hBN_m : ∀ N, MeasurableSet (BN N) := fun N =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
     MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => by
      split_ifs <;> [exact hEset_m k j; exact MeasurableSet.empty]
   have hpartial_fun : partialL2 = fun N => ∫ s, (BN N).indicator (fun s => p0 (-s) (F s)) s := by
    ext N; rw [hpartial_eq N, integral_indicator (hBN_m N)]
   rw [hpartial_fun, ← integral_indicator hS_lt_m]
   refine tendsto_integral_of_dominated_convergence
    (fun s => (Icc 0 T).indicator (fun s => ‖F s‖) s)
    (fun N => ((integrable_indicator_iff (hBN_m N)).mpr
     (p20 (hF_int.mono_set fun s hs => (hBN_sub N hs).1))).aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Icc).mpr hF_int.norm)
    (fun N => of_forall fun s => ?_)
    (of_forall fun s => ?_)
   ·by_cases hs : s ∈ BN N
    ·rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hBN_sub N hs).1, (p0 (-s)).norm_map]
    ·rw [Set.indicator_of_notMem hs, norm_zero]
     exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
   ·by_cases hs : s ∈ S_lt
    ·obtain ⟨⟨k₀, ⟨j₀, hj₀⟩⟩, ⟨hL₀, hR₀⟩, _⟩ :=
      p73 (hΦ_bounds s hs.1).1 hs.2 (hΦ_bounds t ht).2
     refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀ + 1, fun N hN => ?_⟩)
     have hmem : s ∈ BN N := by
      simp only [BN, Set.mem_iUnion, Finset.mem_range]
      exact ⟨k₀, by omega, j₀, hj₀, by rw [if_pos hR₀]; exact ⟨hs.1, hL₀⟩⟩
     dsimp only
     rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
    ·refine tendsto_const_nhds.congr fun N => ?_
     rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hBN_sub N h))]
  have ht_lim : Tendsto (fun N => p0 t (partialL2 N)) atTop
    (𝓝 (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) := by
   rw [hint_eq_Slt]
   exact ((p0 t).continuous.tendsto _).comp hpartial_tendsto
  have hlsc := p122 hr₁_pos ht_lim
  have hbound_N : ∀ N : ℕ, p3 r₁ (p0 t (partialL2 N)) ≤
    ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
     if Φ t ∈ p16 k j then Op (Eset k j) t else 0 := fun N => by
   dsimp only [partialL2, termL2]
   rw [map_sum]
   calc p3 r₁ (∑ k ∈ Finset.range N, p0 t (∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ p16 k j then ∫ s in Eset k j, p0 (-s) (F s) else 0))
     ≤ ∑ k ∈ Finset.range N, p3 r₁ (p0 t (∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ p16 k j then ∫ s in Eset k j, p0 (-s) (F s) else 0)) :=
      p92 (by linarith) _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ p16 k j then Op (Eset k j) t else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [map_sum]
      refine (p92 (by linarith) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs
      ·exact le_rfl
      ·rw [map_zero, p127 hr₁_pos]
    _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ p16 k j then Op (Eset k j) t else 0 :=
      ENNReal.sum_le_tsum _
  exact hlsc.trans (Filter.liminf_le_of_frequently_le' (of_forall hbound_N).frequently)
 have hck_res := p185 hp_ge1 hck hT hA_pos hw_m hw_nn hw_int hM_pos hOp_m hOp_bdd hsplit
 refine hck_res.trans_eq ?_
 congr 2
 refine lintegral_congr_ae ?_
 filter_upwards [hw_eq_ae] with s hs
 rw [← hs, eRp (hw_nn s) hp_pos.le]
noncomputable def p51 : p8 →L[ℝ] p8 :=
 Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure R3)
lemma p139 (f : p8) :
  (p51 f : R3 → ℂ) =ᵐ[volume] fun x => starRingEnd ℂ ((f : R3 → ℂ) x) :=
 Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' f
lemma p147 {r : ℝ} (f : p8) : p3 r (p51 f) = p3 r f := by
 unfold p3 p15
 congr 1
 refine lintegral_congr_ae ?_
 filter_upwards [p139 f] with x hx
 rw [hx, Complex.norm_conj]
lemma p154 (ψ : SchwartzMap R3 ℂ) (ξ : R3) :
  𝓕 (fun x => starRingEnd ℂ (ψ x)) ξ = starRingEnd ℂ (𝓕 (ψ : R3 → ℂ) (-ξ)) := by
 rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
 refine integral_congr_ae (of_forall fun x => ?_)
 simp only [Circle.smul_def, smul_eq_mul, map_mul]
 congr 1
 rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
 congr 1
 rw [inner_neg_right, neg_neg]
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring
lemma p83 {t : ℝ} {f g : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
  (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume)
  (hg_eq : ∀ ξ, g ξ = p4 t ξ * 𝓕 f ξ) :
  (p0 t (hf2.toLp f) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hF_ae := p64 hf1 hf2
 have hm_eq : p9 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) = hg2.toLp g := by
  apply Lp.ext
  filter_upwards [p24 t _, hF_ae, hg2.coeFn_toLp] with ξ h1 h2 h3
  rw [h1, h2, h3, hg_eq]
 have hsch : p0 t (hf2.toLp f) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
  rw [← hm_eq]; rfl
 rw [hsch]
 exact p32 hg1 hg2
lemma p163 {g₁ g₂ : R3 → ℂ} (hg : ∀ ξ, g₂ ξ = starRingEnd ℂ (g₁ (-ξ))) (x : R3) :
  𝓕⁻ g₂ x = starRingEnd ℂ (𝓕⁻ g₁ x) := by
 rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj,
  ← integral_neg_eq_self (fun ξ : R3 => fourierChar (inner ℝ ξ x) • g₂ ξ) volume]
 refine integral_congr_ae (of_forall fun ξ => ?_)
 simp only [Circle.smul_def, smul_eq_mul, map_mul, hg, neg_neg]
 congr 1
 rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
 congr 1
 rw [inner_neg_left]
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring
lemma p140 (t : ℝ) (ψ : SchwartzMap R3 ℂ) :
  p51 (p0 t (ψ.toLp 2 volume)) = p0 (-t) (p51 (ψ.toLp 2 volume)) := by
 let ψc : R3 → ℂ := fun x => starRingEnd ℂ (ψ x)
 have hψc1 : Integrable ψc volume :=
  ψ.integrable.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable ψ.integrable.aestronglyMeasurable)
   (of_forall fun x => (Complex.norm_conj (ψ x)).le)
 have hψc_ae : (p51 (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] ψc := by
  filter_upwards [p139 (ψ.toLp 2 volume), SchwartzMap.coeFn_toLp ψ 2 volume] with x h1 h2
  exact h1.trans (congrArg (starRingEnd ℂ) h2)
 have hψc2 : MemLp ψc 2 volume := (Lp.memLp (p51 (ψ.toLp 2 volume))).ae_eq hψc_ae
 have hψ_eq : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp (ψ : R3 → ℂ) := by
  apply Lp.ext
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume, (ψ.memLp 2 volume).coeFn_toLp] with x h1 h2
  exact h1.trans h2.symm
 have hconj_eq : p51 (ψ.toLp 2 volume) = hψc2.toLp ψc := by
  apply Lp.ext
  filter_upwards [hψc_ae, hψc2.coeFn_toLp] with x h1 h2
  exact h1.trans h2.symm
 let g₁ : R3 → ℂ := fun ξ => p4 t ξ * 𝓕 (ψ : R3 → ℂ) ξ
 let g₂ : R3 → ℂ := fun ξ => p4 (-t) ξ * 𝓕 ψc ξ
 have hF_eq : ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) = 𝓕 (ψ : R3 → ℂ) := SchwartzMap.fourier_coe ψ
 have hF1 : Integrable (𝓕 (ψ : R3 → ℂ)) volume := hF_eq ▸ (𝓕 ψ).integrable
 have hF2 : MemLp (𝓕 (ψ : R3 → ℂ)) 2 volume := hF_eq ▸ (𝓕 ψ).memLp 2 volume
 have hg₁_norm : ∀ ξ, ‖g₁ ξ‖ ≤ ‖𝓕 (ψ : R3 → ℂ) ξ‖ := fun ξ =>
  ((norm_mul (p4 t ξ) (𝓕 (ψ : R3 → ℂ) ξ)).trans
   ((congrArg (· * ‖𝓕 (ψ : R3 → ℂ) ξ‖) (p11 t ξ)).trans (one_mul _))).le
 have hg₁_int : Integrable g₁ volume :=
  hF1.norm.mono' ((p10 t).aestronglyMeasurable.mul hF1.aestronglyMeasurable)
   (of_forall hg₁_norm)
 have hg₁_L2 : MemLp g₁ 2 volume :=
  hF2.mono ((p10 t).aestronglyMeasurable.mul hF2.aestronglyMeasurable)
   (of_forall hg₁_norm)
 have hsm_neg : ∀ s ξ, p4 s (-ξ) = p4 s ξ := fun s ξ => by
  unfold p4; rw [norm_neg]
 have hg₂_eq : ∀ ξ : R3, g₂ ξ = starRingEnd ℂ (g₁ (-ξ)) := fun ξ =>
  (congrArg₂ (· * ·) ((hsm_neg (-t) ξ).symm.trans (p144 t (-ξ)).symm)
   (p154 ψ ξ)).trans
    (map_mul (starRingEnd ℂ) (p4 t (-ξ)) (𝓕 (ψ : R3 → ℂ) (-ξ))).symm
 have hg₂_int : Integrable g₂ volume := by
  have h1 : Integrable (fun ξ => g₁ (-ξ)) volume :=
   ((Measure.measurePreserving_neg (volume : Measure R3)).integrable_comp_emb
    (MeasurableEquiv.neg R3).measurableEmbedding).mpr hg₁_int
  exact (h1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable)
   (of_forall fun ξ => (Complex.norm_conj (g₁ (-ξ))).le)).congr
    (of_forall fun ξ => (hg₂_eq ξ).symm)
 have hg₂_L2 : MemLp g₂ 2 volume := by
  have h1 := hg₁_L2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact (h1.mono (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable)
   (of_forall fun ξ => (Complex.norm_conj (g₁ (-ξ))).le)).ae_eq
    (of_forall fun ξ => (hg₂_eq ξ).symm)
 have hLHS_ae := p83 ψ.integrable (ψ.memLp 2 volume) hg₁_int hg₁_L2 (fun _ => rfl)
 have hRHS_ae := p83 hψc1 hψc2 hg₂_int hg₂_L2 (fun _ => rfl)
 refine (congrArg (fun u => p51 (p0 t u)) hψ_eq).trans ?_
 refine (?_ : p51 (p0 t ((ψ.memLp 2 volume).toLp (ψ : R3 → ℂ))) =
   p0 (-t) (hψc2.toLp ψc)).trans (congrArg (p0 (-t)) hconj_eq.symm)
 apply Lp.ext
 filter_upwards [p139 (p0 t ((ψ.memLp 2 volume).toLp (ψ : R3 → ℂ))), hLHS_ae, hRHS_ae] with x h1 h2 h3
 exact (h1.trans (congrArg (starRingEnd ℂ) h2)).trans ((p163 hg₂_eq x).symm.trans h3.symm)
lemma p148 (t : ℝ) (f : p8) :
  p51 (p0 t f) = p0 (-t) (p51 f) := by
 have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hcont₁ : Continuous (fun g : p8 => p51 (p0 t g)) :=
  p51.continuous.comp (p0 t).continuous
 have hcont₂ : Continuous (fun g : p8 => p0 (-t) (p51 g)) :=
  (p0 (-t)).continuous.comp p51.continuous
 refine congrFun (hdense.equalizer hcont₁ hcont₂ ?_) f
 funext ψ
 exact p140 t ψ
lemma p123 {q₁ r₁ q₂ r₂ : ℝ}
  (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
  (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
  (hck : q₂ / (q₂ - 1) < q₁) :
  ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → p8), IntegrableOn F (Icc (-T) 0) volume →
   (∫⁻ t in Icc (-T) 0,
    (p3 r₁ (p0 t (∫ s in Icc t 0, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
    eR K *
     (∫⁻ s in Icc (-T) 0, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
 obtain ⟨K, hK_pos, hret⟩ := p75 hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
 refine ⟨K, hK_pos, fun T hT F hF_int => ?_⟩
 let G : ℝ → p8 := fun σ => p51 (F (-σ))
 have hneg_mp : MeasurePreserving (fun s : ℝ => -s) volume volume := Measure.measurePreserving_neg volume
 have hIcc_neg : ∀ a : ℝ, -(Icc (0 : ℝ) a) = Icc (-a) 0 := fun a => by
  ext s; simp only [Set.mem_neg, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
 have hG_int : IntegrableOn G (Icc 0 T) volume := by
  have himg : (fun s : ℝ => -s) ⁻¹' Icc (-T) 0 = Icc 0 T := by
   ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hFn : IntegrableOn (fun σ => F (-σ)) (Icc 0 T) volume := by
   rw [← himg]
   exact (hneg_mp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hF_int
  exact p51.integrable_comp hFn
 have hneg_lint : ∀ (f : ℝ → ℝ≥0∞) (S : Set ℝ), ∫⁻ s in (-S), f s = ∫⁻ σ in S, f (-σ) := fun f S => by
  have himg : (fun s : ℝ => -s) ⁻¹' (-S) = S := by ext s; simp
  conv_rhs => rw [← himg]
  exact (hneg_mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (-S)).symm
 have hneg_int : ∀ (f : ℝ → p8) (S : Set ℝ), ∫ s in (-S), f s = ∫ σ in S, f (-σ) := fun f S => by
  have himg : (fun s : ℝ => -s) ⁻¹' (-S) = S := by ext s; simp
  conv_rhs => rw [← himg]
  exact (hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (-S)).symm
 rw [← hIcc_neg T, hneg_lint, hneg_lint]
 have hLHS : ∫⁻ τ in Icc 0 T,
   (p3 r₁ (p0 (-τ) (∫ s in Icc (-τ) 0, p0 (-s) (F s)))) ^ q₁ =
   ∫⁻ τ in Icc 0 T,
   (p3 r₁ (p0 τ (∫ σ in Icc 0 τ, p0 (-σ) (G σ)))) ^ q₁ := by
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
  congr 1
  rw [← p147, p148, neg_neg]
  congr 2
  have hint_τ : IntegrableOn (fun s => p0 (-s) (F s)) (Icc (-τ) 0) volume :=
   p20 (hF_int.mono_set (Icc_subset_Icc (by linarith [hτ.2]) le_rfl))
  rw [← p51.integral_comp_comm hint_τ, ← hIcc_neg τ, hneg_int]
  refine setIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
  rw [p148, neg_neg]
 have hRHS : ∫⁻ σ in Icc 0 T, (p3 (r₂ / (r₂ - 1)) (F (-σ))) ^ (q₂ / (q₂ - 1)) =
   ∫⁻ σ in Icc 0 T, (p3 (r₂ / (r₂ - 1)) (G σ)) ^ (q₂ / (q₂ - 1)) := by
  refine setLIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
  rw [show G σ = p51 (F (-σ)) from rfl, p147]
 rw [hLHS, hRHS]
 exact hret T hT G hG_int
lemma p76 {q₁ r₁ q₂ r₂ : ℝ}
  (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
  (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
  (hck : q₂ / (q₂ - 1) < q₁) :
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → p8), IntegrableOn F (Icc (-T) T) volume →
   (∫⁻ t in Icc (-T) T,
    (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
    eR C *
     (∫⁻ s in Icc (-T) T, (p3 (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
 have hq₁_pos : 0 < q₁ := by linarith
 have hr₁_pos : 0 < r₁ := by linarith
 have hq₂1 : 0 < q₂ - 1 := by linarith
 set p : ℝ := q₂ / (q₂ - 1)
 set r₂' : ℝ := r₂ / (r₂ - 1)
 have hp_pos : 0 < p := by dsimp only [p]; positivity
 obtain ⟨C₀, hC₀_pos, hret_pos⟩ := p75 hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
 obtain ⟨K, hK_pos, hret_neg⟩ := p123 hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
 refine ⟨(C₀ ^ q₁ + K ^ q₁) ^ (1 / q₁), by positivity, fun T hT F hF_int => ?_⟩
 have hunion : Icc (-T) T = Icc (-T) 0 ∪ Icc 0 T :=
  (Set.Icc_union_Icc_eq_Icc (by linarith) hT.le).symm
 have hinter_zero : volume (Icc (-T) 0 ∩ Icc 0 T) = 0 := by
  have heq : Icc (-T) 0 ∩ Icc 0 T = ({0} : Set ℝ) := by
   ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
   constructor
   ·rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
   ·rintro rfl; exact ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
  rw [heq, Real.volume_singleton]
 have hsplit_int : ∫⁻ t in Icc (-T) T,
   (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁ ≤
   (∫⁻ t in Icc (-T) 0, (p3 r₁ (p0 t (∫ s in Icc t 0, p0 (-s) (F s)))) ^ q₁) +
   (∫⁻ t in Icc 0 T, (p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) ^ q₁) := by
  rw [hunion]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  ·refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
   rw [intervalIntegral.integral_of_ge ht.2, map_neg,
    show -(p0 t (∫ s in Ioc t 0, p0 (-s) (F s))) =
     (-1 : ℂ) • (p0 t (∫ s in Ioc t 0, p0 (-s) (F s))) by simp,
    p159 hr₁_pos, norm_neg, norm_one, ENNReal.ofReal_one, one_mul,
    ← integral_Icc_eq_integral_Ioc (x := t) (y := 0)]
  ·refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
   rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc (x := 0) (y := t)]
 have h1 := ENNReal.rpow_le_rpow (hret_neg T hT F (hF_int.mono_set (Icc_subset_Icc le_rfl hT.le))) hq₁_pos.le
 rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one] at h1
 have h2 := ENNReal.rpow_le_rpow (hret_pos T hT F (hF_int.mono_set (Icc_subset_Icc (by linarith) le_rfl))) hq₁_pos.le
 rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one] at h2
 set W : ℝ≥0∞ := (∫⁻ s in Icc (-T) T, (p3 r₂' (F s)) ^ p) ^ (1 / p)
 have h1' : ∫⁻ t in Icc (-T) 0, (p3 r₁ (p0 t (∫ s in Icc t 0, p0 (-s) (F s)))) ^ q₁ ≤
   (eR K * W) ^ q₁ :=
  h1.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
   (ENNReal.rpow_le_rpow (lintegral_mono_set (Icc_subset_Icc le_rfl hT.le)) (by positivity))) hq₁_pos.le)
 have h2' : ∫⁻ t in Icc 0 T, (p3 r₁ (p0 t (∫ s in Icc 0 t, p0 (-s) (F s)))) ^ q₁ ≤
   (eR C₀ * W) ^ q₁ :=
  h2.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
   (ENNReal.rpow_le_rpow (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)) (by positivity))) hq₁_pos.le)
 have hsum : ∫⁻ t in Icc (-T) T,
   (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁ ≤
   eR (C₀ ^ q₁ + K ^ q₁) * W ^ q₁ := by
  calc ∫⁻ t in Icc (-T) T,
      (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁
    ≤ (eR K * W) ^ q₁ + (eR C₀ * W) ^ q₁ :=
     hsplit_int.trans (add_le_add h1' h2')
   _ = eR (C₀ ^ q₁ + K ^ q₁) * W ^ q₁ := by
     rw [mul_rpow_of_nonneg _ _ hq₁_pos.le, mul_rpow_of_nonneg _ _ hq₁_pos.le,
      ← add_mul, eRp hK_pos.le hq₁_pos.le,
      eRp hC₀_pos.le hq₁_pos.le, add_comm,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
 refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
 rw [mul_rpow_of_nonneg _ _ (by positivity),
  eRp (by positivity) (by positivity),
  ← ENNReal.rpow_mul, mul_one_div_cancel hq₁_pos.ne', ENNReal.rpow_one]
end StrichartzEstimates
section WeakDuhamel
open EuclideanGeometry FourierTransform Laplacian
open scoped RealInnerProductSpace InnerProductSpace
noncomputable def p2 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ • (p4 τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)
noncomputable def p5 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * p4 τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)
noncomputable def p28 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * p4 τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)
noncomputable def p19 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * p4 τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)
lemma p54 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  ContDiff ℝ 2 (p2 ψ τ) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have h1 := VectorFourier.contDiff_fourierIntegral (V := R3) (W := R3) (E := ℂ) (N := 2)
  (μ := volume) (-innerSL ℝ) (f := fun ξ => p4 τ ξ * (Fψ : R3 → ℂ) ξ) (fun n _ => by
   have hdom : Integrable (fun ξ : R3 => ‖ξ‖ ^ n * ‖(Fψ : R3 → ℂ) ξ‖) volume :=
    Fψ.integrable_pow_mul volume n
   refine hdom.congr (of_forall fun ξ => ?_)
   dsimp only
   rw [norm_mul, p11, one_mul])
 have heq : VectorFourier.fourierIntegral fourierChar volume (-innerSL ℝ).toLinearMap₁₂
   (fun ξ => p4 τ ξ * (Fψ : R3 → ℂ) ξ) = p2 ψ τ := by
  ext x
  unfold VectorFourier.fourierIntegral p2
  refine integral_congr_ae (of_forall fun ξ => ?_)
  simp [Fψ]
 rwa [heq] at h1
lemma p25 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  (p0 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] p2 ψ τ := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have h1 : p0 τ (ψ.toLp 2 volume) =
   (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 τ (Fψ.toLp 2 volume)) := by
  show (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 τ (Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume))) = _
  congr 2
  exact SchwartzMap.toLp_fourier_eq ψ
 have hg1 : Integrable (fun ξ => p4 τ ξ * (Fψ : R3 → ℂ) ξ) volume := by
  refine Fψ.integrable.norm.mono'
   ((p38 τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
   (of_forall fun ξ => by rw [norm_mul, p11, one_mul])
 have hg2 : MemLp (fun ξ => p4 τ ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
  refine (Fψ.memLp 2 volume).mono
   ((p38 τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
   (of_forall fun ξ => by rw [norm_mul, p11, one_mul])
 have heq_lp : p9 τ (Fψ.toLp 2 volume) =
   hg2.toLp (fun ξ => p4 τ ξ * (Fψ : R3 → ℂ) ξ) := by
  apply Lp.ext
  filter_upwards [p24 τ (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
   hg2.coeFn_toLp] with ξ ha hb hc
  rw [ha, hb, hc]
 rw [h1, heq_lp]
 refine (p32 hg1 hg2).trans (of_forall fun x => ?_)
 exact Real.fourierInv_eq _ _
lemma p31 (ψ : SchwartzMap R3 ℂ) :
  Continuous (uncurry (p2 ψ)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
 ·intro ⟨τ, x⟩
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((p10 τ).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp [Fψ, Circle.smul_def, p12, p11]
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => p4 τ ξ) := by
   unfold p4
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   ((hc_mult.comp continuous_fst).mul continuous_const)
lemma p58 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
  Continuous (uncurry (p5 ψ j)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
 refine continuous_of_dominated (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ, x⟩
  have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
   (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, Complex.norm_I,
    p11, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
   rw [abs_of_pos two_pos, abs_of_pos pi_pos]
   have hle : |ξ j| ≤ ‖ξ‖ := by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   calc 2 * π * |ξ j| * ‖((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖
     = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by dsimp only [Fψ]; ring
    _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => p4 τ ξ) := by
   unfold p4
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)
lemma p78 (ψ : SchwartzMap R3 ℂ) :
  Continuous (uncurry (p19 ψ)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 refine continuous_of_dominated (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ, x⟩
  have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
   (continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, Complex.norm_I,
    p11, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc]
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => p4 τ ξ) := by
   unfold p4
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)
lemma p124 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s => p2 ψ s x) (p19 ψ τ x) τ := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x⟫_ℝ • (p4 s ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x⟫_ℝ •
   (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * p4 s ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s =>
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((p10 s).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((p10 τ).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by simp [Circle.smul_def, p12, p11]))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, Complex.norm_I,
    p11, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc])
  hdom
  (of_forall fun ξ s _ => by
   have harg : HasDerivAt (fun r : ℝ => ((-(4 * π ^ 2 * r * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)
     (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
     have h0 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(4 * π ^ 2 * ‖ξ‖ ^ 2))
     have heq : (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) = fun r => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r := by
      ext r; ring
     rwa [heq]
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
    exact h2
   have hexp : HasDerivAt (fun r : ℝ => p4 r ξ)
     (p4 s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) s :=
    harg.cexp
   have h2 := (hexp.mul_const ((Fψ : R3 → ℂ) ξ)).const_mul (fourierChar ⟪ξ, x⟫_ℝ : ℂ)
   have hfun_eq : (fun r : ℝ => (fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (p4 r ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x⟫_ℝ • (p4 r ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp [Circle.smul_def]
   have hval_eq : (fourierChar ⟪ξ, x⟫_ℝ : ℂ) *
     (p4 s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x⟫_ℝ •
      (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * p4 s ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul]; ring
   rw [← hfun_eq, ← hval_eq]
   exact h2)
 exact hres.2
lemma p49 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s : ℝ => p2 ψ τ (x + s • single j (1 : ℝ)))
   (p5 ψ j τ x) 0 := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (p4 τ ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * p4 τ ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s =>
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((p10 τ).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((p10 τ).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by simp [Circle.smul_def, p12, p11]))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, Complex.norm_I,
    p11, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
   rw [abs_of_pos two_pos, abs_of_pos pi_pos]
   have hle : |ξ j| ≤ ‖ξ‖ := by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
     = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
    _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
  hdom
  (of_forall fun ξ s _ => by
   have hinner : ∀ r : ℝ, ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
   have hchar_eq : ∀ r : ℝ, (fourierChar ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ : ℂ) =
     Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
    rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
   have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
    have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
     rw [Complex.ofRealCLM_apply]; push_cast; ring
    rwa [hvd] at h2
   have hexp := harg.cexp.mul_const (p4 τ ξ * (Fψ : R3 → ℂ) ξ)
   have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
     (p4 τ ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x + r • single j 1⟫_ℝ •
      (p4 τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
   have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (p4 τ ξ * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x + s • single j 1⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * p4 τ ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]; ring
   rw [← hfun_eq, ← hval_eq]; exact hexp)
 have h2 := hres.2
 simp only [zero_smul, add_zero] at h2
 exact h2
lemma p93 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s : ℝ => p5 ψ j τ (x + s • single j (1 : ℝ)))
   (p28 ψ j τ x) 0 := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * p4 τ ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * p4 τ ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s => by
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (by
   have hdom1 : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   refine hdom1.mono' ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable
    (of_forall fun ξ => by
     simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, Complex.norm_I,
      p11, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
     rw [abs_of_pos two_pos, abs_of_pos pi_pos]
     have hle : |ξ j| ≤ ‖ξ‖ := by
      simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
     calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
       = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
      _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
    continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12,
    p11, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc]
   have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
    nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
  hdom
  (of_forall fun ξ s _ => by
   have hinner : ∀ r : ℝ, ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
   have hchar_eq : ∀ r : ℝ, (fourierChar ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ : ℂ) =
     Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
    rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
   have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
    have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
     rw [Complex.ofRealCLM_apply]; push_cast; ring
    rwa [hvd] at h2
   have hexp := harg.cexp.mul_const ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * p4 τ ξ * (Fψ : R3 → ℂ) ξ)
   have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
     ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * p4 τ ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x + r • single j 1⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * p4 τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
   have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) *
     ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * p4 τ ξ * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x + s • single j 1⟫_ℝ •
      (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * p4 τ ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    calc Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (2 * ↑π * ↑(ξ j) * Complex.I) * (2 * ↑π * ↑(ξ j) * Complex.I * p4 τ ξ * Fψ ξ)
      = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (4 * ↑π ^ 2 * ↑(ξ j) ^ 2 * (Complex.I * Complex.I) * p4 τ ξ * Fψ ξ) := by ring
     _ = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (-(4 * ↑π ^ 2 * ↑(ξ j) ^ 2) * p4 τ ξ * Fψ ξ) := by rw [hI2]; ring
   rw [← hfun_eq, ← hval_eq]; exact hexp)
 have h2 := hres.2
 simp only [zero_smul, add_zero] at h2
 exact h2
lemma p96 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  p19 ψ τ x = Complex.I * ∑ j : Fin 3, p28 ψ j τ x := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 =>
   fourierChar ⟪ξ, x⟫_ℝ • (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * p4 τ ξ * (Fψ : R3 → ℂ) ξ)) volume := by
  intro j
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
  have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
   continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
  refine hdom.mono' ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (p10 τ)).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by
    simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12,
     p11, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
    rw [abs_of_nonneg (by positivity), mul_assoc]
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
     have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
     nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
 unfold p19 p28
 rw [← integral_finsetSum _ fun j _ => hint_j j, ← integral_const_mul]
 refine integral_congr_ae (of_forall fun ξ => ?_)
 have hnorm_sq : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_eq_abs, sq_abs]
 simp only [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
 have hsum_c : (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) =
   (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← hnorm_sq, Finset.sum_neg_distrib, ← Finset.mul_sum]
 calc (fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * p4 τ ξ * (Fψ : R3 → ℂ) ξ)
   = Complex.I * ((fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) *
     p4 τ ξ * (Fψ : R3 → ℂ) ξ) := by rw [hsum_c]; ring
  _ = ∑ j : Fin 3, Complex.I * ((fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) *
     p4 τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
lemma p65 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Integrable (fun x : R3 => ‖p2 ψ τ x‖ ^ 2) volume ∧
  ∫ x : R3, ‖p2 ψ τ x‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2 := by
 have hae := p25 ψ τ
 have hmem : MemLp (p2 ψ τ) 2 volume := (Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq, ?_⟩
 have h1 : ∫⁻ x, eR (‖p2 ψ τ x‖ ^ 2) =
   ∫⁻ x, eR (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) := by
  have h2 := p100 τ (Lp.memLp (ψ.toLp 2 volume))
  rw [p39 τ (Lp.memLp _), Lp.toLp_coeFn] at h2
  rw [← h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx; rw [hx]
 have h2 : ∫⁻ x, eR (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) =
   eR (‖ψ.toLp 2 volume‖ ^ 2) := by
  have hlp : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume =
    (∫⁻ x, eR (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1; refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num), rpow_two]
  rw [Lp.norm_def, ENNReal.ofReal_pow toReal_nonneg,
   ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [h2, ← eRi hmem.norm.integrable_sq
  (of_forall fun _ => sq_nonneg _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1
lemma p134 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
  ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
   Integrable (fun x : R3 => ‖p5 ψ j τ x‖ ^ 2) volume ∧
   ∫ x : R3, ‖p5 ψ j τ x‖ ^ 2 = M := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 let g0 : R3 → ℂ := fun ξ => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ
 have hg0_cont : Continuous g0 :=
  ((continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const).mul Fψ.continuous
 have hg0_L1 : Integrable g0 volume := by
  have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
  refine hdom.mono' hg0_cont.aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g0]
  simp only [norm_mul, Complex.norm_I, mul_one, norm_real, norm_eq_abs, pow_one]
  rw [abs_of_pos two_pos, abs_of_pos pi_pos]
  have hle : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
  calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
    = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
   _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
 have hg0_L2 : MemLp g0 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg0_cont.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := Fψ.decay' 0 0
  set B := max C 0
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2 * B) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2 * B)
  refine hdom.mono' (hg0_cont.norm.pow 2).aestronglyMeasurable (of_forall fun ξ => ?_)
  rw [norm_of_nonneg (sq_nonneg _)]
  dsimp only [g0]
  simp only [norm_mul, Complex.norm_I, mul_one, norm_real, norm_eq_abs, mul_pow]
  rw [abs_of_pos two_pos, abs_of_pos pi_pos, sq_abs]
  have hB : ‖(Fψ : R3 → ℂ) ξ‖ ≤ B := by
   have hx := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
   exact hx.trans (le_max_left _ _)
  have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
   have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
  have hle2 : (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 ≤ B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by
   calc (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
     = (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
    _ ≤ ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hB (norm_nonneg _) (by positivity)
    _ = B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
  calc 2 ^ 2 * π ^ 2 * (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
    = 4 * π ^ 2 * ((ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2) := by ring
   _ ≤ 4 * π ^ 2 * (B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) :=
     mul_le_mul_of_nonneg_left hle2 (by positivity)
   _ = 4 * π ^ 2 * B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
 refine ⟨‖hg0_L2.toLp g0‖ ^ 2, sq_nonneg _, fun τ => ?_⟩
 let gτ : R3 → ℂ := fun ξ => p4 τ ξ * g0 ξ
 have hgτ_L1 : Integrable gτ volume :=
  hg0_L1.norm.mono' ((p38 τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, p11, one_mul])
 have hgτ_L2 : MemLp gτ 2 volume :=
  hg0_L2.mono ((p38 τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, p11, one_mul])
 have hae : (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : p8) : R3 → ℂ) =ᵐ[volume]
   p5 ψ j τ := by
  refine (p32 hgτ_L1 hgτ_L2).trans (of_forall fun x => ?_)
  rw [Real.fourierInv_eq]
  unfold p5
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only [gτ, g0]
  congr 1; ring
 have hmem : MemLp (p5 ψ j τ) 2 volume := (Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq, ?_⟩
 have hnorm_eq : ‖(Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ)‖ = ‖hg0_L2.toLp g0‖ := by
  rw [(Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
  have hmult : hgτ_L2.toLp gτ = p9 τ (hg0_L2.toLp g0) := by
   apply Lp.ext
   filter_upwards [hgτ_L2.coeFn_toLp, p24 τ (hg0_L2.toLp g0), hg0_L2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1, h2, h3]
  rw [hmult, (p9 τ).norm_map]
 have h1 : ∫⁻ x, eR (‖p5 ψ j τ x‖ ^ 2) =
   eR (‖hg0_L2.toLp g0‖ ^ 2) := by
  rw [← hnorm_eq]
  have hcongr : ∫⁻ x, eR (‖p5 ψ j τ x‖ ^ 2) =
    ∫⁻ x, eR (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : p8) : R3 → ℂ) x‖ ^ 2) := by
   refine lintegral_congr_ae ?_
   filter_upwards [hae] with x hx; rw [hx]
  rw [hcongr]
  have hlp : eLpNorm (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : p8) : R3 → ℂ) 2 volume =
    (∫⁻ x, eR (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : p8) : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1; refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num), rpow_two]
  rw [Lp.norm_def, ENNReal.ofReal_pow toReal_nonneg,
   ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [← eRi hmem.norm.integrable_sq
  (of_forall fun _ => sq_nonneg _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1
lemma p89 {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
  Δ u x = ∑ j : Fin 3,
   deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j 1) +
    r • single j 1)) 0) 0 := by
 have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
  (EuclideanSpace.basisFun (Fin 3) ℝ)) x
 rw [hlap]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [EuclideanSpace.basisFun_apply]
 set v : R3 := single j 1
 rw [iteratedFDeriv_two_apply]
 have h1 : ∀ y : R3, deriv (fun r : ℝ => u (y + r • v)) 0 = fderiv ℝ u y v := fun y => by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
   simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hfd : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • v) := by
   rw [zero_smul, add_zero]
   exact (hu.differentiable (by norm_num) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 simp_rw [h1]
 have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
 have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
 have hfd2 : HasFDerivAt (fun y : R3 => fderiv ℝ u y v)
   ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
  rw [zero_smul, add_zero]
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
   (hfd_u.differentiable (by simp) x).hasFDerivAt
 have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v) v)
   (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
  simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
 exact hcomp.deriv.symm
lemma p21 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
  HasCompactSupport (fun x => fderiv ℝ f x v) :=
 (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl
lemma p17 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R3 → F} (hf : ContDiff ℝ 2 f) (v : R3) :
  ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
 (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
lemma p187 {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
  (hu : ContDiff ℝ 2 u) (j : Fin 3) (x₀ : R3) :
  ∫ t : ℝ, g (x₀ + t • single j (1 : ℝ)) *
    fderiv ℝ (fun y => fderiv ℝ u y (single j (1 : ℝ)))
     (x₀ + t • single j (1 : ℝ)) (single j (1 : ℝ)) =
  ∫ t : ℝ, fderiv ℝ (fun y => fderiv ℝ g y (single j (1 : ℝ)))
     (x₀ + t • single j (1 : ℝ)) (single j (1 : ℝ)) *
    u (x₀ + t • single j (1 : ℝ)) := by
 set v : R3 := single j (1 : ℝ)
 let dg : R3 → ℂ := fun y => fderiv ℝ g y v
 let d2g : R3 → ℂ := fun y => fderiv ℝ dg y v
 let du : R3 → ℂ := fun y => fderiv ℝ u y v
 let d2u : R3 → ℂ := fun y => fderiv ℝ du y v
 have hdg_cd : ContDiff ℝ 1 dg := p17 hg v
 have hdu_cd : ContDiff ℝ 1 du := p17 hu v
 have hdg_cont : Continuous dg := hdg_cd.continuous
 have hd2g_cont : Continuous d2g := (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdu_cont : Continuous du := hdu_cd.continuous
 have hd2u_cont : Continuous d2u := (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdg_supp : HasCompactSupport dg := p21 hg_supp v
 have hd2g_supp : HasCompactSupport d2g := p21 hdg_supp v
 let a : ℝ → ℂ := fun t => g (x₀ + t • v)
 let a' : ℝ → ℂ := fun t => dg (x₀ + t • v)
 let a'' : ℝ → ℂ := fun t => d2g (x₀ + t • v)
 let b : ℝ → ℂ := fun t => u (x₀ + t • v)
 let b' : ℝ → ℂ := fun t => du (x₀ + t • v)
 let b'' : ℝ → ℂ := fun t => d2u (x₀ + t • v)
 have hline_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • v) v t := fun t => by
  simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
 have ha_der : ∀ t, HasDerivAt a (a' t) t := fun t =>
  (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have ha'_der : ∀ t, HasDerivAt a' (a'' t) t := fun t =>
  (hdg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb_der : ∀ t, HasDerivAt b (b' t) t := fun t =>
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb'_der : ∀ t, HasDerivAt b' (b'' t) t := fun t =>
  (hdu_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hsupp_slice : ∀ {φ : R3 → ℂ}, HasCompactSupport φ → HasCompactSupport (fun t : ℝ => φ (x₀ + t • v)) := by
  intro φ hφ
  obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
  intro t ht
  have hmem : x₀ + t • v ∈ tsupport φ := subset_tsupport φ ht
  have hleR : ‖x₀ + t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have habs : |t| ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
   have h1 : |t| = ‖t • v‖ := by
    rw [norm_smul, norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
   calc |t| = ‖t • v‖ := h1
    _ = ‖(x₀ + t • v) - x₀‖ := by congr 1; abel
    _ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := norm_sub_le (x₀ + t • v) x₀
  exact abs_le.mp (by linarith [le_max_left R 0])
 have hcont_line : Continuous (fun t : ℝ => x₀ + t • v) := continuous_const.add (continuous_id.smul continuous_const)
 have ha_supp : HasCompactSupport a := hsupp_slice hg_supp
 have ha'_supp : HasCompactSupport a' := hsupp_slice hdg_supp
 have ha''_supp : HasCompactSupport a'' := hsupp_slice hd2g_supp
 have step1 : ∫ t : ℝ, a t * b'' t = - ∫ t : ℝ, a' t * b' t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _ => ha_der t) (fun t _ => hb'_der t)
   (((hg.continuous.comp hcont_line).mul (hd2u_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hg.continuous.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
 have step2 : ∫ t : ℝ, a' t * b' t = - ∫ t : ℝ, a'' t * b t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _ => ha'_der t) (fun t _ => hb_der t)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hd2g_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha''_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
 rw [step1, step2, neg_neg]
lemma p168 {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
  (hu : ContDiff ℝ 2 u) (j : Fin 3) :
  ∫ x : R3, g x *
    deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j 1) +
     r • single j 1)) 0) 0 =
  ∫ x : R3,
    deriv (fun s : ℝ => deriv (fun r : ℝ => g ((x + s • single j 1) +
     r • single j 1)) 0) 0 * u x := by
 set v : R3 := single j (1 : ℝ)
 have hd1 : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ y : R3,
   deriv (fun r : ℝ => f (y + r • v)) 0 = fderiv ℝ f y v := fun f hf y => by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
   simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
   rw [zero_smul, add_zero]; exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 have hd2 : ∀ (f : R3 → ℂ), ContDiff ℝ 2 f → ∀ y : R3,
   deriv (fun s : ℝ => deriv (fun r : ℝ => f ((y + s • v) + r • v)) 0) 0 =
    fderiv ℝ (fun z => fderiv ℝ f z v) y v := fun f hf y => by
  simp_rw [hd1 f (hf.of_le (by norm_num))]
  exact hd1 (fun z => fderiv ℝ f z v) (p17 hf v) y
 simp_rw [hd2 u hu, hd2 g hg]
 have hdg_cd : ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := p17 hg v
 have hdu_cd : ContDiff ℝ 1 (fun y => fderiv ℝ u y v) := p17 hu v
 have hd2g_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
  (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hd2u_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ u z v) y v) :=
  (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hd2g_supp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
  p21 (p21 hg_supp v) v
 have hint_lhs : Integrable (fun x : R3 => g x * fderiv ℝ (fun z => fderiv ℝ u z v) x v) volume :=
  (hg.continuous.mul hd2u_cont).integrable_of_hasCompactSupport (hg_supp.mul_right)
 have hint_rhs : Integrable (fun x : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) x v * u x) volume :=
  (hd2g_cont.mul hu.continuous).integrable_of_hasCompactSupport (hd2g_supp.mul_right)
 let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
   (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have hrewrite : ∀ (F : R3 → ℂ), Integrable F volume →
   ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, F (e_j.symm (t, y)) := fun F hF => by
  rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
  have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
   (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
  rw [integral_prod_symm _ hF']
 rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs]
 refine integral_congr_ae (of_forall fun y => ?_)
 have hslice : ∀ t : ℝ, e_j.symm (t, y) = e_j.symm (0, y) + t • v := fun t => by
  ext i
  dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
   MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
   MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  ·subst hij; simp [v]
  ·obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
   simp [v, Fin.succAbove_ne]
 have hL : ∫ t : ℝ, g (e_j.symm (t, y)) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (t, y)) v =
   ∫ t : ℝ, g (e_j.symm (0, y) + t • v) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (0, y) + t • v) v :=
  integral_congr_ae (of_forall fun t => by dsimp only; rw [hslice t])
 have hR : ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (t, y)) v * u (e_j.symm (t, y)) =
   ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (0, y) + t • v) v * u (e_j.symm (0, y) + t • v) :=
  integral_congr_ae (of_forall fun t => by dsimp only; rw [hslice t])
 dsimp only
 rw [hL, hR]
 exact p187 hg hg_supp hu j (e_j.symm (0, y))
noncomputable def p22 : ContDiffBump (0 : R3) where
 rIn := 1
 rOut := 2
 rIn_pos := one_pos
 rIn_lt_rOut := by norm_num
noncomputable def p7 (R : ℝ) (x : R3) : ℝ :=
 p22 (R⁻¹ • x)
lemma p18 (R : ℝ) : ContDiff ℝ 2 (p7 R) :=
 (p22.contDiff (n := 2)).comp (contDiff_id.const_smul R⁻¹)
lemma p42 (R : ℝ) (x : R3) : 0 ≤ p7 R x := p22.nonneg
lemma p43 (R : ℝ) (x : R3) : p7 R x ≤ 1 := p22.le_one
lemma p40 {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
  p7 R x = 1 := by
 apply p22.one_of_mem_closedBall
 simp only [p22, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs,
  abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
 exact hx
lemma p34 {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
  p7 R x = 0 := by
 apply p22.zero_of_le_dist
 simp only [p22, dist_zero_right, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hR,
  le_inv_mul_iff₀ hR]
 linarith
lemma p45 {R : ℝ} (hR : 0 < R) : HasCompactSupport (p7 R) := by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
 intro x hx
 simp only [Metric.mem_closedBall, dist_zero_right]
 by_contra hgt; push Not at hgt
 exact hx (p34 hR hgt.le)
lemma p55 {R : ℝ} (hR : 0 < R) (j : Fin 3) {x : R3}
  (hor : ‖x‖ < R ∨ 2 * R < ‖x‖) :
  deriv (fun s : ℝ => p7 R (x + s • single j (1 : ℝ))) 0 = 0 ∧
  deriv (fun s : ℝ => deriv (fun r : ℝ => p7 R ((x + s • single j (1 : ℝ)) +
   r • single j (1 : ℝ))) 0) 0 = 0 := by
 set v : R3 := single j (1 : ℝ)
 have hev_const : ∃ c : ℝ, p7 R =ᶠ[𝓝 x] fun _ => c := by
  rcases hor with hlt | hgt
  ·refine ⟨1, Filter.eventually_of_mem
    ((Metric.isOpen_ball (x := (0 : R3)) (ε := R)).mem_nhds
     (by simpa [Metric.mem_ball, dist_zero_right] using hlt)) fun y hy => ?_⟩
   exact p40 hR (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
  ·refine ⟨0, Filter.eventually_of_mem
    ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
     (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hgt])) fun y hy => ?_⟩
   exact p34 hR (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
 obtain ⟨c, hc⟩ := hev_const
 have hd1_zero : ∀ᶠ y in 𝓝 x, deriv (fun s : ℝ => p7 R (y + s • v)) 0 = 0 := by
  filter_upwards [hc.eventually_nhds] with y hy
  have h1 : (fun s : ℝ => p7 R (y + s • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
   have hcont : Tendsto (fun s : ℝ => y + s • v) (𝓝 (0 : ℝ)) (𝓝 (y + (0 : ℝ) • v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
   rw [zero_smul, add_zero] at hcont
   exact hcont.eventually hy
  rw [h1.deriv_eq, deriv_const]
 refine ⟨hd1_zero.self_of_nhds, ?_⟩
 have h2 : (fun s : ℝ => deriv (fun r : ℝ => p7 R ((x + s • v) + r • v)) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
  have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
   (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  rw [zero_smul, add_zero] at hcont
  exact hcont.eventually hd1_zero
 rw [h2.deriv_eq, deriv_const]
lemma p94 :
  ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
   (‖x‖ < R ∨ 2 * R < ‖x‖ →
    deriv (fun s : ℝ => p7 R (x + s • single j (1 : ℝ))) 0 = 0 ∧
    deriv (fun s : ℝ => deriv (fun r : ℝ => p7 R ((x + s • single j (1 : ℝ)) +
     r • single j (1 : ℝ))) 0) 0 = 0) ∧
   |deriv (fun s : ℝ => p7 R (x + s • single j (1 : ℝ))) 0| ≤ M / R ∧
   |deriv (fun s : ℝ => deriv (fun r : ℝ => p7 R ((x + s • single j (1 : ℝ)) +
    r • single j (1 : ℝ))) 0) 0| ≤ M / R ^ 2 := by
 have hχ_cd : ContDiff ℝ 2 p22 := p22.contDiff (n := 2)
 have hbd1 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3, |fderiv ℝ p22 y (single j (1 : ℝ))| ≤ M := by
  intro j
  have hc : Continuous (fun y : R3 => fderiv ℝ p22 y (single j (1 : ℝ))) :=
   (p17 hχ_cd (single j (1 : ℝ))).continuous
  have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ p22 y (single j (1 : ℝ))) :=
   p21 p22.hasCompactSupport _
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
  exact ⟨M, fun y => by simpa [norm_eq_abs] using hM y⟩
 have hbd2 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3,
   |fderiv ℝ (fun z => fderiv ℝ p22 z (single j (1 : ℝ))) y
    (single j (1 : ℝ))| ≤ M := by
  intro j
  set v : R3 := single j (1 : ℝ)
  have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ p22 z v) := p17 hχ_cd v
  have hc : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ p22 z v) y v) :=
   (hd1_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ p22 z v) y v) :=
   p21 (p21 p22.hasCompactSupport v) v
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
  exact ⟨M, fun y => by simpa [norm_eq_abs] using hM y⟩
 choose M1 hM1 using hbd1
 choose M2 hM2 using hbd2
 set M : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j : Fin 3 => max (M1 j) (M2 j))
 have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
 have hM1_le : ∀ j : Fin 3, M1 j ≤ M := fun j =>
  (le_max_left _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 have hM2_le : ∀ j : Fin 3, M2 j ≤ M := fun j =>
  (le_max_right _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 refine ⟨M, hM_pos, fun R hR j x => ?_⟩
 set v : R3 := single j (1 : ℝ)
 have hd1_eq : ∀ y : R3, deriv (fun s : ℝ => p7 R (y + s • v)) 0 =
   R⁻¹ * fderiv ℝ p22 (R⁻¹ • y) v := fun y => by
  have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (y + s • v)) (R⁻¹ • v) 0 := by
   have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
   exact h1.const_smul R⁻¹
  have hfd : HasFDerivAt p22 (fderiv ℝ p22 (R⁻¹ • y)) (R⁻¹ • (y + (0 : ℝ) • v)) := by
   rw [zero_smul, add_zero]; exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  change deriv (p22 ∘ fun s : ℝ => R⁻¹ • (y + s • v)) 0 = _
  rw [hcomp.deriv, map_smul, smul_eq_mul]
 have hd2_eq : deriv (fun s : ℝ => deriv (fun r : ℝ => p7 R ((x + s • v) + r • v)) 0) 0 =
   R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ p22 z v) (R⁻¹ • x) v := by
  simp_rw [hd1_eq]
  have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (x + s • v)) (R⁻¹ • v) 0 := by
   have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
   exact h1.const_smul R⁻¹
  have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ p22 z v) := p17 hχ_cd v
  have hfd2 : HasFDerivAt (fun z : R3 => fderiv ℝ p22 z v)
    (fderiv ℝ (fun z => fderiv ℝ p22 z v) (R⁻¹ • x))
    (R⁻¹ • (x + (0 : ℝ) • v)) := by
   rw [zero_smul, add_zero]
   exact (hd1_cd.differentiable (by simp) _).hasFDerivAt
  have hcomp := (hfd2.comp_hasDerivAt 0 hline).const_mul R⁻¹
  have hval : R⁻¹ * (fderiv ℝ (fun z => fderiv ℝ p22 z v) (R⁻¹ • x) (R⁻¹ • v)) =
    R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ p22 z v) (R⁻¹ • x) v := by
   rw [map_smul, smul_eq_mul]; ring
  rw [← hval]
  exact hcomp.deriv
 refine ⟨fun hor => p55 hR j hor, ?_, ?_⟩
 ·rw [hd1_eq x, abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM1 j _).trans (hM1_le j)) hR.le
 ·rw [hd2_eq, abs_mul, abs_mul, abs_inv, abs_of_pos hR, ← sq, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM2 j _).trans (hM2_le j)) (sq_nonneg R)
lemma p26 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Continuous (p2 ψ τ) := by
 have h : p2 ψ τ = uncurry (p2 ψ) ∘ Prod.mk τ := rfl
 rw [h]
 exact (p31 ψ).comp (Continuous.prodMk_right τ)
lemma p70 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) :
  Continuous (p5 ψ j τ) := by
 have h : p5 ψ j τ = uncurry (p5 ψ j) ∘ Prod.mk τ := rfl
 rw [h]
 exact (p58 ψ j).comp (Continuous.prodMk_right τ)
lemma p109 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Continuous (p19 ψ τ) := by
 have h : p19 ψ τ = uncurry (p19 ψ) ∘ Prod.mk τ := rfl
 rw [h]
 exact (p78 ψ).comp (Continuous.prodMk_right τ)
noncomputable def p29 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
 deriv (fun a : ℝ => p7 R (x + a • single j (1 : ℝ))) 0
noncomputable def p47 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
 deriv (fun a : ℝ => p29 R j (x + a • single j (1 : ℝ))) 0
lemma p85 (R : ℝ) (j : Fin 3) (x : R3) :
  p29 R j x = fderiv ℝ (p7 R) x (single j (1 : ℝ)) := by
 set v : R3 := single j (1 : ℝ)
 have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
 have hfd : HasFDerivAt (p7 R) (fderiv ℝ (p7 R) x) (x + (0 : ℝ) • v) := by
  rw [zero_smul, add_zero]; exact ((p18 R).differentiable (by norm_num) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 hline).deriv
lemma p72 (R : ℝ) (j : Fin 3) : ContDiff ℝ 1 (p29 R j) := by
 have heq : p29 R j = fun x => fderiv ℝ (p7 R) x (single j (1 : ℝ)) :=
  funext (p85 R j)
 rw [heq]
 exact p17 (p18 R) _
lemma p112 (R : ℝ) (j : Fin 3) : Continuous (p29 R j) :=
 (p72 R j).continuous
lemma p125 (R : ℝ) (j : Fin 3) (x : R3) :
  p47 R j x = fderiv ℝ (p29 R j) x (single j (1 : ℝ)) := by
 set v : R3 := single j (1 : ℝ)
 have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
 have hfd : HasFDerivAt (p29 R j) (fderiv ℝ (p29 R j) x) (x + (0 : ℝ) • v) := by
  rw [zero_smul, add_zero]; exact ((p72 R j).differentiable (by simp) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 hline).deriv
lemma p113 (R : ℝ) (j : Fin 3) : Continuous (p47 R j) := by
 have heq : p47 R j = fun x => fderiv ℝ (p29 R j) x (single j (1 : ℝ)) :=
  funext (p125 R j)
 rw [heq]
 exact ((p72 R j).continuous_fderiv (by simp)).clm_apply continuous_const
lemma p46 {a b R : ℝ} (_hR : 0 < R) {H : ℝ → R3 → ℂ}
  (hH_cont : ContinuousOn (uncurry H) (Icc a b ×ˢ univ))
  (hH_supp : ∀ τ ∈ Icc a b, ∀ x : R3, 2 * R < ‖x‖ → H τ x = 0) :
  ContinuousOn (fun τ => ∫ x : R3, H τ x) (Icc a b) := by
 have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)
 obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
  (hH_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
 set B0 := max B 0
 have hball_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0)) volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
   (integrableOn_const (hs := measure_closedBall_lt_top.ne))
 intro τ₀ hτ₀
 refine tendsto_integral_filter_of_dominated_convergence
  ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0))
  (eventually_nhdsWithin_of_forall fun τ hτ => by
   have hc : Continuous (H τ) := continuousOn_univ.mp
    (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x _ => ⟨hτ, Set.mem_univ x⟩))
   exact hc.aestronglyMeasurable)
  (eventually_nhdsWithin_of_forall fun τ hτ => of_forall fun x => by
   by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
   ·rw [Set.indicator_of_mem hx]
    exact (hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
   ·rw [Set.indicator_of_notMem hx]
    have hgt : 2 * R < ‖x‖ := by
     simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [hH_supp τ hτ x hgt, norm_zero])
  hball_int
  (of_forall fun x => by
   have hc : ContinuousOn (fun τ => H τ x) (Icc a b) :=
    hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, Set.mem_univ x⟩)
   exact (hc τ₀ hτ₀).tendsto)
end WeakDuhamel
section DifferenceQuotientBootstrap
open scoped FourierTransform InnerProductSpace
lemma p129 {s : Set ℝ} {P : ℝ → p8} (hP : ContinuousOn P s) :
  ContinuousOn (fun τ => p0 τ (P τ)) s := by
 change ContinuousOn ((fun p : ℝ × p8 => p0 p.1 p.2) ∘ fun τ => (τ, P τ)) s
 exact p121.comp_continuousOn (continuousOn_id.prodMk hP)
noncomputable def p33 (v : R3) : p8 →ₗᵢ[ℂ] p8 where
 toFun := Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)
 map_add' f g := (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)).map_add f g
 map_smul' c f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (c • f) (measurePreserving_add_right volume v)
  have h2 := Lp.coeFn_smul c (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v) f)
  have h3 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
  have h4 := Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)
  filter_upwards [h1, h2, h3, h4] with x ha hb hc hd
  rw [RingHom.id_apply, ha, hb, Function.comp_apply, Pi.smul_apply, hd]
  exact hc
 norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume v)
lemma p133 (v : R3) (f : p8) :
  ((p33 v f : p8) : R3 → ℂ) =ᵐ[volume] fun x => (f : R3 → ℂ) (x + v) :=
 Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)
lemma p80 (v : R3) {f : p8} {g : R3 → ℂ}
  (hfg : (f : R3 → ℂ) =ᵐ[volume] g) :
  ((p33 v f : p8) : R3 → ℂ) =ᵐ[volume] fun x => g (x + v) := by
 have h1 := p133 v f
 have h2 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hfg
 filter_upwards [h1, h2] with x ha hb
 rw [ha]; exact hb
lemma p135 (v : R3) (t : ℝ) (f : p8) :
  p33 v (p0 t f) = p0 t (p33 v f) := by
 have hon_schwartz : ∀ ψ : SchwartzMap R3 ℂ,
   p33 v (p0 t (ψ.toLp 2 volume)) = p0 t (p33 v (ψ.toLp 2 volume)) := by
  intro ψ
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  let g : R3 → ℂ := fun x => (ψ : R3 → ℂ) (x + v)
  have hg1 : Integrable g volume :=
   (measurePreserving_add_right volume v).integrable_comp_of_integrable ψ.integrable
  have hg2 : MemLp g 2 volume :=
   (ψ.memLp 2 volume).comp_measurePreserving (measurePreserving_add_right volume v)
  have htr_eq : p33 v (ψ.toLp 2 volume) = hg2.toLp g := by
   apply Lp.ext
   filter_upwards [p80 v (SchwartzMap.coeFn_toLp ψ 2 volume), hg2.coeFn_toLp] with x h1 h2
   rw [h1, h2]
  have hFg_eq : ∀ ξ : R3, 𝓕 g ξ = fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ := fun ξ => by
   rw [Real.fourier_eq]
   have hshift : ∫ x : R3, fourierChar (-⟪x, ξ⟫_ℝ) • (ψ : R3 → ℂ) (x + v) =
     ∫ y : R3, fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y := by
    have h := integral_add_right_eq_self (μ := (volume : Measure R3))
     (fun y : R3 => fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) v
    rw [← h]
    refine integral_congr_ae (of_forall fun x => ?_)
    simp only [add_sub_cancel_right]
   rw [hshift]
   have hfactor : ∀ y : R3, fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y =
     (fourierChar ⟪v, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) := fun y => by
    rw [inner_sub_left, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
   simp_rw [hfactor]
   rw [integral_const_mul, Circle.smul_def, smul_eq_mul]
   exact congrArg ((fourierChar ⟪v, ξ⟫_ℝ : ℂ) * ·) (Real.fourier_eq (ψ : R3 → ℂ) ξ).symm
  let hξ : R3 → ℂ := fun ξ => p4 t ξ * (fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ)
  have hhξ1 : Integrable hξ volume := by
   refine Fψ.integrable.norm.mono' ?_ (of_forall fun ξ => ?_)
   ·exact ((p10 t).mul
     ((continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
   ·dsimp only [hξ]; simp [Circle.smul_def, p11, p12]
  have hhξ2 : MemLp hξ 2 volume := by
   refine (Fψ.memLp 2 volume).mono ?_ (of_forall fun ξ => ?_)
   ·exact ((p10 t).mul
     ((continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
   ·dsimp only [hξ]; simp [Circle.smul_def, p11, p12]
  have hmult_eq : p9 t (Lp.fourierTransformₗᵢ R3 ℂ (p33 v (ψ.toLp 2 volume))) =
    hhξ2.toLp hξ := by
   apply Lp.ext
   rw [htr_eq]
   filter_upwards [p24 t (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g)),
    p64 hg1 hg2, hhξ2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1, h2, hFg_eq ξ, h3]
  apply Lp.ext
  have hleft : ((p33 v (p0 t (ψ.toLp 2 volume)) : p8) : R3 → ℂ) =ᵐ[volume]
    fun x => p2 ψ t (x + v) :=
   p80 v (p25 ψ t)
  have hright : ((p0 t (p33 v (ψ.toLp 2 volume)) : p8) : R3 → ℂ) =ᵐ[volume]
    fun x => p2 ψ t (x + v) := by
   have h1 : p0 t (p33 v (ψ.toLp 2 volume)) =
     (Lp.fourierTransformₗᵢ R3 ℂ).symm (hhξ2.toLp hξ) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm
     (p9 t (Lp.fourierTransformₗᵢ R3 ℂ (p33 v (ψ.toLp 2 volume)))) = _
    rw [hmult_eq]
   rw [h1]
   refine (p32 hhξ1 hhξ2).trans (of_forall fun x => ?_)
   rw [Real.fourierInv_eq]
   unfold p2
   refine integral_congr_ae (of_forall fun ξ => ?_)
   dsimp only [hξ]
   have hchar : fourierChar ⟪ξ, x + v⟫_ℝ = fourierChar ⟪x, ξ⟫_ℝ * fourierChar ⟪v, ξ⟫_ℝ := by
    rw [inner_add_right, real_inner_comm ξ x, real_inner_comm ξ v, AddChar.map_add_eq_mul]
   rw [hchar, real_inner_comm ξ x]
   simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul, Fψ]
   ring
  filter_upwards [hleft, hright] with x h1 h2
  rw [h1, h2]
 have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 exact congrFun (hdense.equalizer
  ((p33 v).continuous.comp (p0 t).continuous)
  ((p0 t).continuous.comp (p33 v).continuous)
  (funext hon_schwartz)) f
noncomputable def p6 (j : Fin 3) (h : ℝ) : p8 →L[ℂ] p8 :=
 ((h⁻¹ : ℝ) : ℂ) •
  ((p33 (h • single j (1 : ℝ))).toContinuousLinearMap -
   ContinuousLinearMap.id ℂ p8)
lemma p63 (j : Fin 3) (h t : ℝ) (f : p8) :
  p6 j h (p0 t f) = p0 t (p6 j h f) := by
 simp only [p6, FunLike.coe_smul, FunLike.coe_sub,
  Pi.smul_apply, Pi.sub_apply, LinearIsometry.coe_toContinuousLinearMap,
  ContinuousLinearMap.id_apply, map_smul, map_sub, p135]
lemma p179 (j : Fin 3) (h : ℝ) (f : p8) :
  ((p6 j h f : p8) : R3 → ℂ) =ᵐ[volume]
   fun x => ((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • single j (1 : ℝ)) - (f : R3 → ℂ) x) := by
 set v : R3 := h • single j (1 : ℝ)
 have h1 := Lp.coeFn_smul ((h⁻¹ : ℝ) : ℂ) (p33 v f - f)
 have h2 := Lp.coeFn_sub (p33 v f) f
 have h3 := p133 v f
 filter_upwards [h1, h2, h3] with x ha hb hc
 rw [p6, FunLike.coe_smul, FunLike.coe_sub,
  Pi.smul_apply, Pi.sub_apply, LinearIsometry.coe_toContinuousLinearMap,
  ContinuousLinearMap.id_apply]
 rw [ha, Pi.smul_apply, smul_eq_mul, hb, Pi.sub_apply, hc]
lemma p41 (j : Fin 3) (h : ℝ) {f : p8} {g : R3 → ℂ}
  (hfg : (f : R3 → ℂ) =ᵐ[volume] g) :
  ((p6 j h f : p8) : R3 → ℂ) =ᵐ[volume]
   fun x => ((h⁻¹ : ℝ) : ℂ) * (g (x + h • single j (1 : ℝ)) - g x) := by
 have h1 := p179 j h f
 have h2 := (measurePreserving_add_right volume (h • single j (1 : ℝ))).quasiMeasurePreserving.ae_eq_comp hfg
 filter_upwards [h1, hfg, h2] with x ha hb hc
 rw [ha, hb]; exact congrArg (fun z => ((h⁻¹ : ℝ) : ℂ) * (z - g x)) hc
lemma p107 (f : SchwartzMap R3 ℂ) (j : Fin 3) {h : ℝ} (hh : 0 < h) :
  ‖p6 j h (f.toLp 2 volume)‖ ^ 2 ≤
   ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j (1 : ℝ))‖ ^ 2 := by
 set v : R3 := single j (1 : ℝ)
 let g : R3 → ℂ := fun y => fderiv ℝ (f : R3 → ℂ) y v
 have hg_sch : ∃ gS : SchwartzMap R3 ℂ, (gS : R3 → ℂ) = g :=
  ⟨SchwartzMap.evalCLM ℝ R3 ℂ v (SchwartzMap.fderivCLM ℝ R3 ℂ f), rfl⟩
 obtain ⟨gS, hgS⟩ := hg_sch
 have hg_cont : Continuous g := by rw [← hgS]; exact gS.continuous
 have hg_sq_int : Integrable (fun y : R3 => ‖g y‖ ^ 2) volume := by
  rw [← hgS]; exact (gS.memLp 2 volume).norm.integrable_sq
 have hpt_le : ∀ x : R3,
   ‖((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x)‖ ^ 2 ≤
   h⁻¹ * ∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2 := fun x => by
  have hftc : (f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x = ∫ θ in (0 : ℝ)..h, g (x + θ • v) := by
   have hder : ∀ θ ∈ uIcc (0 : ℝ) h, HasDerivAt (fun r : ℝ => (f : R3 → ℂ) (x + r • v)) (g (x + θ • v)) θ := fun θ _ => by
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v θ := by
     simpa using (hasDerivAt_id θ).smul_const v |>.const_add x
    exact (f.differentiableAt (x := x + θ • v)).hasFDerivAt.comp_hasDerivAt θ hline
   have hint : IntervalIntegrable (fun θ : ℝ => g (x + θ • v)) volume 0 h :=
    (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 h
   have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
   simpa only [zero_smul, add_zero] using h1.symm
  rw [hftc, intervalIntegral.integral_of_le hh.le, norm_mul, norm_real,
   norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hcs : (∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖) ^ 2 ≤
    (∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2) * h := by
   have hc : Continuous (fun θ : ℝ => ‖g (x + θ • v)‖) :=
    hg_cont.norm.comp (continuous_const.add (continuous_id.smul continuous_const))
   have hint1 : IntegrableOn (fun θ : ℝ => ‖g (x + θ • v)‖) (Ioc (0 : ℝ) h) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
   have hint2 : IntegrableOn (fun θ : ℝ => ‖g (x + θ • v)‖ ^ 2) (Ioc (0 : ℝ) h) volume :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
   have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
   have h1 := lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) h)) hconj
    (f := fun θ : ℝ => eR ‖g (x + θ • v)‖) (g := fun _ => (1 : ℝ≥0∞))
    (hc.measurable.ennreal_ofReal.aemeasurable) aemeasurable_const
   simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero, one_mul] at h1
   have hsq := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
   rw [mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
   have hlhs : (∫⁻ θ in Ioc (0 : ℝ) h, eR ‖g (x + θ • v)‖) ^ (2 : ℝ) =
     eR ((∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖) ^ 2) := by
    rw [← eRi hint1 (of_forall fun _ => norm_nonneg _),
     eRp (integral_nonneg fun _ => norm_nonneg _) (by norm_num), rpow_two]
   have hrhs : (∫⁻ θ in Ioc (0 : ℝ) h, eR ‖g (x + θ • v)‖ ^ (2 : ℝ)) * eR h =
     eR ((∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2) * h) := by
    have heq : ∫⁻ θ in Ioc (0 : ℝ) h, eR ‖g (x + θ • v)‖ ^ (2 : ℝ) =
      eR (∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2) := by
     rw [eRi hint2 (of_forall fun _ => sq_nonneg _)]
     refine lintegral_congr fun θ => ?_
     rw [eRp (norm_nonneg _) (by norm_num), rpow_two]
    rw [heq, ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _)]
   rw [hlhs, hrhs] at hsq
   exact (ofReal_le_ofReal_iff (by positivity)).mp hsq
  have hnorm_le : ‖∫ θ in Ioc (0 : ℝ) h, g (x + θ • v)‖ ^ 2 ≤ (∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖) ^ 2 :=
   pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  rw [mul_pow]
  calc (h⁻¹) ^ 2 * ‖∫ θ in Ioc (0 : ℝ) h, g (x + θ • v)‖ ^ 2
    ≤ (h⁻¹) ^ 2 * ((∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2) * h) :=
     mul_le_mul_of_nonneg_left (hnorm_le.trans hcs) (sq_nonneg _)
   _ = h⁻¹ * ∫ θ in Ioc (0 : ℝ) h, ‖g (x + θ • v)‖ ^ 2 := by field_simp [hh.ne']
 have hL2_eq : eR (‖p6 j h (f.toLp 2 volume)‖ ^ 2) =
   ∫⁻ x : R3, eR (‖((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x)‖ ^ 2) := by
  have hae := p41 j h (SchwartzMap.coeFn_toLp f 2 volume)
  have hlp : eLpNorm ((p6 j h (f.toLp 2 volume) : p8) : R3 → ℂ) 2 volume =
    (∫⁻ x : R3, eR (‖((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x)‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1; refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, eRp (norm_nonneg _) (by norm_num), rpow_two]
  rw [Lp.norm_def, ENNReal.ofReal_pow toReal_nonneg,
   ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 have htonelli : ∫⁻ x : R3, eR (‖((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x)‖ ^ 2) ≤
   eR (∫ x : R3, ‖g x‖ ^ 2) := by
  have h1 : ∀ x : R3, eR (‖((h⁻¹ : ℝ) : ℂ) * ((f : R3 → ℂ) (x + h • v) - (f : R3 → ℂ) x)‖ ^ 2) ≤
    eR h⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) h, eR (‖g (x + θ • v)‖ ^ 2) := fun x => by
   refine (ofReal_le_ofReal (hpt_le x)).trans_eq ?_
   have hint_θ : IntegrableOn (fun θ : ℝ => ‖g (x + θ • v)‖ ^ 2) (Ioc (0 : ℝ) h) volume := by
    have hc : Continuous (fun θ : ℝ => ‖g (x + θ • v)‖ ^ 2) :=
     (hg_cont.norm.pow 2).comp (continuous_const.add (continuous_id.smul continuous_const))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
   rw [ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
    eRi hint_θ (of_forall fun _ => sq_nonneg _)]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ofReal_ne_top]
  have hm : AEMeasurable (uncurry fun (x : R3) (θ : ℝ) => eR (‖g (x + θ • v)‖ ^ 2))
    (volume.prod (volume.restrict (Ioc (0 : ℝ) h))) :=
   (ENNReal.continuous_ofReal.comp ((hg_cont.norm.pow 2).comp
    (continuous_fst.add (continuous_snd.smul continuous_const)))).measurable.aemeasurable
  rw [lintegral_lintegral_swap hm]
  have hinner : ∀ θ : ℝ, ∫⁻ x : R3, eR (‖g (x + θ • v)‖ ^ 2) = eR (∫ x : R3, ‖g x‖ ^ 2) := fun θ => by
   rw [eRi hg_sq_int (of_forall fun _ => sq_nonneg _)]
   exact lintegral_add_right_eq_self (fun y => eR (‖g y‖ ^ 2)) (θ • v)
  simp_rw [hinner]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
   Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _),
   ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
  refine ofReal_le_ofReal ?_
  have : h⁻¹ * ((∫ x : R3, ‖g x‖ ^ 2) * h) = ∫ x : R3, ‖g x‖ ^ 2 := by field_simp [hh.ne']
  exact this.le
 rw [← hL2_eq] at htonelli
 exact (ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp htonelli
lemma p182 (z w : ℂ) :
  ‖(‖z‖ ^ 4 : ℂ) * z - (‖w‖ ^ 4 : ℂ) * w‖ ≤ 5 * (‖z‖ ^ 4 + ‖w‖ ^ 4) * ‖z - w‖ := by
 have hsplit : (‖z‖ ^ 4 : ℂ) * z - (‖w‖ ^ 4 : ℂ) * w =
   (‖z‖ ^ 4 : ℂ) * (z - w) + (((‖z‖ ^ 4 - ‖w‖ ^ 4 : ℝ) : ℂ)) * w := by
  push_cast; ring
 rw [hsplit]
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real,
  norm_of_nonneg (norm_nonneg _), norm_eq_abs]
 have hfac : ‖z‖ ^ 4 - ‖w‖ ^ 4 =
   (‖z‖ - ‖w‖) * (‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) := by ring
 rw [hfac, abs_mul, abs_of_nonneg (a := ‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) (by positivity)]
 have hdiff : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
 have h4 : (‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) * ‖w‖ ≤ 4 * (‖z‖ ^ 4 + ‖w‖ ^ 4) := by
  set a := ‖z‖; set b := ‖w‖
  have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := norm_nonneg _
  rcases le_total a b with hab | hba
  ·have h1 : a ^ 3 * b ≤ b ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, pow_le_pow_left₀ ha hab 3]
   have h2 : a ^ 2 * b ^ 2 ≤ b ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, pow_le_pow_left₀ ha hab 2]
   have h3 : a * b ^ 3 ≤ b ^ 4 := by nlinarith [pow_nonneg hb 3]
   nlinarith [pow_nonneg ha 4]
  ·have h1 : a ^ 3 * b ≤ a ^ 4 := by nlinarith [pow_nonneg ha 3]
   have h2 : a ^ 2 * b ^ 2 ≤ a ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, pow_le_pow_left₀ hb hba 2]
   have h3 : a * b ^ 3 ≤ a ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, pow_le_pow_left₀ hb hba 3]
   have h4' : b ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hb hba 4
   nlinarith [pow_nonneg hb 4]
 have hterm2 : |‖z‖ - ‖w‖| * (‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) * ‖w‖ ≤
   4 * (‖z‖ ^ 4 + ‖w‖ ^ 4) * ‖z - w‖ := by
  calc |‖z‖ - ‖w‖| * (‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) * ‖w‖
    = |‖z‖ - ‖w‖| * ((‖z‖ ^ 3 + ‖z‖ ^ 2 * ‖w‖ + ‖z‖ * ‖w‖ ^ 2 + ‖w‖ ^ 3) * ‖w‖) := by ring
   _ ≤ ‖z - w‖ * (4 * (‖z‖ ^ 4 + ‖w‖ ^ 4)) :=
     mul_le_mul hdiff h4 (by positivity) (norm_nonneg _)
   _ = 4 * (‖z‖ ^ 4 + ‖w‖ ^ 4) * ‖z - w‖ := by ring
 nlinarith [pow_nonneg (norm_nonneg w) 4, norm_nonneg (z - w)]
lemma p114 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  p2 ψ τ x = FourierTransform.fourierInv (fun ξ =>
   Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
    FourierTransform.fourier (ψ : R3 → ℂ) ξ) x := by
 rw [Real.fourierInv_eq]
 unfold p2 p4
 refine integral_congr_ae (of_forall fun ξ => ?_)
 rfl
end DifferenceQuotientBootstrap
end NLSCriticalH1Proof
end H1Slice

namespace OMA.Energy3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

/- Section 1: 3D partial derivatives, cutoffs, IBP, and compactly supported time derivatives -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pdc_re (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).re) x = (pdc j f x).re := by
  have h : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).re) x (e3 j) = (fderiv ℝ f x (e3 j)).re
  rw [h.fderiv]; rfl

lemma pdc_im (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).im) x = (pdc j f x).im := by
  have h : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).im) x (e3 j) = (fderiv ℝ f x (e3 j)).im
  rw [h.fderiv]; rfl

lemma pdc_ofReal_mul (j : Fin 3) {a : R3 → ℝ} {f : R3 → ℂ} {x : R3}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    pdc j (fun y => (a y : ℂ) * f y) x = (pd j a x : ℂ) * f x + (a x : ℂ) * pdc j f x := by
  have ha_c : HasFDerivAt (fun y => (a y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have h : HasFDerivAt (fun y => (a y : ℂ) * f y)
      ((a x : ℂ) • fderiv ℝ f x + f x • (Complex.ofRealCLM.comp (fderiv ℝ a x))) x :=
    ha_c.mul hf.hasFDerivAt
  change fderiv ℝ (fun y => (a y : ℂ) * f y) x (e3 j) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  change (a x : ℂ) * pdc j f x + f x * (pd j a x : ℂ) = _
  ring

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j) = fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x (e3 j)
  rw [hcomp]; rfl

lemma ibp_line_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (x₀ : R3) :
    ∫ s : ℝ, g (x₀ + s • e3 j) * pd j f (x₀ + s • e3 j) =
      - ∫ s : ℝ, pd j g (x₀ + s • e3 j) * f (x₀ + s • e3 j) := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hline_at : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x₀
  have hcont_line : Continuous (fun s : ℝ => x₀ + s • e3 j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsupp_slice : ∀ {φ : R3 → ℝ}, HasCompactSupport φ →
      HasCompactSupport (fun s : ℝ => φ (x₀ + s • e3 j)) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro s hs
    have hmem : x₀ + s • e3 j ∈ tsupport φ := subset_tsupport φ hs
    have hleR : ‖x₀ + s • e3 j‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have habs : |s| ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := by
      have h1 : |s| = ‖s • e3 j‖ := by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
      calc |s| = ‖s • e3 j‖ := h1
        _ = ‖(x₀ + s • e3 j) - x₀‖ := by congr 1; abel
        _ ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := norm_sub_le _ _
    exact abs_le.mp (by linarith [le_max_left R 0])
  have ha_supp := hsupp_slice hg_supp
  have ha'_supp := hsupp_slice hdg_supp
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (((hg.continuous.comp hcont_line).mul (hdf_cont.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)
    (((hdg_cont.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha'_supp.mul_right)
    (((hg.continuous.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)

lemma ibp_coord_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pd j f x = - ∫ x : R3, pd j g x * f x := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hint_lhs : Integrable (fun x : R3 => g x * pd j f x) volume :=
    (hg.continuous.mul hdf_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_rhs : Integrable (fun x : R3 => pd j g x * f x) volume :=
    (hdg_cont.mul hf.continuous).integrable_of_hasCompactSupport hdg_supp.mul_right
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℝ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, F (e_j.symm (s, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
    rw [integral_prod_symm _ hF']
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ s : ℝ, e_j.symm (s, y) = e_j.symm (0, y) + s • e3 j := fun s => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [e3]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e3, Fin.succAbove_ne]
  have hL : ∫ s : ℝ, g (e_j.symm (s, y)) * pd j f (e_j.symm (s, y)) =
      ∫ s : ℝ, g (e_j.symm (0, y) + s • e3 j) * pd j f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  have hR : ∫ s : ℝ, pd j g (e_j.symm (s, y)) * f (e_j.symm (s, y)) =
      ∫ s : ℝ, pd j g (e_j.symm (0, y) + s • e3 j) * f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  dsimp only
  rw [hL, hR]
  exact ibp_line_real hg hg_supp hf j (e_j.symm (0, y))

lemma ibp_coord_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  have hg_re : ContDiff ℝ 1 (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
  have hg_im : ContDiff ℝ 1 (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg
  have hf_re : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hf_im : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hgs_re : HasCompactSupport (fun x => (g x).re) := hg_supp.comp_left rfl
  have hgs_im : HasCompactSupport (fun x => (g x).im) := hg_supp.comp_left rfl
  have hdg_re_c : Continuous (pd j (fun x => (g x).re)) :=
    (hg_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_im_c : Continuous (pd j (fun x => (g x).im)) :=
    (hg_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_re_c : Continuous (pd j (fun x => (f x).re)) :=
    (hf_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_im_c : Continuous (pd j (fun x => (f x).im)) :=
    (hf_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := ibp_coord_real hg_re hgs_re hf_re j
  have h2 := ibp_coord_real hg_im hgs_im hf_im j
  have hint1 : Integrable (fun x : R3 => (g x).re * pd j (fun y => (f y).re) x) volume :=
    (hg_re.continuous.mul hdf_re_c).integrable_of_hasCompactSupport hgs_re.mul_right
  have hint2 : Integrable (fun x : R3 => (g x).im * pd j (fun y => (f y).im) x) volume :=
    (hg_im.continuous.mul hdf_im_c).integrable_of_hasCompactSupport hgs_im.mul_right
  have hint3 : Integrable (fun x : R3 => pd j (fun y => (g y).re) x * (f x).re) volume :=
    (hdg_re_c.mul hf_re.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_re (e3 j)).mul_right
  have hint4 : Integrable (fun x : R3 => pd j (fun y => (g y).im) x * (f x).im) volume :=
    (hdg_im_c.mul hf_im.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_im (e3 j)).mul_right
  have hL : (fun x : R3 => (g x * pdc j f x).re) =
      fun x => (g x).re * pd j (fun y => (f y).re) x - (g x).im * pd j (fun y => (f y).im) x := by
    ext x
    rw [Complex.mul_re, pdc_re j (hf.differentiable (by simp) x),
      pdc_im j (hf.differentiable (by simp) x)]
  have hR : (fun x : R3 => (pdc j g x * f x).re) =
      fun x => pd j (fun y => (g y).re) x * (f x).re - pd j (fun y => (g y).im) x * (f x).im := by
    ext x
    rw [Complex.mul_re, pdc_re j (hg.differentiable (by simp) x),
      pdc_im j (hg.differentiable (by simp) x)]
  rw [hL, hR, integral_sub hint1 hint2, integral_sub hint3 hint4, h1, h2]
  ring

/- Smooth radial cutoff χ_R -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun R) :=
  (cutoffBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma pd_cutoffFun_eq {R : ℝ} (j : Fin 3) (x : R3) :
    pd j (cutoffFun R) x = R⁻¹ * pd j cutoffBump (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • x)) (R⁻¹ • x) :=
    ((cutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => cutoffBump (R⁻¹ • y)) x =
      (fderiv ℝ cutoffBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3) :=
    (h2.comp x h1).fderiv
  change fderiv ℝ (fun y => cutoffBump (R⁻¹ • y)) x (e3 j) = _
  rw [hcomp]
  simp [pd, smul_eq_mul]

lemma cutoffFun_pd_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ M / R := by
  have hχ : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hb1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd j cutoffBump y| ≤ C := fun j => by
    have hc := (contDiff_infty_fderiv_apply hχ (e3 j)).continuous
    have hs := hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by dsimp only [pd]; simpa [Real.norm_eq_abs] using hC y⟩
  choose C1 hC1 using hb1
  let M : ℝ := 1 + ∑ j : Fin 3, max (C1 j) 0
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ∑ j : Fin 3, max (C1 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  refine ⟨M, hMpos, fun R hR j x => ?_⟩
  have hC1_le : C1 j ≤ M := by
    have hle : max (C1 j) 0 ≤ ∑ a : Fin 3, max (C1 a) 0 :=
      Finset.single_le_sum (fun a _ => le_max_right (C1 a) 0) (Finset.mem_univ j)
    linarith [le_max_left (C1 j) 0]
  rw [pd_cutoffFun_eq, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC1 j _).trans hC1_le) (inv_nonneg.mpr hR.le)

lemma ibp_decay_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (j : Fin 3)
    (h1 : Integrable (fun x : R3 => ‖g x‖ * ‖pdc j f x‖) volume)
    (h2 : Integrable (fun x : R3 => ‖pdc j g x‖ * ‖f x‖) volume)
    (h3 : Integrable (fun x : R3 => ‖g x‖ * ‖f x‖) volume) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  obtain ⟨M, hMpos, hM⟩ := cutoffFun_pd_bound
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
  have hR_ge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : ∀ n : ℕ,
      ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re =
        (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
          (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := fun n => by
    have hcut_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_cutoffFun (Rseq n)).of_le (by simp))
    have hcg_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) := hcut_cd.mul hg
    have hcg_supp : HasCompactSupport (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) :=
      ((hasCompactSupport_cutoffFun (hR_pos n)).comp_left Complex.ofReal_zero).mul_right
    have hibp := ibp_coord_complex_re hcg_cd hcg_supp hf j
    have hprod_eq : ∀ x : R3,
        (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
          ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re +
          ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re := fun x => by
      rw [pdc_ofReal_mul j (((contDiff_cutoffFun (Rseq n)).differentiable (by simp)) x)
        (hg.differentiable (by simp) x)]
      have hring : ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x +
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x) * f x =
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x +
          (pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x := by ring
      rw [hring, Complex.add_re]
    have ha_int : Integrable (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) :=
        Complex.continuous_re.comp (((hcut_cd.continuous.mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous))
      exact h2.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
    have hb_int : Integrable (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) :=
        Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp
            ((contDiff_infty_fderiv_apply (contDiff_cutoffFun (Rseq n)) (e3 j)).continuous)).mul
            hg.continuous).mul hf.continuous)
      exact (h3.const_mul M).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
            ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
          _ = |pd j (cutoffFun (Rseq n)) x| * ‖g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (M / Rseq n) * ‖g x‖ * ‖f x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ M * (‖g x‖ * ‖f x‖) := by
              have hdiv : M / Rseq n ≤ M := div_le_self hMpos.le (hR_ge1 n)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [hibp]
    have heq : ∫ x : R3, (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
        (∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) +
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := by
      simp_rw [hprod_eq]
      exact integral_add ha_int hb_int
    rw [heq]; ring
  have hcut_tendsto : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    symm
    exact cutoffFun_eq_one_of_norm_le (hR_pos n) (by
      have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      dsimp only [Rseq]; linarith)
  have hL_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
      atTop (𝓝 (∫ x : R3, (g x * pdc j f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖pdc j f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hg.continuous).mul
          ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))).aestronglyMeasurable)
      h1
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖g x‖ * ‖pdc j f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖g x‖ * ‖pdc j f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖g x‖ * ‖pdc j f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x))
            atTop (𝓝 ((1 : ℂ) * g x * pdc j f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (g x)).mul_const (pdc j f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
            atTop (𝓝 (((1 : ℂ) * g x * pdc j f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR1_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
      atTop (𝓝 (∫ x : R3, (pdc j g x * f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖pdc j g x‖ * ‖f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous)).aestronglyMeasurable)
      h2
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x))
            atTop (𝓝 ((1 : ℂ) * pdc j g x * f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (pdc j g x)).mul_const (f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
            atTop (𝓝 (((1 : ℂ) * pdc j g x * f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR2_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| ≤
        (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := fun n => by
      calc |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
          ≤ ∫ x : R3, |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
        _ ≤ ∫ x : R3, (M / Rseq n) * (‖g x‖ * ‖f x‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (h3.const_mul (M / Rseq n)) (Eventually.of_forall fun x => ?_)
            calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
              _ = |pd j (cutoffFun (Rseq n)) x| * (‖g x‖ * ‖f x‖) := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              _ ≤ (M / Rseq n) * (‖g x‖ * ‖f x‖) :=
                  mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := integral_const_mul _ _
    have hzero : Tendsto (fun n : ℕ => (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using hinv.mul_const (∫ x : R3, ‖g x‖ * ‖f x‖)
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hbound n) hzero
  have hcomb : Tendsto (fun n : ℕ =>
      (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re))
      atTop (𝓝 (- ∫ x : R3, (pdc j g x * f x).re)) := by
    simpa only [sub_zero] using hR1_lim.neg.sub hR2_lim
  exact tendsto_nhds_unique hL_lim (by simpa only [← hstep] using hcomb)

lemma sol_contDiff_space {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ fun x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp

lemma sol_contDiffAt_open {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry s.u) (t, x) := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) := by
    have hopen : IsOpen (Ioo (-l) l ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (s.smooth (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem

lemma contDiffOn_spatial_pdc {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => pdc j (fun y => F (p.1, y)) p.2) (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) :=
    hF.fderivWithin hud (by simp)
  have hclm : ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p ((0 : ℝ), e3 j))
      (Icc (-l) l ×ˢ univ) := hfd.clm_apply contDiffOn_const
  refine hclm.congr fun p hp => ?_
  have hline : HasFDerivWithinAt (fun y : R3 => (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    (hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hFp : HasFDerivWithinAt F (fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p)
      (Icc (-l) l ×ˢ univ) p :=
    (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun y : R3 => F (p.1, y))
      ((fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 := by
    rw [← hasFDerivWithinAt_univ]
    have hmap : Set.MapsTo (fun y : R3 => (p.1, y)) univ (Icc (-l) l ×ˢ (univ : Set R3)) :=
      fun y _ => ⟨hp.1, mem_univ y⟩
    exact hFp.comp p.2 hline hmap
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (e3 j) = _
  rw [hcomp.fderiv]
  rfl

lemma continuousOn_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F : ℝ → E → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0) :
    ContinuousOn (fun t => ∫ x : E, F t x ∂μ) (Icc (-l) l) := by
  have hcomp_IK : IsCompact (Icc (-l) l ×ˢ K) := isCompact_Icc.prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_IK.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro t ht
    have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx, hsupp t ht x hx, norm_zero, le_refl]
  · refine Eventually.of_forall fun x => ?_
    exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ x⟩)

lemma hasDerivAt_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  let δ : ℝ := min (t - (-l)) (l - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) two_pos
  have hball_sub : Metric.ball t δ ⊆ Ioo (-l) l := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall t δ ⊆ Icc (-l) l := by
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcomp_K : IsCompact (Metric.closedBall t δ ×ˢ K) := (isCompact_closedBall t δ).prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hcb_sub (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun τ hτ => ?_
    have hc : Continuous (F τ) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self (hball_sub hτ), mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    let b0 : E → ℝ := Set.indicator K (fun _ => max M0 0)
    have hb0 : Integrable b0 μ :=
      (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    refine hb0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [b0, Set.indicator_of_mem hx]
      exact (hM0 x hx).trans (le_max_left _ _)
    · simp only [b0, Set.indicator_of_notMem hx, (hsupp t (Ioo_subset_Icc_self ht) x hx).1,
        norm_zero, le_refl]
  · have hc : Continuous (F' t) := continuousOn_univ.mp
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hτ_cb : τ ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hτ
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (τ, x) ⟨hτ_cb, hx⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hx,
        (hsupp τ (hcb_sub hτ_cb) x hx).2, norm_zero, le_refl]
  · refine Eventually.of_forall fun x τ hτ => hderiv τ (hball_sub hτ) x

/- Section 2: 3D Gagliardo-Nirenberg-Sobolev inequality for Schwartz functions -/

noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzPdc_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzPdc j f x = pdc j f x := rfl

lemma schwartz_integrable_pow (f : SchwartzMap R3 ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : R3 => ‖f x‖ ^ k) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
  refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx (k - 1)) (norm_nonneg _)

lemma schwartz_integrable_mul_norm (f g : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => ‖f x‖ * ‖g x‖) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖g x‖) volume := g.integrable.norm
  refine (h1.const_mul C).mono' (f.continuous.norm.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

noncomputable def r3EquivProd : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma r3EquivProd_mp :
    MeasurePreserving r3EquivProd (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

noncomputable def mkR3 (a b c : ℝ) : R3 := r3EquivProd.symm (a, (b, c))

lemma mkR3_coord (a b c : ℝ) :
    (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 0 = a; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 1 = b; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 2 = c; simp

lemma mkR3_add_e3 (a b c s : ℝ) :
    mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
    mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
    mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord (a + s) b c).1, (mkR3_coord (a + s) b c).2.1,
        (mkR3_coord (a + s) b c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a (b + s) c).1, (mkR3_coord a (b + s) c).2.1,
        (mkR3_coord a (b + s) c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a b (c + s)).1, (mkR3_coord a b (c + s)).2.1,
        (mkR3_coord a b (c + s)).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]

lemma lintegral_r3_eq_triple (F : R3 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : R3, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F (mkR3 a b c) := by
  rw [← r3EquivProd_mp.symm.lintegral_comp_emb r3EquivProd.symm.measurableEmbedding F]
  have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => F (r3EquivProd.symm p)) :=
    hF.comp r3EquivProd.symm.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : Measurable (fun q : ℝ × ℝ => F (r3EquivProd.symm (a, q))) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]
  rfl

lemma lintegral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  have h1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h1] at h
  exact h

lemma loomis_whitney_lintegral {H0 H1 H2 : ℝ → ℝ → ℝ≥0∞}
    (h0 : Measurable (Function.uncurry H0))
    (h1 : Measurable (Function.uncurry H1))
    (h2 : Measurable (Function.uncurry H2)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
      H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
  have hm0_c : ∀ b : ℝ, Measurable (fun c : ℝ => H0 b c) := fun b =>
    h0.comp (measurable_const.prodMk measurable_id)
  have hm1_c : ∀ a : ℝ, Measurable (fun c : ℝ => H1 a c) := fun a =>
    h1.comp (measurable_const.prodMk measurable_id)
  have hm0_b : Measurable (fun b : ℝ => ∫⁻ c : ℝ, H0 b c) :=
    h0.lintegral_prod_right'
  have hm1_a : Measurable (fun a : ℝ => ∫⁻ c : ℝ, H1 a c) :=
    h1.lintegral_prod_right'
  have hm2_b : ∀ a : ℝ, Measurable (fun b : ℝ => H2 a b) := fun a =>
    h2.comp (measurable_const.prodMk measurable_id)
  have hm2_a : Measurable (fun a : ℝ => ∫⁻ b : ℝ, H2 a b) :=
    h2.lintegral_prod_right'
  have hstep1 : ∀ a b : ℝ,
      (∫⁻ c : ℝ, H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := fun a b => by
    have hprod_m : Measurable (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) :=
      ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
    have hrw : (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) =
        fun c => H2 a b ^ (1 / 2 : ℝ) * (H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) := by
      funext c; ring
    rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
  have hstep2 : ∀ a : ℝ,
      (∫⁻ b : ℝ, ∫⁻ c : ℝ,
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := fun a => by
    have hprod_m : Measurable (fun b : ℝ => H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
      ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
    calc (∫⁻ b : ℝ, ∫⁻ c : ℝ,
            H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
        ≤ ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
            (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := lintegral_mono (hstep1 a)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul _ hprod_m]
          refine lintegral_congr fun b => by ring
      _ ≤ (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ((∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
              (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (lintegral_cs (hm2_b a).aemeasurable hm0_b.aemeasurable)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by ring
  have hprod_m3 : Measurable (fun a : ℝ => (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
    (hm1_a.pow_const _).mul (hm2_a.pow_const _)
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
      ≤ ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := lintegral_mono hstep2
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hprod_m3]
        refine lintegral_congr fun a => by ring
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ((∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (lintegral_cs hm1_a.aemeasurable hm2_a.aemeasurable)
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by ring

lemma schwartz_norm_pow4_le_line (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ENNReal.ofReal (‖f x‖ ^ 4) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
  have hderiv_pow4 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4)
        (4 * ‖f (x + s • e3 j)‖ ^ 2 *
          (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := fun s => by
    have hf_d : HasDerivAt (fun r : ℝ => f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hre : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have him : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have hnsq : HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2)
        (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
      have h1 : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2)
          ((2 : ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
           (2 : ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
        (hre.pow 2).add (him.pow 2)
      have hfun : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2) =
          fun r => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2 := by
        ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfun]
      convert h1 using 1
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h4 : HasDerivAt (fun r : ℝ => (‖f (x + r • e3 j)‖ ^ 2) ^ 2)
        ((2 : ℕ) * (‖f (x + s • e3 j)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
      hnsq.pow 2
    have hfun4 : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4) =
        fun r => (‖f (x + r • e3 j)‖ ^ 2) ^ 2 := by
      ext r; ring
    rw [hfun4]
    convert h4 using 1
    norm_num; ring
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
    intro R hR
    let g' : ℝ → ℝ := fun s =>
      4 * ‖f (x + s • e3 j)‖ ^ 2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
    have hg'_cont : Continuous g' := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfc : Continuous (fun s : ℝ => f (x + s • e3 j)) := f.continuous.comp hcl
      have hdfc : Continuous (fun s : ℝ => pdc j f (x + s • e3 j)) :=
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous).comp hcl
      exact (continuous_const.mul (hfc.norm.pow 2)).mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
    have hftc : ∫ s in (-R)..0, g' s = ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
      simpa only [zero_smul, add_zero] using h
    have hpw : ∀ s : ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := fun s => by
      dsimp only [g']
      have hre : (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re ≤
          ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by
        calc (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
            ≤ ‖starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by rw [norm_mul, Complex.norm_conj]
      calc 4 * ‖f (x + s • e3 j)‖ ^ 2 *
              (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
          ≤ 4 * ‖f (x + s • e3 j)‖ ^ 2 * (‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖) :=
            mul_le_mul_of_nonneg_left hre (by positivity)
        _ = 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by ring
    have hmaj_cont : Continuous (fun s : ℝ => 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
        (((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.comp hcl).norm)
    have hle_real : ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 ≤
        ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
        (fun s _ => hpw s)
    calc ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4)
        ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ofReal_integral_eq_lintegral_ofReal
            (hmaj_cont.integrableOn_Ioc)
            (Eventually.of_forall fun _ => by positivity)
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          setLIntegral_le_lintegral _ _
  have hlim_zero : Tendsto (fun n : ℕ => ‖f (x + (-(n : ℝ)) • e3 j)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 1 0
    have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n : ℝ) →
        ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C / ((n : ℝ) - ‖x‖) := fun n hn => by
      have hdec := hC (x + (-(n : ℝ)) • e3 j)
      have hnorm_ge : (n : ℝ) - ‖x‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ := by
        have h1 : (n : ℝ) = ‖(-(n : ℝ)) • e3 j‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), norm_e3, mul_one]
        have h2 : ‖(-(n : ℝ)) • e3 j‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := by
          calc ‖(-(n : ℝ)) • e3 j‖ = ‖(x + (-(n : ℝ)) • e3 j) - x‖ := by congr 1; abel
            _ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := norm_sub_le _ _
        linarith
      have hpos : 0 < (n : ℝ) - ‖x‖ := by linarith
      have hmul : ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
        have hdec' : ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
          change ‖x + (-(n : ℝ)) • e3 j‖ * ‖f.toFun (x + (-(n : ℝ)) • e3 j)‖ ≤ C
          simpa only [pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] using hdec
        calc ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖
            ≤ ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ :=
              mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _)
          _ ≤ C := hdec'
      exact (le_div_iff₀' hpos).mpr hmul
    have hdiv0 : Tendsto (fun n : ℕ => C / ((n : ℝ) - ‖x‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
  have hsub_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4))
      atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 4))) := by
    have h4 : Tendsto (fun n : ℕ => ‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4) atTop (𝓝 (‖f x‖ ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
  exact le_of_tendsto hsub_lim (Eventually.of_forall fun (n : ℕ) => hbound_R (n : ℝ) (Nat.cast_nonneg n))

lemma sobolev_lintegral_bound (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 0 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 1 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 2 f x‖)) ^ (1 / 2 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hG_meas : ∀ j : Fin 3, Measurable (G j) := fun j =>
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.mul (f.continuous.norm.pow 3)).mul
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm)).measurable)
  let H0 : ℝ → ℝ → ℝ≥0∞ := fun b c => ∫⁻ a : ℝ, G 0 (mkR3 a b c)
  let H1 : ℝ → ℝ → ℝ≥0∞ := fun a c => ∫⁻ b : ℝ, G 1 (mkR3 a b c)
  let H2 : ℝ → ℝ → ℝ≥0∞ := fun a b => ∫⁻ c : ℝ, G 2 (mkR3 a b c)
  have hmk_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
    r3EquivProd.symm.measurable
  have hH0_meas : Measurable (Function.uncurry H0) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH1_meas : Measurable (Function.uncurry H1) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
      (hG_meas 1).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH2_meas : Measurable (Function.uncurry H2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 2).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hpt_bound : ∀ a b c : ℝ,
      ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) ≤
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) := fun a b c => by
    have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H0 b c := by
      have h := schwartz_norm_pow4_le_line f 0 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H0, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := fun s =>
        (mkR3_add_e3 a b c s).1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖ ^ 3 * ‖pdc 0 f (mkR3 r b c)‖)) a
    have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H1 a c := by
      have h := schwartz_norm_pow4_le_line f 1 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H1, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := fun s =>
        (mkR3_add_e3 a b c s).2.1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖ ^ 3 * ‖pdc 1 f (mkR3 a r c)‖)) b
    have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H2 a b := by
      have h := schwartz_norm_pow4_le_line f 2 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H2, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := fun s =>
        (mkR3_add_e3 a b c s).2.2.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖ ^ 3 * ‖pdc 2 f (mkR3 a b r)‖)) c
    have hpow : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) =
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖f (mkR3 a b c)‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast ‖f (mkR3 a b c)‖ 6]
      congr 1; norm_num
    rw [hpow]
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
      (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))
  have hH0_tot : (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) = ∫⁻ x : R3, G 0 x := by
    rw [lintegral_r3_eq_triple (G 0) (hG_meas 0)]
    have hm0 : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm1 : AEMeasurable (Function.uncurry fun a b : ℝ => ∫⁻ c : ℝ, G 0 (mkR3 a b c))
        (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1]
    refine lintegral_congr fun b => ?_
    have hm2 : AEMeasurable (Function.uncurry fun a c : ℝ => G 0 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 0).comp (hmk_meas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH1_tot : (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) = ∫⁻ x : R3, G 1 x := by
    rw [lintegral_r3_eq_triple (G 1) (hG_meas 1)]
    refine lintegral_congr fun a => ?_
    have hm2 : AEMeasurable (Function.uncurry fun b c : ℝ => G 1 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 1).comp (hmk_meas.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH2_tot : (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) = ∫⁻ x : R3, G 2 x := by
    rw [lintegral_r3_eq_triple (G 2) (hG_meas 2)]
  have hf6_m : Measurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable
  rw [lintegral_r3_eq_triple (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) hf6_m]
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6))
      ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) :=
        lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => hpt_bound a b c
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) :=
        loomis_whitney_lintegral hH0_meas hH1_meas hH2_meas
    _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]

lemma sobolev_L6_le_H1 (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hlw : (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := sobolev_lintegral_bound f
  have hGj_le : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ≤
        ENNReal.ofReal 4 *
          (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2)) ^ (1 / 2 : ℝ) := fun j => by
    have hrw : ∀ x : R3, G j x =
        ENNReal.ofReal 4 *
          (ENNReal.ofReal (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ)) := fun x => by
      dsimp only [G]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) = ‖f x‖ ^ 3 := by
        rw [← Real.rpow_natCast ‖f x‖ 6, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖f x‖ 3]
        congr 1; norm_num
      have h2 : (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖pdc j f x‖ := by
        rw [← Real.rpow_natCast ‖pdc j f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h1, h2]; ring
    simp_rw [hrw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs
      (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
  -- Convert lintegrals to Bochner integrals and finish algebraically
  have hf6_int : Integrable (fun x : R3 => ‖f x‖ ^ 6) volume := schwartz_integrable_pow f 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j f x‖ ^ 2) volume := fun j =>
    schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  set I6 : ℝ := ∫ x : R3, ‖f x‖ ^ 6
  set D : Fin 3 → ℝ := fun j => ∫ x : R3, ‖pdc j f x‖ ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hD_nn : ∀ j : Fin 3, 0 ≤ D j := fun j => integral_nonneg fun _ => by positivity
  have hI6_eq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6) = ENNReal.ofReal I6 :=
    (ofReal_integral_eq_lintegral_ofReal hf6_int (Eventually.of_forall fun _ => by positivity)).symm
  have hD_eq : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2) = ENNReal.ofReal (D j) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hdu2_int j) (Eventually.of_forall fun _ => by positivity)).symm
  have hGj_real : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D j ^ (1 / 4 : ℝ)) := fun j => by
    have h := ENNReal.rpow_le_rpow (hGj_le j) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hI6_eq, hD_eq j] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hI6_nn (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hD_nn j) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]
  have hcomb_enn : ENNReal.ofReal I6 ≤
      ENNReal.ofReal (8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) := by
    rw [← hI6_eq]
    calc (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6))
        ≤ (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := hlw
      _ ≤ ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) :=
          mul_le_mul' (mul_le_mul' (hGj_real 0) (hGj_real 1)) (hGj_real 2)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hp3 : I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) = I6 ^ (3 / 4 : ℝ) := by
            rcases eq_or_lt_of_le hI6_nn with h0 | hpos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
          calc 2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))
              = 8 * (I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ)) *
                (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [hp3]
  have hcomb : I6 ≤ 8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb_enn
    rwa [ENNReal.toReal_ofReal hI6_nn, ENNReal.toReal_ofReal (by positivity)] at h
  have hI6_le_prod : I6 ≤ 4096 * (D 0 * D 1 * D 2) := by
    rcases eq_or_lt_of_le hI6_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h14 : I6 ^ (1 / 4 : ℝ) ≤ 8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
        have hmul : I6 ^ (1 / 4 : ℝ) * I6 ^ (3 / 4 : ℝ) = I6 := by
          rw [← Real.rpow_add hpos]; norm_num
        have hpos34 : 0 < I6 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
        nlinarith [hcomb, hmul]
      have hpow4 := pow_le_pow_left₀ (by positivity) h14 4
      have h4_eq : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
        rw [← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hy]; norm_num
      calc I6 = (I6 ^ (1 / 4 : ℝ)) ^ 4 := (h4_eq I6 hI6_nn).symm
        _ ≤ (8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) ^ 4 := hpow4
        _ = 4096 * ((D 0 ^ (1 / 4 : ℝ)) ^ 4 * (D 1 ^ (1 / 4 : ℝ)) ^ 4 * (D 2 ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = 4096 * (D 0 * D 1 * D 2) := by
            rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
  set S : ℝ := ∑ j : Fin 3, D j
  have hS_ge : ∀ j : Fin 3, D j ≤ S := fun j =>
    Finset.single_le_sum (fun i _ => hD_nn i) (Finset.mem_univ j)
  have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hD_nn i
    calc D 0 * D 1 * D 2 ≤ S * S * S :=
          mul_le_mul (mul_le_mul (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
      _ = S ^ 3 := by ring
  exact hI6_le_prod.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))

/- Section 3: Algebraic inequalities, L^2 norm helpers, and continuity from C0H1 -/

lemma lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
    ∫ x : R3, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlint : ∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖g x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)).symm
  have hel : eLpNorm g 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm (g x),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hnorm : ‖g‖ = (∫ x : R3, ‖g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, hel, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

lemma young_pow5_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 5 * b ≤ (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 := by
  have hfact : (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 - a ^ 5 * b =
      (1 / 6) * (b - a) ^ 2 * (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    ring
  have hnn : 0 ≤ (1 / 6) * (b - a) ^ 2 *
      (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    positivity
  linarith

lemma young_pow5_scaled {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a ^ 5 * b ≤ (5 / 6) * δ ^ 6 * a ^ 6 + (1 / 6) * δ ^ (-30 : ℤ) * b ^ 6 := by
  have h := young_pow5_mul (a := δ * a) (b := δ⁻¹ ^ 5 * b) (by positivity) (by positivity)
  have hL : (δ * a) ^ 5 * (δ⁻¹ ^ 5 * b) = a ^ 5 * b := by
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
  have hR1 : (δ * a) ^ 6 = δ ^ 6 * a ^ 6 := by ring
  have hR2 : (δ⁻¹ ^ 5 * b) ^ 6 = δ ^ (-30 : ℤ) * b ^ 6 := by
    rw [mul_pow, ← pow_mul, inv_pow, zpow_neg, show (30 : ℤ) = ((30 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hL, hR1, hR2] at h
  linarith

lemma abs_pow6_sub_pow6_le (z w : ℂ) :
    |‖z‖ ^ 6 - ‖w‖ ^ 6| ≤ 1500 * ‖w‖ ^ 5 * ‖z - w‖ + 1500 * ‖z - w‖ ^ 6 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hfact : a ^ 6 - b ^ 6 =
      (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by ring
  have hsum_nn : 0 ≤ a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 := by
    positivity
  have hsum_le : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
      6 * (2 * b + d) ^ 5 := by
    have h1 : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
        6 * (a + b) ^ 5 := by
      have hexp : 6 * (a + b) ^ 5 -
          (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) =
          5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 + 29 * a * b ^ 4 + 5 * b ^ 5 := by
        ring
      have hnn : 0 ≤ 5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 +
          29 * a * b ^ 4 + 5 * b ^ 5 := by positivity
      linarith
    have h2 : (a + b) ^ 5 ≤ (2 * b + d) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    linarith
  have h2bd : (2 * b + d) ^ 5 ≤ 243 * (b ^ 5 + d ^ 5) := by
    rcases le_total b d with hbd | hdb
    · calc (2 * b + d) ^ 5 ≤ (3 * d) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * d ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hb0 5]
    · calc (2 * b + d) ^ 5 ≤ (3 * b) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * b ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hd0 5]
  rw [hfact, abs_mul, abs_of_nonneg hsum_nn]
  calc |a - b| * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      ≤ d * (6 * (2 * b + d) ^ 5) := mul_le_mul hab hsum_le hsum_nn hd0
    _ ≤ d * (6 * (243 * (b ^ 5 + d ^ 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2bd (by norm_num)) hd0
    _ = 1458 * b ^ 5 * d + 1458 * d ^ 6 := by ring
    _ ≤ 1500 * b ^ 5 * d + 1500 * d ^ 6 := by
        have h1 : 0 ≤ b ^ 5 * d := by positivity
        have h2 : 0 ≤ d ^ 6 := by positivity
        linarith

lemma norm_pow4_mul_sub_le (z w : ℂ) :
    ‖((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w‖ ≤
      450 * ‖w‖ ^ 4 * ‖z - w‖ + 450 * ‖z - w‖ ^ 5 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hsplit : ((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w =
      ((‖z‖ ^ 4 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 4 - ‖w‖ ^ 4 : ℝ) : ℂ) * w) := by
    push_cast; ring
  rw [hsplit]
  have htri := norm_add_le (((a ^ 4 : ℝ) : ℂ) * (z - w)) ((((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w))
  have h1 : ‖((a ^ 4 : ℝ) : ℂ) * (z - w)‖ = a ^ 4 * d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖ = |a ^ 4 - b ^ 4| * b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4fact : |a ^ 4 - b ^ 4| ≤ 4 * (2 * b + d) ^ 3 * d := by
    have heq : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    have hnn : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
    have hle : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (2 * b + d) ^ 3 := by
      have hsub1 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (a + b) ^ 3 := by
        have hexp : 4 * (a + b) ^ 3 - (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) =
            3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by ring
        have hp : 0 ≤ 3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by positivity
        linarith
      have hsub2 : (a + b) ^ 3 ≤ (2 * b + d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    rw [heq, abs_mul, abs_of_nonneg hnn]
    calc |a - b| * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
        ≤ d * (4 * (2 * b + d) ^ 3) := mul_le_mul hab hle hnn hd0
      _ = 4 * (2 * b + d) ^ 3 * d := by ring
  have hsum4 : a ^ 4 + 4 * (2 * b + d) ^ 3 * b ≤ 450 * (b ^ 4 + d ^ 4) := by
    have h1a : a ^ 4 ≤ (2 * b + d) ^ 4 := pow_le_pow_left₀ ha0 (by linarith) 4
    have h2b : 4 * (2 * b + d) ^ 3 * b ≤ 4 * (2 * b + d) ^ 4 := by
      have h3 : (2 * b + d) ^ 3 * b ≤ (2 * b + d) ^ 3 * (2 * b + d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc 4 * (2 * b + d) ^ 3 * b = 4 * ((2 * b + d) ^ 3 * b) := by ring
        _ ≤ 4 * ((2 * b + d) ^ 3 * (2 * b + d)) := by linarith
        _ = 4 * (2 * b + d) ^ 4 := by ring
    have h3c : (2 * b + d) ^ 4 ≤ 81 * (b ^ 4 + d ^ 4) := by
      rcases le_total b d with hbd | hdb
      · calc (2 * b + d) ^ 4 ≤ (3 * d) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * d ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hb0 4]
      · calc (2 * b + d) ^ 4 ≤ (3 * b) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * b ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hd0 4]
    have hbd_nn : 0 ≤ b ^ 4 + d ^ 4 := by positivity
    linarith
  calc ‖((a ^ 4 : ℝ) : ℂ) * (z - w) + (((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖
      ≤ a ^ 4 * d + |a ^ 4 - b ^ 4| * b := by rw [← h1, ← h2]; exact htri
    _ ≤ a ^ 4 * d + 4 * (2 * b + d) ^ 3 * d * b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h4fact hb0)
    _ = (a ^ 4 + 4 * (2 * b + d) ^ 3 * b) * d := by ring
    _ ≤ (450 * (b ^ 4 + d ^ 4)) * d := mul_le_mul_of_nonneg_right hsum4 hd0
    _ = 450 * b ^ 4 * d + 450 * d ^ 5 := by ring

lemma c0h1_grad_L2_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
        fun x => (schwartzPdc j (f₁ - f₂)) x := by
      ext x
      have hsub : (fun y : R3 => (f₁ - f₂) y) = fun y => s.u t₁ y - s.u t₂ y := by
        ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
      change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (fun y => (f₁ - f₂) y) x (e3 j)
      rw [hsub]
      have hd1 := (sol_contDiff_space s ht₁).differentiable (by simp) x
      have hd2 := (sol_contDiff_space s ht₂).differentiable (by simp) x
      rw [fderiv_fun_sub hd1 hd2]; rfl
    have heq2 : (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f₁ - f₂)) x‖ ^ 2 := by
      ext x; rw [congrFun heq x]
    rw [heq2]
    exact schwartz_integrable_pow (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t₁ - v t₂) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
      (Lp.memLp (v t₁ - v t₂))
  rw [← lp_norm_sq_eq_integral (v t₁ - v t₂)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t₁ ht₁, hv t₂ ht₂, Lp.coeFn_sub (v t₁) (v t₂)] with x hx1 hx2 hsub
  have hle : ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ≤ ‖(v t₁ - v t₂) x‖ := by
    have heq : pdc j (s.u t₁) x - pdc j (s.u t₂) x = ((v t₁ - v t₂) x) (e3 j) := by
      dsimp only [pdc]
      rw [hx1, hx2, hsub, Pi.sub_apply, sub_apply]
    rw [heq]
    calc ‖((v t₁ - v t₂) x) (e3 j)‖ ≤ ‖(v t₁ - v t₂) x‖ * ‖e3 j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(v t₁ - v t₂) x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_grad_L2_self_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t : ℝ} (ht : t ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2 ≤ ‖v t‖ ^ 2 := by
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t))).mp (Lp.memLp (v t))
  rw [← lp_norm_sq_eq_integral (v t)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t ht] with x hx
  have hle : ‖pdc j (s.u t) x‖ ≤ ‖v t x‖ := by
    dsimp only [pdc]; rw [hx]
    calc ‖(v t x) (e3 j)‖ ≤ ‖v t x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖v t x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_u_diff_L6_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) :
    ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 ≤ 4096 * (3 * ‖v t₁ - v t₂‖ ^ 2) ^ 3 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hsob := sobolev_L6_le_H1 (f₁ - f₂)
  have hfeq : ∀ x : R3, (f₁ - f₂) x = s.u t₁ x - s.u t₂ x := fun x => by
    change f₁ x - f₂ x = s.u t₁ x - s.u t₂ x; rw [hf₁, hf₂]
  have hpdc_eq : ∀ j : Fin 3, ∀ x : R3,
      pdc j (⇑(f₁ - f₂)) x = pdc j (s.u t₁) x - pdc j (s.u t₂) x := fun j x => by
    have hfun : (⇑(f₁ - f₂) : R3 → ℂ) = fun y => s.u t₁ y - s.u t₂ y := funext hfeq
    change fderiv ℝ (⇑(f₁ - f₂)) x (e3 j) = _
    rw [hfun, fderiv_fun_sub ((sol_contDiff_space s ht₁).differentiable (by simp) x)
      ((sol_contDiff_space s ht₂).differentiable (by simp) x)]
    rfl
  have hL : (∫ x : R3, ‖(f₁ - f₂) x‖ ^ 6) = ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hfeq x])
  have hR : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (⇑(f₁ - f₂)) x‖ ^ 2) =
      ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hpdc_eq j x])
  rw [hL, hR] at hsob
  have hsum_le : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) ≤
      3 * ‖v t₁ - v t₂‖ ^ 2 := by
    calc (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2)
        ≤ ∑ _j : Fin 3, ‖v t₁ - v t₂‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => c0h1_grad_L2_le s hv ht₁ ht₂ j
      _ = 3 * ‖v t₁ - v t₂‖ ^ 2 := by simp
  exact hsob.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum_le 3)
    (by norm_num))

lemma abs_int_sq_sub_le {f g : R3 → ℂ}
    (hf : Integrable (fun x : R3 => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume)
    (hd : Integrable (fun x : R3 => ‖f x - g x‖ ^ 2) volume)
    {c : ℝ} (hc : 0 < c) :
    |(∫ x : R3, ‖f x‖ ^ 2) - (∫ x : R3, ‖g x‖ ^ 2)| ≤
      c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
  rw [← integral_sub hf hg]
  calc |∫ x : R3, (‖f x‖ ^ 2 - ‖g x‖ ^ 2)|
      ≤ ∫ x : R3, |‖f x‖ ^ 2 - ‖g x‖ ^ 2| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : R3 => ‖f x‖ ^ 2 - ‖g x‖ ^ 2)
    _ ≤ ∫ x : R3, (c * ‖g x‖ ^ 2 + (1 + 1 / c) * ‖f x - g x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hg.const_mul c).add (hd.const_mul (1 + 1 / c))) (Eventually.of_forall fun x => ?_)
        set a := ‖f x‖
        set b := ‖g x‖
        set d := ‖f x - g x‖
        have hab : |a - b| ≤ d := abs_norm_sub_norm_le _ _
        have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
        have hsq : |a ^ 2 - b ^ 2| ≤ 2 * b * d + d ^ 2 := by
          rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ a + b)]
          calc |a - b| * (a + b) ≤ d * (2 * b + d) :=
                mul_le_mul hab (by linarith) (by positivity) (norm_nonneg _)
            _ = 2 * b * d + d ^ 2 := by ring
        have hamgm : 2 * b * d ≤ c * b ^ 2 + (1 / c) * d ^ 2 := by
          have h0 : 0 ≤ (c * b - d) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
          have hexp : c * b ^ 2 + (1 / c) * d ^ 2 - 2 * b * d = (c * b - d) ^ 2 / c := by
            field_simp; ring
          linarith
        linarith
    _ = c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
        rw [integral_add (hg.const_mul c) (hd.const_mul (1 + 1 / c)),
          integral_const_mul, integral_const_mul]

lemma continuousOn_kinetic_coord {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hdu0_int : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
  set K0 : ℝ := ‖v t₀‖
  have hK0_nn : 0 ≤ K0 := norm_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := min 1 (ε / (2 * (2 * K0 + 2)))
  have hr0_pos : 0 < r0 := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_le1 : ‖v t - v t₀‖ ≤ 1 := hvd.le.trans (min_le_left _ _)
  have hvd_kin : ‖v t - v t₀‖ ≤ ε / (2 * (2 * K0 + 2)) := hvd.le.trans (min_le_right _ _)
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hdiff_j := c0h1_grad_L2_le s hv ht ht₀ j
  have h0_j := c0h1_grad_L2_self_le s hv ht₀ j
  have hdiff_int_j : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  rw [Real.dist_eq]
  set D0 : ℝ := |(∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) - (∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2)|
  have hcs : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 + (1 + 1 / c) * ‖v t - v t₀‖ ^ 2 := fun c hc =>
    (abs_int_sq_sub_le hdu_int hdu0_int hdiff_int_j hc).trans
      (add_le_add (mul_le_mul_of_nonneg_left h0_j hc.le)
        (mul_le_mul_of_nonneg_left hdiff_j (by positivity)))
  have hle_bound : D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := by
    by_cases h0 : ‖v t - v t₀‖ = 0
    · have hD0_le : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 := fun c hc => by
        have h := hcs c hc
        rw [h0] at h
        nlinarith
      have hD0_z : D0 = 0 := by
        by_contra hne
        have hpos : 0 < D0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have h1 := hD0_le (D0 / (2 * (K0 ^ 2 + 1))) (div_pos hpos (by positivity))
        have hlt : D0 / (2 * (K0 ^ 2 + 1)) * K0 ^ 2 < D0 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [hD0_z]; positivity
    · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      by_cases hK0 : K0 = 0
      · have h := hcs 1 one_pos
        rw [hK0] at h
        nlinarith [hvd_le1, hK0_nn]
      · have hK0_pos : 0 < K0 := lt_of_le_of_ne hK0_nn (Ne.symm hK0)
        have h := hcs (‖v t - v t₀‖ / K0) (div_pos hpos hK0_pos)
        have hsimp : (‖v t - v t₀‖ / K0) * K0 ^ 2 +
            (1 + 1 / (‖v t - v t₀‖ / K0)) * ‖v t - v t₀‖ ^ 2 =
            2 * K0 * ‖v t - v t₀‖ + ‖v t - v t₀‖ ^ 2 := by
          have h1 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
          have h2 : K0 ≠ 0 := hK0_pos.ne'
          field_simp; ring
        rw [hsimp] at h
        nlinarith [hvd_le1]
  calc D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := hle_bound
    _ ≤ (2 * K0 + 2) * (ε / (2 * (2 * K0 + 2))) := mul_le_mul_of_nonneg_left hvd_kin (by positivity)
    _ = ε / 2 := by
        have hne : (2 * K0 + 2 : ℝ) ≠ 0 := by positivity
        field_simp
    _ < ε := half_lt_self hε

lemma continuousOn_potential {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖s.u t x‖ ^ 6) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 1500 * (I0 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (3 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (3 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (3 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (3 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cpot : ℝ := 1500 * ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * (4096 * 27)
  have hCpot_pos : 0 < Cpot := by dsimp only [Cpot]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cpot)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cpot) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cpot) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hu6_int : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub hu6_int hu06_int]
  have hdom_int : Integrable (fun x : R3 =>
      1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hu06_int.const_mul _).add (hdiff6_int.const_mul _)).const_mul 1500
  have hint_le : |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)| ≤
      1500 * ((5 / 6) * δ0 ^ 6 * I0 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)|
        ≤ ∫ x : R3, |‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => ‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)
      _ ≤ ∫ x : R3, 1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_int
            (Eventually.of_forall fun x => ?_)
          have h1 := abs_pow6_sub_pow6_le (s.u t x) (s.u t₀ x)
          have h2 := young_pow5_scaled (norm_nonneg (s.u t₀ x)) (norm_nonneg (s.u t x - s.u t₀ x)) hδ0_pos
          linarith
      _ = 1500 * ((5 / 6) * δ0 ^ 6 * I0 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          rw [integral_const_mul, integral_add (hu06_int.const_mul _) (hdiff6_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : 1500 * ((5 / 6) * δ0 ^ 6 * I0) ≤ ε / 3 := by
    calc 1500 * ((5 / 6) * δ0 ^ 6 * I0)
        ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (3 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 3 := by field_simp
  have h2 : 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cpot * ‖v t - v t₀‖ ^ 6 := by
          have hcoef : (1500 : ℝ) * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) *
              (4096 * 27 * ‖v t - v t₀‖ ^ 6)) = Cpot * ‖v t - v t₀‖ ^ 6 := by
            dsimp only [Cpot]; ring
          rw [← hcoef]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
      _ < Cpot * (ε / (3 * Cpot)) := mul_lt_mul_of_pos_left hvd_pow6 hCpot_pos
      _ = ε / 3 := by field_simp
  linarith

lemma continuousOn_energy {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => NLSCritical.energy (s.u t)) (Icc (-l) l) := by
  have hcomb : ContinuousOn (fun t : ℝ =>
      (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) +
      (1 / 6) * (∫ x : R3, ‖s.u t x‖ ^ 6)) (Icc (-l) l) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_kinetic_coord s j)).add (continuousOn_const.mul (continuousOn_potential s))
  refine hcomb.congr fun t ht => ?_
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := fun j => by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hu6_i : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  unfold NLSCritical.energy
  change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) x‖ ^ 2) + (1 / 6) * ‖s.u t x‖ ^ 6 = _
  rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]

/- Continuity of weak pairings with a fixed smooth L^2 ∩ L^6 test function φ -/

lemma continuousOn_grad_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {ψ : R3 → ℂ} (hψ_c : Continuous ψ) (hψ2 : Integrable (fun x : R3 => ‖ψ x‖ ^ 2) volume)
    (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (ψ x * pdc j (s.u t) x).re) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M2 : ℝ := ∫ x : R3, ‖ψ x‖ ^ 2
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ => sq_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := ε / (Real.sqrt (M2 + 1) + 1)
  have hr0_pos : 0 < r0 := div_pos hε (by positivity)
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hprod_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hdu_i : Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := by
      have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
    have hc : Continuous (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) :=
      Complex.continuous_re.comp (hψ_c.mul
        ((contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous))
    refine ((hψ2.const_mul (1 / 2)).add (hdu_i.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(ψ x * pdc j (s.u τ) x).re|
        ≤ ‖ψ x‖ * ‖pdc j (s.u τ) x‖ := by
          rw [← norm_mul]; exact Complex.abs_re_le_norm _
      _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (s.u τ) x‖)]
  rw [Real.dist_eq, ← integral_sub (hprod_int t ht) (hprod_int t₀ ht₀)]
  have hdiff_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    obtain ⟨f, hf⟩ := s.schwartz t ht
    obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  have hcs_c : ∀ c : ℝ, 0 < c →
      |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤
        (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 := fun c hc => by
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ ∫ x : R3, |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| := by
          have hrw : ∀ x : R3, (ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re =
              (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re)
      _ ≤ ∫ x : R3, ((c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hψ2.const_mul (c / 2)).add (hdiff_int.const_mul (1 / (2 * c))))
            (Eventually.of_forall fun x => ?_)
          have h1 : |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| ≤
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
          have h2 : 0 ≤ (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) :=
            div_nonneg (sq_nonneg _) (by positivity)
          have hexp : (c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 -
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ =
              (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) := by
            field_simp; ring
          linarith
      _ = (c / 2) * M2 + (1 / (2 * c)) * ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 := by
          rw [integral_add (hψ2.const_mul _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (c0h1_grad_L2_le s hv ht ht₀ j) (by positivity))
  set sM : ℝ := Real.sqrt (M2 + 1)
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (by positivity)
  by_cases h0 : ‖v t - v t₀‖ = 0
  · have hle : ∀ c : ℝ, 0 < c →
        |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤ (c / 2) * M2 := fun c hc => by
      simpa [h0] using hcs_c c hc
    have h := hle (ε / (M2 + 1)) (div_pos hε (by positivity))
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ (ε / (M2 + 1) / 2) * M2 := h
      _ < ε := by
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h := hcs_c (‖v t - v t₀‖ / sM) (div_pos hpos hsM_pos)
    have hsq : sM ^ 2 = M2 + 1 := Real.sq_sqrt (by positivity)
    have hval : (‖v t - v t₀‖ / sM / 2) * M2 + (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 ≤
        sM * ‖v t - v t₀‖ := by
      have h1 : (‖v t - v t₀‖ / sM / 2) * M2 ≤ (‖v t - v t₀‖ / sM / 2) * sM ^ 2 := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (‖v t - v t₀‖ / sM / 2) * sM ^ 2 +
          (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 = sM * ‖v t - v t₀‖ := by
        have hne1 : sM ≠ 0 := hsM_pos.ne'
        have hne2 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
        field_simp; ring
      linarith
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ sM * ‖v t - v t₀‖ := h.trans hval
      _ < sM * r0 := mul_lt_mul_of_pos_left hvd hsM_pos
      _ ≤ ε := by
          dsimp only [r0]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

lemma nl_pairing_pt_bound (p b d δ0 : ℝ) (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hδ0 : 0 < δ0) (hδ0_le1 : δ0 ≤ 1) :
    450 * (p * b ^ 4 * d + p * d ^ 5) ≤
      450 * ((5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 6) * δ0 ^ 6 * p ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * d ^ 6) := by
  have hpb4 : p * b ^ 4 ≤ p ^ 5 + b ^ 5 := by
    rcases le_total p b with hle | hge
    · have h1 : p * b ^ 4 ≤ b ^ 5 := by
        calc p * b ^ 4 ≤ b * b ^ 4 := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = b ^ 5 := by ring
      linarith [pow_nonneg hp0 5]
    · have h1 : p * b ^ 4 ≤ p ^ 5 := by
        calc p * b ^ 4 ≤ p * p ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hge 4) hp0
          _ = p ^ 5 := by ring
      linarith [pow_nonneg hb0 5]
  have hterm1 : p * b ^ 4 * d ≤
      (5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 3) * δ0 ^ (-30 : ℤ) * d ^ 6 := by
    have h1 := young_pow5_scaled hp0 hd0 hδ0
    have h2 := young_pow5_scaled hb0 hd0 hδ0
    have h3 : p * b ^ 4 * d ≤ p ^ 5 * d + b ^ 5 * d := by
      nlinarith [mul_le_mul_of_nonneg_right hpb4 hd0]
    linarith
  have hterm2 : p * d ^ 5 ≤
      (1 / 6) * δ0 ^ 6 * p ^ 6 + (5 / 6) * δ0 ^ (-6 : ℤ) * d ^ 6 := by
    have h := young_pow5_mul (a := δ0⁻¹ * d) (b := δ0 ^ 5 * p) (by positivity) (by positivity)
    have hL : (δ0⁻¹ * d) ^ 5 * (δ0 ^ 5 * p) = p * d ^ 5 := by
      have hne : δ0 ≠ 0 := hδ0.ne'
      field_simp
    have hR1 : (δ0⁻¹ * d) ^ 6 = δ0 ^ (-6 : ℤ) * d ^ 6 := by
      rw [mul_pow, inv_pow, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hR2 : (δ0 ^ 5 * p) ^ 6 ≤ δ0 ^ 6 * p ^ 6 := by
      have h30 : δ0 ^ 30 ≤ δ0 ^ 6 := pow_le_pow_of_le_one hδ0.le hδ0_le1 (by norm_num)
      have hexp : (δ0 ^ 5 * p) ^ 6 = δ0 ^ 30 * p ^ 6 := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right h30 (by positivity)
    rw [hL, hR1] at h
    linarith
  linarith

lemma continuousOn_nl_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_c : Continuous φ) (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re)
      (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set P6 : ℝ := ∫ x : R3, ‖φ x‖ ^ 6
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hP6_nn : 0 ≤ P6 := integral_nonneg fun _ => by positivity
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (2 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (2 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (2 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (2 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cnl : ℝ := 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ) + 1) * (4096 * 27)
  have hCnl_pos : 0 < Cnl := by dsimp only [Cnl]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cnl)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cnl) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cnl) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  have hnl_int : ∀ τ ∈ Icc (-l) l,
      Integrable (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
      rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
    have hc : Continuous (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
      Complex.continuous_re.comp (hφ_c.mul
        ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
          (sol_contDiff_space s hτ).continuous))
    refine ((hφ6.const_mul (1 / 6)).add (hu6_i.const_mul (5 / 6))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
        ≤ ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
          calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
              ≤ ‖φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
            _ = ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ (1 / 6) * ‖φ x‖ ^ 6 + (5 / 6) * ‖s.u τ x‖ ^ 6 := by
          have h := young_pow5_mul (norm_nonneg (s.u τ x)) (norm_nonneg (φ x))
          linarith
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub (hnl_int t ht) (hnl_int t₀ ht₀)]
  have hdom1 : Integrable (fun x : R3 => (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6)) volume :=
    (hφ6.add hu06_int).const_mul _
  have hdom2 : Integrable (fun x : R3 => (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
    hφ6.const_mul _
  have hdom3 : Integrable (fun x : R3 =>
      ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) volume :=
    hdiff6_int.const_mul _
  have hdom : Integrable (fun x : R3 =>
      450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
        (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hdom1.add hdom2).add hdom3).const_mul 450
  have hint_le : |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
        (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)| ≤
      450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
            (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)|
        ≤ ∫ x : R3, |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| := by
          have hrw : ∀ x : R3,
              (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
              (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
              (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : R3 => (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
              (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re)
      _ ≤ ∫ x : R3, 450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
            (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
            ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom
            (Eventually.of_forall fun x => ?_)
          have hstep1 : |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| ≤
              450 * (‖φ x‖ * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                ‖φ x‖ * ‖s.u t x - s.u t₀ x‖ ^ 5) := by
            calc |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re|
                ≤ ‖φ x‖ * ‖(((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := by
                  rw [← norm_mul]; exact Complex.abs_re_le_norm _
              _ ≤ ‖φ x‖ * (450 * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                    450 * ‖s.u t x - s.u t₀ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_left (norm_pow4_mul_sub_le (s.u t x) (s.u t₀ x)) (norm_nonneg _)
              _ = _ := by ring
          exact hstep1.trans (nl_pairing_pt_bound ‖φ x‖ ‖s.u t₀ x‖ ‖s.u t x - s.u t₀ x‖ δ0
            (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ0_pos (min_le_left _ _))
      _ = _ := by
          have hdom12 : Integrable (fun x : R3 =>
              (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) + (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
            hdom1.add hdom2
          rw [integral_const_mul, integral_add hdom12 hdom3, integral_add hdom1 hdom2,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_add hφ6 hu06_int]
  have h1 : 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6) ≤ ε / 2 := by
    calc 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6)
        = 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6) * δ0 ^ 6 := by ring
      _ ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 2 := by field_simp
  have h2 : 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
      ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
            ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cnl * ‖v t - v t₀‖ ^ 6 := by
          have hle_c : 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27) ≤ Cnl := by
            dsimp only [Cnl]; linarith
          calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
              ≤ 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  (4096 * 27 * ‖v t - v t₀‖ ^ 6)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
            _ = (450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27)) *
                  ‖v t - v t₀‖ ^ 6 := by ring
            _ ≤ Cnl * ‖v t - v t₀‖ ^ 6 := mul_le_mul_of_nonneg_right hle_c (by positivity)
      _ < Cnl * (ε / (3 * Cnl)) := mul_lt_mul_of_pos_left hvd_pow6 hCnl_pos
      _ = ε / 3 := by field_simp
  linarith

/- Section 4: Weak time derivative of τ ↦ ∫ Re(φ * u(τ)) for smooth L^2 ∩ L^6 test function φ -/

lemma cutoff_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R)
    {τ : ℝ} (hτ : τ ∈ Ioo (-l) l) :
    HasDerivAt (fun σ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u σ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) τ := by
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth
  have hdu_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl hu_cd j
  have hd2u_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (pdc j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl (hdu_cd j) j
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  let F : ℝ → R3 → ℝ := fun σ x => ((cutoffFun R x : ℂ) * φ x * s.u σ x).re
  let F' : ℝ → R3 → ℝ := fun σ x =>
    ((cutoffFun R x : ℂ) * φ x *
      (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
        Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x))).re
  have hcut_c : Continuous (fun p : ℝ × R3 => (cutoffFun R p.2 : ℂ) * φ p.2) :=
    hcut_φ_cd.continuous.comp continuous_snd
  have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F = fun p : ℝ × R3 => ((cutoffFun R p.2 : ℂ) * φ p.2 * s.u p.1 p.2).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    exact Complex.continuous_re.comp_continuousOn (hcut_c.continuousOn.mul hu_cd.continuousOn)
  have hF'_c : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F' = fun p : ℝ × R3 =>
        ((cutoffFun R p.2 : ℂ) * φ p.2 *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2) -
            Complex.I * (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    have hlap_c : ContinuousOn (fun p : ℝ × R3 => ∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2)
        (Icc (-l) l ×ˢ univ) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hd2u_cd j).continuousOn
    have hnl_c : ContinuousOn (fun p : ℝ × R3 => (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))
        (Icc (-l) l ×ˢ univ) :=
      (Complex.continuous_ofReal.comp_continuousOn ((hu_cd.continuousOn.norm).pow 4)).mul hu_cd.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (hcut_c.continuousOn.mul ((continuousOn_const.mul hlap_c).sub (continuousOn_const.mul hnl_c)))
  have hderiv_pt : ∀ σ ∈ Ioo (-l) l, ∀ x : R3, HasDerivAt (fun r => F r x) (F' σ x) σ := by
    intro σ hσ x
    have hcd := sol_contDiffAt_open s hσ x
    have hu_t : HasDerivAt (fun r => s.u r x) (deriv (s.u · x) σ) σ := by
      have hline : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : R3)) σ :=
        (hasDerivAt_id σ).prodMk (hasDerivAt_const σ x)
      exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ hline).differentiableAt).hasDerivAt
    have hpde := s.solution σ (Ioo_subset_Icc_self hσ) x
    have hdtu : deriv (s.u · x) σ =
        Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
          Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) := by
      have hmul : Complex.I * deriv (s.u · x) σ =
          (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x := by
        have := eq_sub_of_add_eq hpde; simpa using this
      have h1 : (-Complex.I) * (Complex.I * deriv (s.u · x) σ) =
          (-Complex.I) * ((((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x) := congrArg _ hmul
      rw [← mul_assoc] at h1
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
      have hu2 : ContDiff ℝ 2 (s.u σ) :=
        (sol_contDiff_space s (Ioo_subset_Icc_self hσ)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [h1, laplacian_eq_sum_pdc hu2 x]; ring
    have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ
      (hu_t.const_mul ((cutoffFun R x : ℂ) * φ x))
    rw [hdtu] at hd1
    exact hd1
  have hfin : (volume : Measure R3) (Metric.closedBall (0 : R3) (2 * R)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hd_int : HasDerivAt (fun σ => ∫ x : R3, F σ x) (∫ x : R3, F' τ x) τ :=
    hasDerivAt_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
      measurableSet_closedBall hfin
      hF_c hF'_c
      (fun σ _ x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hz := cutoffFun_eq_zero_of_le_norm hRpos hx.le
        exact ⟨by simp [F, hz], by simp [F', hz]⟩)
      hderiv_pt hτ
  have hint_eq : ∫ x : R3, F' τ x =
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
    have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hτ)
    have hterm_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) volume := fun j => by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu_s (e3 j)) (e3 j)).continuous)
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hnl_int : Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          ((Complex.continuous_ofReal.comp (hu_s.continuous.norm.pow 4)).mul hu_s.continuous))
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hsplit : (fun x : R3 => F' τ x) = fun x =>
        (∑ j : Fin 3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) -
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
      ext x
      dsimp only [F']
      have hring : (cutoffFun R x : ℂ) * φ x *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u τ)) x) -
            Complex.I * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)) =
          (∑ j : Fin 3, Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x) -
          Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) := by
        rw [mul_sub, ← mul_assoc, mul_comm ((cutoffFun R x : ℂ) * φ x) Complex.I, Finset.mul_sum]
        congr 1; ring
      rw [hring, Complex.sub_re, Complex.re_sum]
    rw [hsplit, integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int,
      integral_finsetSum _ fun j _ => hterm_int j]
    have hibp : ∀ j : Fin 3,
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re =
          - ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re := fun j => by
      have hg_cd : ContDiff ℝ 1 (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        (contDiff_const.mul hcut_φ_cd).of_le (by simp)
      have hg_supp : HasCompactSupport (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        hcut_φ_supp.mul_left
      have hf_cd : ContDiff ℝ 1 (pdc j (s.u τ)) :=
        (contDiff_infty_fderiv_apply hu_s (e3 j)).of_le (by simp)
      have h1 := ibp_coord_complex_re hg_cd hg_supp hf_cd j
      have hpd_const : ∀ x : R3,
          pdc j (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x =
            Complex.I * pdc j (fun y : R3 => (cutoffFun R y : ℂ) * φ y) x := fun x => by
        have hd := (hcut_φ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
        change fderiv ℝ (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x (e3 j) = _
        rw [hd.fderiv]; rfl
      simpa only [hpd_const] using h1
    simp_rw [hibp, Finset.sum_neg_distrib]
  rwa [hint_eq] at hd_int

lemma cutoff_pairing_continuousOn {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R) :
    ContinuousOn (fun τ =>
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3,
      ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) (Icc (-l) l) := by
    refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
    have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous
    have hψ_supp : HasCompactSupport (fun x : R3 =>
        Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      (hasCompactSupport_fderiv_apply hcut_φ_supp (e3 j)).mul_left
    have hψ2_c : Continuous (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      (continuous_norm.pow 2).comp hψ_c
    have hψ2_s : HasCompactSupport (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) volume :=
      hψ2_c.integrable_of_hasCompactSupport hψ2_s
    exact continuousOn_grad_pairing s hψ_c hψ2 j
  have h2 : ContinuousOn (fun τ =>
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
    have hψ_c : Continuous (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      continuous_const.mul hcut_φ_cd.continuous
    have hψ_supp : HasCompactSupport (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      hcut_φ_supp.mul_left
    have hψ6_c : Continuous (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      (continuous_norm.pow 6).comp hψ_c
    have hψ6_s : HasCompactSupport (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 6) (by simp)
    have hψ6 : Integrable (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) volume :=
      hψ6_c.integrable_of_hasCompactSupport hψ6_s
    exact continuousOn_nl_pairing s hψ_c hψ6
  exact h1.sub h2

lemma weak_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ2 : Integrable (fun x : R3 => ‖φ x‖ ^ 2) volume)
    (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume)
    (hdφ2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j φ x‖ ^ 2) volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    HasDerivAt (fun τ : ℝ => ∫ x : R3, (φ x * s.u τ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) t₀ := by
  obtain ⟨v, hv⟩ := s.C0H1
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bound
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn v.continuous.continuousOn
  set K1 : ℝ := max Kv 0
  have hK1_nn : 0 ≤ K1 := le_max_right _ _
  have hv_le : ∀ τ ∈ Icc (-l) l, ‖v τ‖ ≤ K1 := fun τ hτ => (hKv τ hτ).trans (le_max_left _ _)
  let h : ℝ → ℝ := fun τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hh_cont : ContinuousOn h (Icc (-l) l) := by
    have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)
        (Icc (-l) l) := by
      refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
      have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j φ x) :=
        continuous_const.mul (contDiff_infty_fderiv_apply hφ_cd (e3 j)).continuous
      have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j φ x‖ ^ 2) volume := by
        simpa [norm_mul] using hdφ2 j
      exact continuousOn_grad_pairing s hψ_c hψ2 j
    have h2 : ContinuousOn (fun τ => ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
        (Icc (-l) l) := by
      have hψ_c : Continuous (fun x : R3 => Complex.I * φ x) := continuous_const.mul hφ_cd.continuous
      have hψ6 : Integrable (fun x : R3 => ‖Complex.I * φ x‖ ^ 6) volume := by
        simpa [norm_mul] using hφ6
      exact continuousOn_nl_pairing s hψ_c hψ6
    exact h1.sub h2
  let gR : ℝ → ℝ → ℝ := fun R τ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u τ x).re
  let hR : ℝ → ℝ → ℝ := fun R τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hgR_deriv : ∀ R : ℝ, 1 ≤ R → ∀ τ ∈ Ioo (-l) l, HasDerivAt (gR R) (hR R τ) τ := fun R hR1 _ hτ =>
    cutoff_pairing_hasDerivAt hl s hφ_cd (by linarith) hτ
  have hhR_cont : ∀ R : ℝ, 1 ≤ R → ContinuousOn (hR R) (Icc (-l) l) := fun R hR1 =>
    cutoff_pairing_continuousOn s hφ_cd (by linarith)
  -- Step 2: For any t₁ ∈ Ioo (-l) l, pass R_n = n + 1 → ∞ in gR(t₁) - gR(t₀) = ∫_{t₀}^{t₁} hR(τ) dτ
  have hint_id : ∀ t₁ ∈ Ioo (-l) l,
      (∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re) =
        ∫ τ in t₀..t₁, h τ := by
    intro t₁ ht₁
    let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hRpos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
    have hRge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have huIcc_sub : uIcc t₀ t₁ ⊆ Ioo (-l) l := fun τ hτ =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht₁.1) hτ.1, lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht₁.2)⟩
    have hftc : ∀ n : ℕ, gR (Rseq n) t₁ - gR (Rseq n) t₀ = ∫ τ in t₀..t₁, hR (Rseq n) τ := fun n => by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hgR_deriv (Rseq n) (hRge1 n) τ (huIcc_sub hτ))
        ((hhR_cont (Rseq n) (hRge1 n)).mono (huIcc_sub.trans Ioo_subset_Icc_self)).intervalIntegrable
    have hcut_lim : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      symm
      exact cutoffFun_eq_one_of_norm_le (hRpos n) (by
        have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        dsimp only [Rseq]; linarith)
    have hpd_cut_lim : ∀ j : Fin 3, ∀ x : R3,
        Tendsto (fun n : ℕ => pd j (cutoffFun (Rseq n)) x) atTop (𝓝 0) := fun j x => by
      have hzero : Tendsto (fun n : ℕ => Mχ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero_norm (fun n => by
        simpa [Real.norm_eq_abs] using hMχ (Rseq n) (hRpos n) j x) hzero
    have hg_lim : ∀ t ∈ Icc (-l) l,
        Tendsto (fun n : ℕ => gR (Rseq n) t) atTop (𝓝 (∫ x : R3, (φ x * s.u t x).re)) := fun t ht => by
      obtain ⟨f, hf⟩ := s.schwartz t ht
      have hu2 : Integrable (fun x : R3 => ‖s.u t x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      refine tendsto_integral_of_dominated_convergence
        (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2)
        (fun n => (Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous).mul
            (sol_contDiff_space s ht).continuous)).aestronglyMeasurable)
        ((hφ2.const_mul _).add (hu2.const_mul _))
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re|
              ≤ ‖(cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x‖ := Complex.abs_re_le_norm _
            _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u t x‖) := by
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (cutoffFun_nonneg _ _), mul_assoc]
            _ ≤ 1 * (‖φ x‖ * ‖s.u t x‖) :=
                mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
            _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖φ x‖ - ‖s.u t x‖)])
        (Eventually.of_forall fun x => by
          have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x))
              atTop (𝓝 ((1 : ℂ) * φ x * s.u t x)) :=
            (((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).mul_const (s.u t x)
          have h2 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re)
              atTop (𝓝 (((1 : ℂ) * φ x * s.u t x).re)) :=
            (Complex.continuous_re.tendsto _).comp h1
          simpa only [one_mul] using h2)
    have hh_pt_lim : ∀ τ ∈ Icc (-l) l, Tendsto (fun n : ℕ => hR (Rseq n) τ) atTop (𝓝 (h τ)) := by
      intro τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_lim : ∀ j : Fin 3,
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I *
              pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x * pdc j (s.u τ) x).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)) := fun j => by
        have hdom : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
        · have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun (Rseq n) y : ℂ) * φ y) :=
            (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun (Rseq n))).mul hφ_cd
          exact (Complex.continuous_re.comp
            ((continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous).mul
              (contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous)).aestronglyMeasurable
        · refine Eventually.of_forall fun x => ?_
          rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
            (hφ_cd.differentiable (by simp) x), Real.norm_eq_abs]
          have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
            calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                  norm_add_le _ _
              _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
              _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                  have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                  nlinarith [norm_nonneg (φ x)]
          have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
              (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
            calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                  mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
          have hsq : (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ ≤
              Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
            nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
              sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          linarith
        · refine Eventually.of_forall fun x => ?_
          have hpt : ∀ n : ℕ, pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x =
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x := fun n =>
            pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
              (hφ_cd.differentiable (by simp) x)
          simp_rw [hpt]
          have h1 : Tendsto (fun n : ℕ =>
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x)
              atTop (𝓝 (pdc j φ x)) := by
            have ha := ((Complex.continuous_ofReal.tendsto 0).comp (hpd_cut_lim j x)).mul_const (φ x)
            have hb := ((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (pdc j φ x)
            simpa using ha.add hb
          exact (Complex.continuous_re.tendsto _).comp ((h1.const_mul Complex.I).mul_const (pdc j (s.u τ) x))
      have hnl_lim :
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10)
          (fun n => (Complex.continuous_re.comp
            ((continuous_const.mul ((Complex.continuous_ofReal.comp
              (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous)).mul
              ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
                (sol_contDiff_space s hτ).continuous))).aestronglyMeasurable)
          ((hφ2.const_mul _).add (hu10.const_mul _))
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
              _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                    Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                    Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
              _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
              _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                  have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                  have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                  nlinarith)
          (Eventually.of_forall fun x => by
            have h1 : Tendsto (fun n : ℕ => Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
                atTop (𝓝 (Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))) :=
              ((((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).const_mul
                Complex.I).mul_const ((((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
            have h2 : Tendsto (fun n : ℕ => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
                atTop (𝓝 ((Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) :=
              (Complex.continuous_re.tendsto _).comp h1
            simpa only [one_mul] using h2)
      exact (tendsto_finsetSum Finset.univ fun j _ => hgrad_lim j).neg.sub hnl_lim
    -- Uniform L^1_t dominating bound on |hR (Rseq n) τ| over Icc (-l) l using C0H1 + L10_loc
    set Cφ : ℝ := (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
        (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2)
    let bound : ℝ → ℝ := fun τ => Cφ + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10)
    have hbound_int : IntervalIntegrable bound volume t₀ t₁ := by
      have hsub : uIoc t₀ t₁ ⊆ Icc (-l) l :=
        uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self)
      have hL10 : IntervalIntegrable (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) volume t₀ t₁ := by
        rw [intervalIntegrable_iff]
        exact s.L10_loc.mono_set hsub
      exact intervalIntegrable_const.add (hL10.const_mul (1 / 2))
    have hbound_le : ∀ n : ℕ, ∀ τ ∈ Icc (-l) l, ‖hR (Rseq n) τ‖ ≤ bound τ := by
      intro n τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_le : ∀ j : Fin 3,
          |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re| ≤
            Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := fun j => by
        have hdom_x : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        calc |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|
            ≤ ∫ x : R3, |(Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                  pdc j (s.u τ) x).re)
          _ ≤ ∫ x : R3, (Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_x
                (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
                (hφ_cd.differentiable (by simp) x)]
              have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                    ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                      norm_add_le _ _
                  _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
                  _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                      add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                        (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
                  _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                      have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                      nlinarith [norm_nonneg (φ x)]
              have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
                  (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
                calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                    ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                      Complex.abs_re_le_norm _
                  _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
                  _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                      mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
              nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
                sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          _ = Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
              have hadd1 : Integrable (fun x : R3 => Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2) volume :=
                (hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)
              rw [integral_add hadd1 ((hdu2 j).const_mul (1 / 2)),
                integral_add (hφ2.const_mul (Mχ ^ 2)) (hdφ2 j),
                integral_const_mul, integral_const_mul]
          _ ≤ Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := by
              have h1 := c0h1_grad_L2_self_le s hv hτ j
              have h2 : ‖v τ‖ ^ 2 ≤ K1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_le τ hτ) 2
              linarith
      have hnl_le :
          |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| ≤
            (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
        calc |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
            ≤ ∫ x : R3, |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                  (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
          _ ≤ ∫ x : R3, ((1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                ((hφ2.const_mul _).add (hu10.const_mul _)) (Eventually.of_forall fun x => ?_)
              calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                  ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
                _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                      Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                      Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
                _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                    mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
                _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                    have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                    have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                    nlinarith
          _ = (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
              rw [integral_add (hφ2.const_mul _) (hu10.const_mul _),
                integral_const_mul, integral_const_mul]
      rw [Real.norm_eq_abs]
      dsimp only [hR, bound, Cφ]
      calc |(- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re) -
              ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
          ≤ |∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
            have := abs_sub (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re)
              (∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            simpa only [abs_neg] using this
        _ ≤ (∑ j : Fin 3, |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|) +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
                (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_le j
            linarith
    have hint_lim : Tendsto (fun n : ℕ => ∫ τ in t₀..t₁, hR (Rseq n) τ) atTop
        (𝓝 (∫ τ in t₀..t₁, h τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall fun n =>
          (((hhR_cont (Rseq n) (hRge1 n)).mono
            (uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self))).aestronglyMeasurable
            measurableSet_uIoc)
      · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ =>
          hbound_le n τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
      · exact Eventually.of_forall fun τ hτ =>
          hh_pt_lim τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
    have hdiff_lim : Tendsto (fun n : ℕ => gR (Rseq n) t₁ - gR (Rseq n) t₀) atTop
        (𝓝 ((∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re))) :=
      (hg_lim t₁ (Ioo_subset_Icc_self ht₁)).sub (hg_lim t₀ (Ioo_subset_Icc_self ht₀))
    exact tendsto_nhds_unique hdiff_lim (by simpa only [hftc] using hint_lim)
  -- Step 3: Apply FTC to ∫ τ in t₀..t, h τ since h is continuous at t₀
  have hIoo_nhds : Ioo (-l) l ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hftc_deriv : HasDerivAt (fun t => ∫ τ in t₀..t, h τ) (h t₀) t₀ := by
    have hcont_at : ContinuousAt h t₀ :=
      (hh_cont t₀ (Ioo_subset_Icc_self ht₀)).continuousAt
        (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
    have hint_loc : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable h volume t₀ t := by
      filter_upwards [hIoo_nhds] with t ht
      have hsub : uIcc t₀ t ⊆ Icc (-l) l := fun τ hτ =>
        ⟨(lt_of_lt_of_le (lt_min ht₀.1 ht.1) hτ.1).le, (lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht.2)).le⟩
      exact (hh_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right (hint_loc.self_of_nhds)
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀) hcont_at
  have hcongr : (fun t => ∫ x : R3, (φ x * s.u t x).re) =ᶠ[𝓝 t₀]
      fun t => (∫ τ in t₀..t, h τ) + (∫ x : R3, (φ x * s.u t₀ x).re) := by
    filter_upwards [hIoo_nhds] with t ht
    linarith [hint_id t ht]
  exact (hftc_deriv.add_const (∫ x : R3, (φ x * s.u t₀ x).re)).congr_of_eventuallyEq hcongr

/- Section 5: Convexity lower bound, Dini-derivative constancy, and final solution -/

lemma energy_convexity_tangent {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ NLSCritical.energy (s.u t₁) - NLSCritical.energy (s.u t₀) := by
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ (Ioo_subset_Icc_self ht₀)
  have hu0_cd : ContDiff ℝ ∞ (s.u t₀) := sol_contDiff_space s (Ioo_subset_Icc_self ht₀)
  -- Define test function ψ(x) = |u(t₀,x)|^4 ū(t₀,x) - Δū(t₀,x)
  let ψ : R3 → ℂ := fun x =>
    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
      starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hrho2 : ContDiff ℝ ∞ (fun x : R3 => ‖s.u t₀ x‖ ^ 4) := by
      have h1 : ContDiff ℝ ∞ (fun x : R3 => (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) :=
        ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
      have heq : (fun x : R3 => ‖s.u t₀ x‖ ^ 4) =
          fun x => ((s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) ^ 2 := by
        ext x
        have hns : ‖s.u t₀ x‖ ^ 2 = (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc ‖s.u t₀ x‖ ^ 4 = (‖s.u t₀ x‖ ^ 2) ^ 2 := by ring
          _ = _ := by rw [hns]
      rw [heq]; exact h1.pow 2
    have hnl : ContDiff ℝ ∞ (fun x : R3 => ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) :=
      (Complex.ofRealCLM.contDiff.comp hrho2).mul (Complex.conjCLE.contDiff.comp hu0_cd)
    have hlap : ContDiff ℝ ∞ (fun x : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)) :=
      Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
        contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))
    exact hnl.sub hlap
  -- Schwartz integrability of ψ and pdc k ψ
  have hf0_d2 : ∀ j : Fin 3, pdc j (pdc j (s.u t₀)) = schwartzPdc j (schwartzPdc j f₀) := fun j => by
    ext x
    have h1 : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext y; rw [hf₀]; rfl
    change pdc j (pdc j (s.u t₀)) x = pdc j (schwartzPdc j f₀) x
    rw [h1]
  have hf0_d3 : ∀ j k : Fin 3,
      pdc k (pdc j (pdc j (s.u t₀))) = schwartzPdc k (schwartzPdc j (schwartzPdc j f₀)) := fun j k => by
    ext x; change pdc k (pdc j (pdc j (s.u t₀))) x = pdc k (schwartzPdc j (schwartzPdc j f₀)) x
    rw [hf0_d2 j]
  have hψ_pow_int : ∀ m : ℕ, 1 ≤ m → Integrable (fun x : R3 => ‖ψ x‖ ^ m) volume := fun m hm => by
    have hnl_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ (5 * m)) volume := by
      rw [hf₀]; exact schwartz_integrable_pow f₀ (5 * m) (by omega)
    have hd2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) volume := fun j => by
      rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) m hm
    have hdom : Integrable (fun x : R3 =>
        (4 : ℝ) ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m)) volume :=
      (hnl_int.add (integrable_finsetSum _ fun j _ => hd2_int j)).const_mul ((4 : ℝ) ^ m)
    refine hdom.mono' (hψ_cd.continuous.norm.pow m).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    have hle1 : ‖ψ x‖ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ := by
      dsimp only [ψ]
      calc ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
              starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖
          ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x))‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖ := norm_sub_le _ _
        _ = ‖s.u t₀ x‖ ^ 5 + ‖∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              Complex.norm_conj, Complex.norm_conj]; ring
        _ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
    have hmax : ∃ a ∈ ({‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖} : Finset ℝ),
        ‖ψ x‖ ≤ 4 * a := by
      set s4 : Finset ℝ := {‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖}
      have hne : s4.Nonempty := by simp [s4]
      obtain ⟨a, ha_mem, ha_max⟩ := s4.exists_max_image id hne
      refine ⟨a, ha_mem, ?_⟩
      have h0 : ‖s.u t₀ x‖ ^ 5 ≤ a := ha_max _ (by simp [s4])
      have h1 : ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h2 : ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h3 : ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ + ‖pdc 2 (pdc 2 (s.u t₀)) x‖ := by
        simp [Fin.sum_univ_three]
      linarith
    obtain ⟨a, ha_mem, hle4a⟩ := hmax
    have ha_nn : 0 ≤ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> positivity
    have ham_le : a ^ m ≤ ‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m := by
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ^ m + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ^ m +
          ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ^ m := by simp [Fin.sum_univ_three]
      rw [hsum3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl
      · rw [← pow_mul]; linarith [pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m]
    calc ‖ψ x‖ ^ m ≤ (4 * a) ^ m := pow_le_pow_left₀ (norm_nonneg _) hle4a m
      _ = 4 ^ m * a ^ m := mul_pow 4 a m
      _ ≤ 4 ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) :=
          mul_le_mul_of_nonneg_left ham_le (by positivity)
  have hdψ2 : ∀ k : Fin 3, Integrable (fun x : R3 => ‖pdc k ψ x‖ ^ 2) volume := fun k => by
    -- Compute pdc k ψ explicitly
    have hpd_nl : ∀ x : R3,
        pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x =
          ((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
            starRingEnd ℂ (s.u t₀ x) +
          ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) := fun x => by
      have hu_d := (hu0_cd.differentiable (by simp) x).hasFDerivAt
      have hre := Complex.reCLM.hasFDerivAt.comp x hu_d
      have him := Complex.imCLM.hasFDerivAt.comp x hu_d
      have hrho_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 2)
          ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
           (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2)
            ((2 • (s.u t₀ x).re ^ (2 - 1)) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 • (s.u t₀ x).im ^ (2 - 1)) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x :=
          (hre.pow 2).add (him.pow 2)
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 2) = fun y => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
          ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hrho2_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 4)
          ((2 * ‖s.u t₀ x‖ ^ 2) •
            ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (‖s.u t₀ y‖ ^ 2) ^ 2)
            ((2 • (‖s.u t₀ x‖ ^ 2) ^ (2 - 1)) •
              ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
               (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x :=
          hrho_d.pow 2
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) = fun y => (‖s.u t₀ y‖ ^ 2) ^ 2 := by
          ext y; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hconj_d : HasFDerivAt (fun y : R3 => starRingEnd ℂ (s.u t₀ y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hu_d
      have hprod : HasFDerivAt (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y))
          (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) +
           starRingEnd ℂ (s.u t₀ x) • (Complex.ofRealCLM.comp
             ((2 * ‖s.u t₀ x‖ ^ 2) •
               ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
                (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hrho2_d).mul hconj_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      have hre_eq : (2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) =
          4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      change ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) +
        starRingEnd ℂ (s.u t₀ x) * (((2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) : ℝ) : ℂ) = _
      rw [hre_eq]; ring
    have hpd_lap : ∀ x : R3,
        pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x =
          starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x) := fun x => by
      have hsum_d : HasFDerivAt (fun y : R3 => ∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)
          (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x) x :=
        HasFDerivAt.fun_sum fun j _ =>
          ((contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).differentiable
            (by simp) x).hasFDerivAt
      have hconj : HasFDerivAt (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y))
          (Complex.conjCLE.toContinuousLinearMap.comp (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hsum_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hconj.fderiv]
      simp only [ContinuousLinearMap.comp_apply, sum_apply]
      rfl
    have hpd_ψ : ∀ x : R3, ‖pdc k ψ x‖ ≤
        5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := fun x => by
      have h1 : DifferentiableAt ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x := by
        have hrho2 : ContDiff ℝ ∞ (fun y : R3 => ‖s.u t₀ y‖ ^ 4) := by
          have hc : ContDiff ℝ ∞ (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) :=
            ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
          have heq : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) =
              fun y => ((s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) ^ 2 := by
            ext y
            have hns : ‖s.u t₀ y‖ ^ 2 = (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            calc ‖s.u t₀ y‖ ^ 4 = (‖s.u t₀ y‖ ^ 2) ^ 2 := by ring
              _ = _ := by rw [hns]
          rw [heq]; exact hc.pow 2
        exact ((Complex.ofRealCLM.contDiff.comp hrho2).mul
          (Complex.conjCLE.contDiff.comp hu0_cd)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x :=
        (Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
          contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))).differentiable
          (by simp) x
      have hsub : pdc k ψ x =
          pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x -
          pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x := by
        change fderiv ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y) -
          starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x (e3 k) = _
        rw [fderiv_fun_sub h1 h2]; rfl
      rw [hsub, hpd_nl x, hpd_lap x]
      calc ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x) +
            ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) -
            starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖
          ≤ ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x)‖ +
            ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ +
            ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            have ha : ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
                starRingEnd ℂ (s.u t₀ x)‖ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
                abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖s.u t₀ x‖ ^ 2)]
              have hre : |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| ≤
                  ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by
                calc |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re|
                    ≤ ‖starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x‖ := Complex.abs_re_le_norm _
                  _ = ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by rw [norm_mul, Complex.norm_conj]
              calc 4 * ‖s.u t₀ x‖ ^ 2 * |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| * ‖s.u t₀ x‖
                  ≤ 4 * ‖s.u t₀ x‖ ^ 2 * (‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖) * ‖s.u t₀ x‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre (by positivity)) (norm_nonneg _)
                _ = 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by ring
            have hb : ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ =
                ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
            have hc : ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ ≤
                ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
              rw [Complex.norm_conj]; exact norm_sum_le _ _
            linarith
        _ = 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            ring
    obtain ⟨Cf, hCf⟩ := f₀.decay' 0 0
    have hf0_le : ∀ x : R3, ‖s.u t₀ x‖ ≤ Cf := fun x => by
      rw [hf₀]; change ‖f₀.toFun x‖ ≤ Cf; simpa using hCf x
    have hCf_nn : 0 ≤ Cf := (norm_nonneg (s.u t₀ 0)).trans (hf0_le 0)
    have hdk_int : Integrable (fun x : R3 => ‖pdc k (s.u t₀) x‖ ^ 2) volume := by
      have heq : pdc k (s.u t₀) = schwartzPdc k f₀ := by ext x; rw [hf₀]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc k f₀) 2 (by norm_num)
    have hd3_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2) volume := fun j => by
      rw [hf0_d3 j k]; exact schwartz_integrable_pow (schwartzPdc k (schwartzPdc j (schwartzPdc j f₀))) 2 (by norm_num)
    have hdom : Integrable (fun x : R3 =>
        4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 +
          ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2)) volume :=
      ((hdk_int.const_mul (25 * Cf ^ 8)).add (integrable_finsetSum _ fun j _ => hd3_int j)).const_mul 4
    refine hdom.mono' ((contDiff_infty_fderiv_apply hψ_cd (e3 k)).continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hpd_ψ x
    have h2 : 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ ≤ 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf0_le x) 4) (by norm_num))
        (norm_nonneg _)
    set a0 := 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖
    set a1 := ‖pdc k (pdc 0 (pdc 0 (s.u t₀))) x‖
    set a2 := ‖pdc k (pdc 1 (pdc 1 (s.u t₀))) x‖
    set a3 := ‖pdc k (pdc 2 (pdc 2 (s.u t₀))) x‖
    have hsum3 : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ = a1 + a2 + a3 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hsum3sq : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hle4 : ‖pdc k ψ x‖ ≤ a0 + a1 + a2 + a3 := by rw [hsum3] at h1; linarith
    have hsq4 : (a0 + a1 + a2 + a3) ^ 2 ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    have ha0sq : a0 ^ 2 = 25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 := by dsimp only [a0]; ring
    rw [hsum3sq]
    calc ‖pdc k ψ x‖ ^ 2 ≤ (a0 + a1 + a2 + a3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle4 2
      _ ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := hsq4
      _ = 4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by rw [ha0sq]; ring
  -- Now set g(τ) = ∫ Re(ψ * u(τ))
  refine ⟨fun τ => ∫ x : R3, (ψ x * s.u τ x).re, ?_, ?_⟩
  · -- Prove HasDerivAt g 0 t₀ using weak_pairing_hasDerivAt + 1st-order IBP at t₀
    have hd := weak_pairing_hasDerivAt hl s hψ_cd (hψ_pow_int 2 (by norm_num))
      (hψ_pow_int 6 (by norm_num)) hdψ2 ht₀
    have hzero : (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := by
      have hibp : ∀ j : Fin 3,
          - ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re =
            ∫ x : R3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hdu2 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
          have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
          rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hpdI : ∀ x : R3, pdc j (fun y => Complex.I * ψ y) x = Complex.I * pdc j ψ x := fun x => by
          have h := (hψ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
          change fderiv ℝ (fun y => Complex.I * ψ y) x (e3 j) = _
          rw [h.fderiv]; rfl
        have hmul_int : ∀ (a b : R3 → ℂ), Continuous a → Continuous b →
            Integrable (fun x : R3 => ‖a x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖b x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖a x‖ * ‖b x‖) volume := fun a b ha hb ha2 hb2 =>
          ((ha2.const_mul (1 / 2)).add (hb2.const_mul (1 / 2))).mono'
            (ha.norm.aestronglyMeasurable.mul hb.norm.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)])
        have hIψ_c : Continuous (fun x => Complex.I * ψ x) := continuous_const.mul hψ_cd.continuous
        have hIψ2 : Integrable (fun x : R3 => ‖Complex.I * ψ x‖ ^ 2) volume := by simpa [norm_mul] using hψ2
        have hIdψ_c : Continuous (fun x => pdc j (fun y => Complex.I * ψ y) x) := by
          simp_rw [hpdI]; exact continuous_const.mul (contDiff_infty_fderiv_apply hψ_cd (e3 j)).continuous
        have hIdψ2 : Integrable (fun x : R3 => ‖pdc j (fun y => Complex.I * ψ y) x‖ ^ 2) volume := by
          simp_rw [hpdI]; simpa [norm_mul] using hdψ2 j
        have h1 := ibp_decay_complex_re
          ((contDiff_const.mul hψ_cd).of_le (by simp))
          ((contDiff_infty_fderiv_apply hu0_cd (e3 j)).of_le (by simp)) j
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous hIψ2 hd2u2)
          (hmul_int _ _ hIdψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIdψ2 hdu2)
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIψ2 hdu2)
        simp_rw [hpdI] at h1
        exact h1.symm
      rw [← Finset.sum_neg_distrib]
      simp_rw [hibp]
      have hterm_int : ∀ j : Fin 3,
          Integrable (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) volume := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous)
        exact ((hψ2.const_mul (1 / 2)).add (hd2u2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re|
                ≤ ‖Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖pdc j (pdc j (s.u t₀)) x‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 := by
                  nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (pdc j (s.u t₀)) x‖)])
      have hnl_int : Integrable (fun x : R3 =>
          (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) volume := by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
          rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            ((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul hu0_cd.continuous))
        exact ((hψ2.const_mul (1 / 2)).add (hu10.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re|
                ≤ ‖Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖s.u t₀ x‖ ^ 5 := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u t₀ x‖ ^ 10 := by
                  have h := sq_nonneg (‖ψ x‖ - ‖s.u t₀ x‖ ^ 5)
                  have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                  nlinarith)
      rw [← integral_finsetSum _ fun j _ => hterm_int j,
        ← integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int]
      have hzero_pt : ∀ x : R3,
          (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := fun x => by
        have hconj_ψ : starRingEnd ℂ (ψ x) =
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x) - (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x) := by
          dsimp only [ψ]
          rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.conj_conj]
        have hsum_eq : (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
            ((-Complex.I) * (ψ x * starRingEnd ℂ (ψ x))).re := by
          rw [← Complex.re_sum, ← Finset.mul_sum, ← Complex.sub_re, ← mul_sub, hconj_ψ]
          congr 1; ring
        rw [hsum_eq, Complex.mul_conj]
        simp [Complex.mul_re]
      simp_rw [hzero_pt, integral_zero]
    rwa [hzero] at hd
  · -- Prove convexity lower bound g(t₁) - g(t₀) ≤ E(t₁) - E(t₀) for all t₁ ∈ Icc (-l) l
    intro t₁ ht₁
    obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
    have hu1_cd : ContDiff ℝ ∞ (s.u t₁) := sol_contDiff_space s ht₁
    -- Split energy E(t₁) and E(t₀)
    have he_split : ∀ τ ∈ Icc (-l) l, NLSCritical.energy (s.u τ) =
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) +
        (1 / 6) * (∫ x : R3, ‖s.u τ x‖ ^ 6) := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
        rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
      unfold NLSCritical.energy
      change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2) + (1 / 6) * ‖s.u τ x‖ ^ 6 = _
      rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]
    -- Integrability of g(t₁) and g(t₀)
    have hg_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * s.u τ x).re) volume := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hu2 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      have hψ2 := hψ_pow_int 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (ψ x * s.u τ x).re) :=
        Complex.continuous_re.comp (hψ_cd.continuous.mul (sol_contDiff_space s hτ).continuous)
      exact ((hψ2.const_mul (1 / 2)).add (hu2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(ψ x * s.u τ x).re| ≤ ‖ψ x‖ * ‖s.u τ x‖ := by
                rw [← norm_mul]; exact Complex.abs_re_le_norm _
            _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖ψ x‖ - ‖s.u τ x‖)])
    -- Rewrite g(t₁) - g(t₀) as potential linear part + kinetic linear part (via IBP)
    let w : R3 → ℂ := fun x => s.u t₁ x - s.u t₀ x
    have hw_eq : w = fun x => (f₁ - f₀) x := by ext x; dsimp only [w]; change s.u t₁ x - s.u t₀ x = f₁ x - f₀ x; rw [hf₁, hf₀]
    have hw_cd : ContDiff ℝ ∞ w := hu1_cd.sub hu0_cd
    have hpot_lin_int : Integrable (fun x : R3 =>
        ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) volume := by
      have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) :=
        Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul
          (Complex.conjCLE.continuous.comp hu0_cd.continuous)).mul hw_cd.continuous)
      exact ((hu10.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re|
              ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x‖ := Complex.abs_re_le_norm _
            _ = ‖s.u t₀ x‖ ^ 5 * ‖w x‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Complex.norm_conj]; ring
            _ ≤ (1 / 2) * ‖s.u t₀ x‖ ^ 10 + (1 / 2) * ‖w x‖ ^ 2 := by
                have h := sq_nonneg (‖s.u t₀ x‖ ^ 5 - ‖w x‖)
                have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                nlinarith)
    have hlap_lin_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) volume := fun j => by
      have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
        rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) :=
        Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous).mul
          hw_cd.continuous)
      exact ((hd2u2.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
              ≤ ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by
                calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
                    ≤ ‖starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x‖ := Complex.abs_re_le_norm _
                  _ = ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 + (1 / 2) * ‖w x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖pdc j (pdc j (s.u t₀)) x‖ - ‖w x‖)])
    have hkin_ibp : ∀ j : Fin 3,
        - ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := fun j => by
      have hconj_pd : ∀ x : R3,
          pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x =
            starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) := fun x => by
        have h : HasFDerivAt (fun y => starRingEnd ℂ (pdc j (s.u t₀) y))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (pdc j (s.u t₀)) x)) x :=
          Complex.conjCLE.hasFDerivAt.comp x
            (((contDiff_infty_fderiv_apply hu0_cd (e3 j)).differentiable (by simp) x).hasFDerivAt)
        change fderiv ℝ _ x (e3 j) = _
        rw [h.fderiv]; rfl
      have h1 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖pdc j w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        simp_rw [Complex.norm_conj, ha, hb]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
      have h2 : Integrable (fun x : R3 => ‖pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x‖ * ‖w x‖) volume := by
        simp_rw [hconj_pd, Complex.norm_conj, hf0_d2 j, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j (schwartzPdc j f₀)) (f₁ - f₀)
      have h3 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        simp_rw [Complex.norm_conj, ha, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (f₁ - f₀)
      have hconj_cd : ContDiff ℝ 1 (fun y : R3 => starRingEnd ℂ (pdc j (s.u t₀) y)) :=
        (Complex.conjCLE.contDiff.comp (contDiff_infty_fderiv_apply hu0_cd (e3 j))).of_le (by simp)
      have hibp := ibp_decay_complex_re hconj_cd (hw_cd.of_le (by simp)) j h1 h2 h3
      simp_rw [hconj_pd] at hibp
      exact hibp.symm
    have hg_diff_eq :
        (∫ x : R3, (ψ x * s.u t₁ x).re) - (∫ x : R3, (ψ x * s.u t₀ x).re) =
          (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) +
          ∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re := by
      rw [← integral_sub (hg_int t₁ ht₁) (hg_int t₀ (Ioo_subset_Icc_self ht₀))]
      have hpt : (fun x : R3 => (ψ x * s.u t₁ x).re - (ψ x * s.u t₀ x).re) =
          fun x => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re -
            ∑ j : Fin 3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re := by
        ext x
        rw [← Complex.sub_re, ← mul_sub]
        dsimp only [ψ, w]
        rw [sub_mul, Complex.sub_re, map_sum, Finset.sum_mul, Complex.re_sum]
      rw [hpt, integral_sub hpot_lin_int (integrable_finsetSum _ fun j _ => hlap_lin_int j),
        integral_finsetSum _ fun j _ => hlap_lin_int j]
      have hsum_neg : - ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => hkin_ibp j
      linarith
    -- Kinetic convexity: Re(conj b * (a - b)) ≤ (1/2) |a|^2 - (1/2) |b|^2
    have hkin_conv : (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) ≤
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x‖ ^ 2) -
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdu1 : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₁) = schwartzPdc j f₁ := by ext x; rw [hf₁]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₁) 2 (by norm_num)
      have hdu0 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
      have hlin : Integrable (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) :=
          Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
            (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous).mul
            (contDiff_infty_fderiv_apply hw_cd (e3 j)).continuous)
        have hdom : Integrable (fun x : R3 => ‖schwartzPdc j f₀ x‖ * ‖schwartzPdc j (f₁ - f₀) x‖) volume :=
          schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
        exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, ← ha, ← hb]
          calc |(starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re|
              ≤ ‖starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x‖ := Complex.abs_re_le_norm _
            _ = ‖pdc j (s.u t₀) x‖ * ‖pdc j w x‖ := by rw [norm_mul, Complex.norm_conj])
      rw [← integral_sub hdu1 hdu0, ← integral_const_mul]
      refine integral_mono hlin ((hdu1.sub hdu0).const_mul (1 / 2)) fun x => ?_
      have hpw_pd : pdc j w x = pdc j (s.u t₁) x - pdc j (s.u t₀) x := by
        dsimp only [pdc, w]
        rw [fderiv_fun_sub (hu1_cd.differentiable (by simp) x) (hu0_cd.differentiable (by simp) x)]; rfl
      rw [hpw_pd]
      set a := pdc j (s.u t₁) x
      set b := pdc j (s.u t₀) x
      have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq a, hnsq b]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
    -- Potential convexity: Re(|b|^4 conj b * (a - b)) ≤ (1/6) |a|^6 - (1/6) |b|^6
    have hpot_conv : (∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) ≤
        (1 / 6) * (∫ x : R3, ‖s.u t₁ x‖ ^ 6) - (1 / 6) * (∫ x : R3, ‖s.u t₀ x‖ ^ 6) := by
      have hu1_6 : Integrable (fun x : R3 => ‖s.u t₁ x‖ ^ 6) volume := by
        rw [hf₁]; exact schwartz_integrable_pow f₁ 6 (by norm_num)
      have hu0_6 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
      rw [← mul_sub, ← integral_sub hu1_6 hu0_6, ← integral_const_mul]
      refine integral_mono hpot_lin_int ((hu1_6.sub hu0_6).const_mul (1 / 6)) fun x => ?_
      dsimp only [w]
      set a := s.u t₁ x
      set b := s.u t₀ x
      have hre_le : ((((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)).re ≤ ‖b‖ ^ 5 * ‖a‖ - ‖b‖ ^ 6 := by
        have h1 : (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b) =
            ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) - ((‖b‖ ^ 6 : ℝ) : ℂ) := by
          have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)
              = ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) -
                ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * b) := by ring
            _ = _ := by rw [hbb]; push_cast; ring
        rw [h1, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        have hba : (starRingEnd ℂ b * a).re ≤ ‖b‖ * ‖a‖ := by
          calc (starRingEnd ℂ b * a).re ≤ ‖starRingEnd ℂ b * a‖ :=
                (le_abs_self _).trans (Complex.abs_re_le_norm _)
            _ = ‖b‖ * ‖a‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith [pow_nonneg (norm_nonneg b) 4]
      have hy := young_pow5_mul (norm_nonneg b) (norm_nonneg a)
      linarith
    rw [he_split t₁ ht₁, he_split t₀ (Ioo_subset_Icc_self ht₀), hg_diff_eq]
    linarith

lemma const_of_continuous_and_lower_deriv_zero {l : ℝ} (hl : 0 < l) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc (-l) l))
    (hlow : ∀ t₀ ∈ Ioo (-l) l, ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ E t₁ - E t₀) :
    ∀ t ∈ Icc (-l) l, E t = E 0 := by
  -- First prove E a = E b for all -l < a < b < l via one-sided Dini derivatives
  have hle_open : ∀ a b : ℝ, -l < a → a < b → b < l → E a ≤ E b := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E a + ε * a ≤ E b + ε * b by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E a - E b) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E a - E b) / (2 * (b - a))) hpos
      have hmul : (E a - E b) / (2 * (b - a)) * (b - a) = (E a - E b) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let G : ℝ → ℝ := fun t => E t + ε * t
    have hG_cont : ContinuousOn G (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).add
        (continuousOn_const.mul continuousOn_id)
    let S : Set ℝ := {t ∈ Icc a b | G a ≤ G t}
    have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    have hS_closed : IsClosed S := by
      have heq : S = Icc a b ∩ G ⁻¹' Ici (G a) := by ext t; rfl
      rw [heq]
      exact hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_lt_b : tstar < b := by
      rcases eq_or_lt_of_le htstar_mem.1.2 with heq | hlt'
      · have hGa : G a ≤ G b := heq ▸ htstar_mem.2
        dsimp only [G] at hGa; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith [htstar_mem.1.1], by linarith⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, -ε < h⁻¹ * (g (tstar + h) - g tstar) :=
      hslope.eventually (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (b - tstar) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [htstar_mem.1.1, hh2.1], by linarith [hh2.2]⟩
    have ht_notS : tstar + h ∉ S := fun hmem => by
      have hle : tstar + h ≤ tstar := le_csSup hS_bdd hmem
      linarith [hh2.1]
    have hGt_lt : G (tstar + h) < G a := by
      by_contra hge; push Not at hge; exact ht_notS ⟨ht_mem, hge⟩
    have hGt_lt_star : G (tstar + h) < G tstar := hGt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < -ε * h := by
      dsimp only [G] at hGt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < -ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : h⁻¹ * (g (tstar + h) - g tstar) < -ε := by
      have hpos : 0 < h := hh2.1
      have hinv : h⁻¹ * (-ε * h) = -ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_pos_left hg_lt (inv_pos.mpr hpos)
    linarith
  have hge_open : ∀ a b : ℝ, -l < a → a < b → b < l → E b ≤ E a := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E b - ε * b ≤ E a - ε * a by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E b - E a) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E b - E a) / (2 * (b - a))) hpos
      have hmul : (E b - E a) / (2 * (b - a)) * (b - a) = (E b - E a) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let H : ℝ → ℝ := fun t => E t - ε * t
    have hH_cont : ContinuousOn H (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    let T : Set ℝ := {t ∈ Icc a b | H b ≤ H t}
    have hT_ne : T.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, le_rfl⟩
    have hT_bdd : BddBelow T := ⟨a, fun _ ht => ht.1.1⟩
    have hT_closed : IsClosed T := by
      have heq : T = Icc a b ∩ H ⁻¹' Ici (H b) := by ext t; rfl
      rw [heq]
      exact hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sInf T
    have htstar_mem : tstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ha_lt_tstar : a < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with heq | hlt'
      · have hHb : H b ≤ H a := heq ▸ htstar_mem.2
        dsimp only [H] at hHb; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith, by linarith [htstar_mem.1.2]⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_left
    have hev : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ * (g (tstar + h) - g tstar) < ε :=
      hslope.eventually (Iio_mem_nhds hε)
    have hev2 : ∀ᶠ h : ℝ in 𝓝[<] 0, h ∈ Ioo (a - tstar) 0 :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [hh2.1], by linarith [htstar_mem.1.2, hh2.2]⟩
    have ht_notT : tstar + h ∉ T := fun hmem => by
      have hge : tstar ≤ tstar + h := csInf_le hT_bdd hmem
      linarith [hh2.2]
    have hHt_lt : H (tstar + h) < H b := by
      by_contra hge; push Not at hge; exact ht_notT ⟨ht_mem, hge⟩
    have hHt_lt_star : H (tstar + h) < H tstar := hHt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < ε * h := by
      dsimp only [H] at hHt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : ε < h⁻¹ * (g (tstar + h) - g tstar) := by
      have hneg : h < 0 := hh2.2
      have hne : h ≠ 0 := hneg.ne
      have hinv : h⁻¹ * (ε * h) = ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_neg_left hg_lt (inv_lt_zero.mpr hneg)
    linarith
  have heq_open : ∀ t ∈ Ioo (-l) l, E t = E 0 := fun t ht => by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact le_antisymm (hle_open t 0 ht.1 hlt hl) (hge_open t 0 ht.1 hlt hl)
    · rfl
    · exact le_antisymm (hge_open 0 t (by linarith) hgt ht.2) (hle_open 0 t (by linarith) hgt ht.2)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with htneg | hgt_neg
  · -- t = -l: extend by continuity from Ioo (-l) l
    rw [← htneg]
    let seq : ℕ → ℝ := fun n => -l + l / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
      dsimp only [seq]
      have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
      have h2 : l / ((n : ℝ) + 2) < l := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] (-l)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
      have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E (-l))) :=
      (hE_cont (-l) (htneg ▸ ht)).tendsto.comp hseq_lim
    have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
      have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
      rw [h]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hElim hEconst
  · rcases eq_or_lt_of_le ht.2 with htl | hlt_pos
    · -- t = l: extend by continuity from Ioo (-l) l
      rw [htl]
      let seq : ℕ → ℝ := fun n => l - l / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
        dsimp only [seq]
        have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
        have h2 : l / ((n : ℝ) + 2) < l := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith, by linarith⟩
      have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] l) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
        have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E l)) :=
        (hE_cont l (htl ▸ ht)).tendsto.comp hseq_lim
      have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
        have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
        rw [h]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hElim hEconst
    · exact heq_open t ⟨hgt_neg, hlt_pos⟩

lemma energy_conservation {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0) :=
  const_of_continuous_and_lower_deriv_zero hl (continuousOn_energy s)
    (fun _ ht₀ => energy_convexity_tangent hl s ht₀) t ht

end OMA.Energy3D


namespace NLSCriticalH2Part2

open MeasureTheory Filter Set Real Complex FourierTransform EuclideanSpace
open scoped Topology ENNReal NNReal Pointwise

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

noncomputable def Ufree (t : ℝ) (g : R3 → ℂ) : R3 → ℂ :=
  fourierInv (fun ξ => Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier g ξ)

noncomputable def B8s (f : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)

noncomputable def B8 (a b : ℝ) (f : ℝ → R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, B8s (f t)

noncomputable def gauss3 (s : ℝ) (x : R3) : ℝ :=
  (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * s)))

lemma gauss3_pos {s : ℝ} (hs : 0 < s) (x : R3) : 0 < gauss3 s x := by
  unfold gauss3
  exact mul_pos (rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma gauss3_continuous (s : ℝ) : Continuous (gauss3 s) := by
  unfold gauss3
  exact continuous_const.mul (Real.continuous_exp.comp (((continuous_norm.pow 2).div_const _).neg))

lemma gauss3_integrable {s : ℝ} (hs : 0 < s) : Integrable (gauss3 s) volume := by
  have hb : 0 < 1 / (4 * s) := by positivity
  have h1 : Integrable (fun x : R3 => Real.exp (-(1 / (4 * s)) * ‖x‖ ^ 2)) volume := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at h0
    exact (rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne' h0
  have heq : (fun x : R3 => Real.exp (-(‖x‖ ^ 2 / (4 * s)))) =
      fun x : R3 => Real.exp (-(1 / (4 * s)) * ‖x‖ ^ 2) := by
    ext x; congr 1; ring
  have h2 : gauss3 s = fun x => (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * s)) * ‖x‖ ^ 2) := by
    ext x; unfold gauss3; congr 2; ring
  rw [h2]
  exact h1.const_mul _

lemma gauss3_fourier {s : ℝ} (hs : 0 < s) (ξ : R3) :
    ∫ z : R3, fourierChar (-(inner ℝ z ξ)) • (gauss3 s z : ℂ) =
      ((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < ((1 / (4 * s) : ℝ) : ℂ).re := by simp [hs]
  have hfg := fourier_gaussian_innerProductSpace (V := R3) hb ξ
  rw [Real.fourier_eq] at hfg
  have hdim : Module.finrank ℝ R3 = 3 := by
    simp [R3]
  rw [hdim] at hfg
  have h4s_pos : 0 < 4 * π * s := by positivity
  have hcoeff : ((π : ℂ) / ((1 / (4 * s) : ℝ) : ℂ)) ^ ((3 : ℕ) / (2 : ℂ)) =
      (((4 * π * s) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have h1 : (π : ℂ) / ((1 / (4 * s) : ℝ) : ℂ) = ((4 * π * s : ℝ) : ℂ) := by
      push_cast; field_simp [hs.ne']
    rw [h1, Complex.ofReal_cpow h4s_pos.le]
    congr 1; push_cast; ring
  have hexp_eq : ∀ z : R3,
      Complex.exp (-((1 / (4 * s) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) =
        ((Real.exp (-(‖z‖ ^ 2 / (4 * s))) : ℝ) : ℂ) := fun z => by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hexp_rhs :
      Complex.exp (-(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((1 / (4 * s) : ℝ) : ℂ)) =
        ((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; field_simp [hs.ne']
  simp_rw [hexp_eq] at hfg
  rw [hcoeff, hexp_rhs] at hfg
  have hmul : (((4 * π * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      (((4 * π * s) ^ (3 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h4s_pos]
    norm_num
  have h_pull : ∫ z : R3, fourierChar (-(inner ℝ z ξ)) • (gauss3 s z : ℂ) =
      (((4 * π * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ z : R3, fourierChar (-(inner ℝ z ξ)) • ((Real.exp (-(‖z‖ ^ 2 / (4 * s))) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [gauss3, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
    ring
  rw [h_pull, hfg, ← mul_assoc, hmul, one_mul]

lemma gauss3_integral {s : ℝ} (hs : 0 < s) : ∫ z : R3, gauss3 s z = 1 := by
  have h := gauss3_fourier hs 0
  have h1 : ∀ z : R3, fourierChar (-(inner ℝ z (0 : R3))) • (gauss3 s z : ℂ) = (gauss3 s z : ℂ) := fun z => by
    simp
  simp_rw [h1] at h
  have hcoe : ∫ z : R3, (gauss3 s z : ℂ) = ((∫ z : R3, gauss3 s z : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (gauss3_integrable hs)
  rw [hcoe] at h
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero,
    Complex.ofReal_one] at h
  exact Complex.ofReal_injective h

lemma gauss3_lintegral {s : ℝ} (hs : 0 < s) :
    ∫⁻ z : R3, ENNReal.ofReal (gauss3 s z) = 1 := by
  have hi := ofReal_integral_eq_lintegral_ofReal (gauss3_integrable hs)
    (Eventually.of_forall fun z => (gauss3_pos hs z).le)
  rw [← hi, gauss3_integral hs, ENNReal.ofReal_one]

lemma mul_exp_neg_half_sq_le_one (u : ℝ) :
    u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
  have h1 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
  have h2 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have h3 : u ≤ Real.exp (u ^ 2 / 2) := h2.trans h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h3

lemma gauss3_diff_L1 {s : ℝ} (hs : 0 < s) (h : R3) :
    ∫⁻ z : R3, ENNReal.ofReal |gauss3 s (z + h) - gauss3 s z| ≤
      ENNReal.ofReal (2 ^ (3 / 2 : ℝ) / Real.sqrt s * ‖h‖) := by
  have hpt : ∀ z : R3, |gauss3 s (z + h) - gauss3 s z| ≤
      2 ^ (3 / 2 : ℝ) / Real.sqrt s * ‖h‖ * ∫ θ in (0 : ℝ)..1, gauss3 (2 * s) (z + θ • h) := by
    intro z
    let φ : ℝ → ℝ := fun θ => gauss3 s (z + θ • h)
    let φ' : ℝ → ℝ := fun θ =>
      -((inner ℝ (z + θ • h) h) / (2 * s)) * gauss3 s (z + θ • h)
    have hderiv : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := by
      intro θ
      have hline : HasDerivAt (fun t : ℝ => z + t • h) h θ := by
        simpa using (hasDerivAt_id θ).smul_const h |>.const_add z
      have hnorm : HasDerivAt (fun t : ℝ => ‖z + t • h‖ ^ 2) (2 * inner ℝ (z + θ • h) h) θ := by
        have hsq : (fun t : ℝ => ‖z + t • h‖ ^ 2) = fun t => inner ℝ (z + t • h) (z + t • h) := by
          ext t; exact (real_inner_self_eq_norm_sq _).symm
        rw [hsq]
        have h1 := hline.inner ℝ hline
        have hsym : inner ℝ (z + θ • h) h + inner ℝ h (z + θ • h) = 2 * inner ℝ (z + θ • h) h := by
          rw [real_inner_comm h (z + θ • h)]; ring
        simpa only [hsym] using h1
      have harg : HasDerivAt (fun t : ℝ => -(‖z + t • h‖ ^ 2 / (4 * s)))
          (-(inner ℝ (z + θ • h) h / (2 * s))) θ := by
        have h1 := (hnorm.div_const (4 * s)).neg
        have h2 : -(2 * inner ℝ (z + θ • h) h / (4 * s)) = -(inner ℝ (z + θ • h) h / (2 * s)) := by ring
        rw [h2] at h1
        exact h1
      have hmul := harg.exp.const_mul ((4 * π * s) ^ (-(3 / 2 : ℝ)))
      have h3 : (4 * π * s) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-(‖z + θ • h‖ ^ 2 / (4 * s))) * -(inner ℝ (z + θ • h) h / (2 * s))) =
          φ' θ := by
        dsimp only [φ', gauss3]; ring
      rw [h3] at hmul
      exact hmul
    have hcont' : Continuous φ' := by
      unfold φ'
      exact (((((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const).div_const _).neg).mul
        ((gauss3_continuous s).comp (continuous_const.add (continuous_id.smul continuous_const))))
    have hftc : gauss3 s (z + h) - gauss3 s z = ∫ θ in (0 : ℝ)..1, φ' θ := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) (hcont'.intervalIntegrable 0 1)
      simpa [φ] using this.symm
    rw [hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont'.norm.intervalIntegrable 0 1)
      (((gauss3_continuous (2 * s)).comp (continuous_const.add (continuous_id.smul continuous_const))).const_mul _ |>.intervalIntegrable 0 1)
      fun θ _ => ?_
    dsimp only [φ']
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s),
      abs_of_pos (gauss3_pos hs _)]
    set w : R3 := z + θ • h
    have hcs : |inner ℝ w h| ≤ ‖w‖ * ‖h‖ := abs_real_inner_le_norm w h
    have hu : (‖w‖ / (2 * Real.sqrt s)) * Real.exp (-((‖w‖ / (2 * Real.sqrt s)) ^ 2 / 2)) ≤ 1 :=
      mul_exp_neg_half_sq_le_one _
    have hpow : (4 * π * s) ^ (-(3 / 2 : ℝ)) = 2 ^ (3 / 2 : ℝ) * (4 * π * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
      conv_rhs =>
        rw [show 4 * π * (2 * s) = 2 * (4 * π * s) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 4 * π * s)]
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hexp_split : Real.exp (-(‖w‖ ^ 2 / (4 * s))) =
        Real.exp (-((‖w‖ / (2 * Real.sqrt s)) ^ 2 / 2)) * Real.exp (-(‖w‖ ^ 2 / (4 * (2 * s)))) := by
      rw [← Real.exp_add]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
      field_simp [hs.ne']
      ring
    have hg_nn : 0 ≤ gauss3 s w := (gauss3_pos hs w).le
    have hnn1 : 0 ≤ ‖h‖ / Real.sqrt s := by positivity
    have hnn2 : 0 ≤ 2 ^ (3 / 2 : ℝ) * gauss3 (2 * s) w :=
      mul_nonneg (by positivity) (gauss3_pos (by positivity) w).le
    calc |inner ℝ w h| / (2 * s) * gauss3 s w
        ≤ (‖w‖ * ‖h‖) / (2 * s) * gauss3 s w := by gcongr
      _ = (‖h‖ / Real.sqrt s) * ((‖w‖ / (2 * Real.sqrt s)) * Real.exp (-((‖w‖ / (2 * Real.sqrt s)) ^ 2 / 2))) *
            (2 ^ (3 / 2 : ℝ) * gauss3 (2 * s) w) := by
          unfold gauss3
          rw [hpow, hexp_split]
          have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
          field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
          rw [hsq]
      _ ≤ (‖h‖ / Real.sqrt s) * 1 * (2 ^ (3 / 2 : ℝ) * gauss3 (2 * s) w) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hnn1) hnn2
      _ = 2 ^ (3 / 2 : ℝ) / Real.sqrt s * ‖h‖ * gauss3 (2 * s) w := by ring
  have hstep1 : ∫⁻ z : R3, ENNReal.ofReal |gauss3 s (z + h) - gauss3 s z| ≤
      ∫⁻ z : R3, ENNReal.ofReal (2 ^ (3 / 2 : ℝ) / Real.sqrt s * ‖h‖) *
        ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (gauss3 (2 * s) (z + θ • h)) := by
    refine lintegral_mono fun z => ?_
    refine (ENNReal.ofReal_le_ofReal (hpt z)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hint : IntegrableOn (fun θ : ℝ => gauss3 (2 * s) (z + θ • h)) (Ioc 0 1) volume :=
      ((gauss3_continuous (2 * s)).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (gauss3_pos (by positivity) _).le)]
  refine hstep1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hswap : ∫⁻ z : R3, ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (gauss3 (2 * s) (z + θ • h)) =
      ∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ z : R3, ENNReal.ofReal (gauss3 (2 * s) (z + θ • h)) := by
    refine lintegral_lintegral_swap ?_
    exact (ENNReal.continuous_ofReal.comp ((gauss3_continuous (2 * s)).comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))).measurable.aemeasurable
  rw [hswap]
  have hinner : ∀ θ : ℝ, ∫⁻ z : R3, ENNReal.ofReal (gauss3 (2 * s) (z + θ • h)) = 1 := fun θ => by
    rw [lintegral_add_right_eq_self (fun z => ENNReal.ofReal (gauss3 (2 * s) z)) (θ • h)]
    exact gauss3_lintegral (by positivity)
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul, mul_one]

lemma young_conv_lintegral {p : ℝ} (hp : 1 < p) {K : R3 → ℝ} {f : R3 → ℂ}
    (hK_m : Measurable K) (hf_m : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hK_L1 : ∫⁻ z : R3, ENNReal.ofReal |K z| ≤ ENNReal.ofReal M) :
    ∫⁻ y : R3, ENNReal.ofReal (‖∫ z : R3, (K z : ℂ) * f (y - z)‖ ^ p) ≤
      ENNReal.ofReal (M ^ p) * ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hconj : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp [(show p - 1 ≠ 0 by linarith)]
    ring
  have hpt : ∀ y : R3, ENNReal.ofReal (‖∫ z : R3, (K z : ℂ) * f (y - z)‖ ^ p) ≤
      (∫⁻ z : R3, ENNReal.ofReal |K z|) ^ (p - 1) *
        ∫⁻ z : R3, ENNReal.ofReal |K z| * ENNReal.ofReal (‖f (y - z)‖ ^ p) := by
    intro y
    have hnorm : ENNReal.ofReal ‖∫ z : R3, (K z : ℂ) * f (y - z)‖ ≤
        ∫⁻ z : R3, ENNReal.ofReal |K z| * ENNReal.ofReal ‖f (y - z)‖ := by
      have h1 : ENNReal.ofReal ‖∫ z : R3, (K z : ℂ) * f (y - z)‖ ≤
          ∫⁻ z : R3, ‖(K z : ℂ) * f (y - z)‖ₑ := by
        rw [ofReal_norm]
        exact enorm_integral_le_lintegral_enorm _
      refine h1.trans_eq (lintegral_congr fun z => ?_)
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg _)]
    have hhol : ∫⁻ z : R3, ENNReal.ofReal |K z| * ENNReal.ofReal ‖f (y - z)‖ ≤
        (∫⁻ z : R3, ENNReal.ofReal |K z| * ENNReal.ofReal (‖f (y - z)‖ ^ p)) ^ (1 / p) *
          (∫⁻ z : R3, ENNReal.ofReal |K z|) ^ (1 / (p / (p - 1))) := by
      let A : R3 → ℝ≥0∞ := fun z => (ENNReal.ofReal |K z|) ^ (1 / p) * ENNReal.ofReal ‖f (y - z)‖
      let B : R3 → ℝ≥0∞ := fun z => (ENNReal.ofReal |K z|) ^ (1 - 1 / p)
      have hprod : ∀ z, ENNReal.ofReal |K z| * ENNReal.ofReal ‖f (y - z)‖ = A z * B z := fun z => by
        dsimp only [A, B]
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p) (1 - 1 / p) (by positivity)
          (by rw [sub_nonneg, div_le_one hp_pos]; exact hp.le)]
        simp
      simp_rw [hprod]
      have hA_m : AEMeasurable A volume :=
        (((ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hK_m)).pow_const _).mul
          (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp
            (hf_m.comp (measurable_const.sub measurable_id))))).aemeasurable
      have hB_m : AEMeasurable B volume :=
        ((ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hK_m)).pow_const _).aemeasurable
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA_m hB_m).trans_eq ?_
      congr 1
      · congr 1; refine lintegral_congr fun z => ?_
        dsimp only [A]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      · congr 1; refine lintegral_congr fun z => ?_
        dsimp only [B]
        rw [← ENNReal.rpow_mul]
        have hexp : (1 - 1 / p) * (p / (p - 1)) = 1 := by
          field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]
        rw [hexp, ENNReal.rpow_one]
    have hpow := ENNReal.rpow_le_rpow (hnorm.trans hhol) hp_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le] at hpow
    refine hpow.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hexp2 : 1 / (p / (p - 1)) * p = p - 1 := by
      field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]
    rw [hexp2, mul_comm]
  refine (lintegral_mono hpt).trans ?_
  have hK_fin : (∫⁻ z : R3, ENNReal.ofReal |K z|) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK_L1)
  rw [lintegral_const_mul' _ _ hK_fin]
  have hswap : ∫⁻ y : R3, ∫⁻ z : R3, ENNReal.ofReal |K z| * ENNReal.ofReal (‖f (y - z)‖ ^ p) =
      ∫⁻ z : R3, ∫⁻ y : R3, ENNReal.ofReal |K z| * ENNReal.ofReal (‖f (y - z)‖ ^ p) := by
    refine lintegral_lintegral_swap ?_
    exact ((ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp (hK_m.comp measurable_snd))).mul
      (ENNReal.continuous_ofReal.measurable.comp (((continuous_norm.measurable.comp
        (hf_m.comp (measurable_fst.sub measurable_snd))).pow_const p)))).aemeasurable
  rw [hswap]
  have hshift : ∀ z : R3, ∫⁻ y : R3, ENNReal.ofReal |K z| * ENNReal.ofReal (‖f (y - z)‖ ^ p) =
      ENNReal.ofReal |K z| * ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ p) := fun z => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (‖f y‖ ^ p)) z]
  simp_rw [hshift]
  have hKm_ofR : Measurable (fun z : R3 => ENNReal.ofReal |K z|) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hK_m)
  rw [lintegral_mul_const _ hKm_ofR, ← mul_assoc]
  have hpow_comb : (∫⁻ z : R3, ENNReal.ofReal |K z|) ^ (p - 1) * (∫⁻ z : R3, ENNReal.ofReal |K z|) =
      (∫⁻ z : R3, ENNReal.ofReal |K z|) ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg (p - 1) 1 (by linarith) (by norm_num), ENNReal.rpow_one]
  rw [hpow_comb, ← ENNReal.ofReal_rpow_of_nonneg hM hp_pos.le]
  gcongr

lemma fourierInv_gauss3_mul {s : ℝ} (hs : 0 < s) {h : R3 → ℂ} (hh : Integrable h volume) (y : R3) :
    ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * h ξ) =
      ∫ z : R3, (gauss3 s z : ℂ) * (∫ ξ : R3, fourierChar (inner ℝ ξ (y - z)) • h ξ) := by
  have hstep1 : ∀ ξ : R3,
      fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * h ξ) =
        ∫ z : R3, fourierChar (inner ℝ ξ (y - z)) • ((gauss3 s z : ℂ) * h ξ) := fun ξ => by
    rw [← gauss3_fourier hs ξ, Circle.smul_def, smul_eq_mul, ← integral_mul_const (h ξ),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hchar : fourierChar (inner ℝ ξ y) * fourierChar (-(inner ℝ z ξ)) = fourierChar (inner ℝ ξ (y - z)) := by
      rw [← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm z ξ, sub_eq_add_neg]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, hchar]
    ring
  simp_rw [hstep1]
  have hint_prod : Integrable (Function.uncurry fun ξ z : R3 =>
      fourierChar (inner ℝ ξ (y - z)) • ((gauss3 s z : ℂ) * h ξ)) (volume.prod volume) := by
    have hprod_norm : Integrable (Function.uncurry fun ξ z : R3 => ‖h ξ‖ * gauss3 s z) (volume.prod volume) :=
      hh.norm.mul_prod (gauss3_integrable hs)
    refine hprod_norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((continuous_fourierChar.comp (continuous_fst.inner (continuous_const.sub continuous_snd))).aestronglyMeasurable.smul
        ((Complex.continuous_ofReal.comp ((gauss3_continuous s).comp continuous_snd)).aestronglyMeasurable.mul
          (hh.aestronglyMeasurable.comp_fst)))
    · dsimp only [Function.uncurry]
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (gauss3_pos hs _).le, mul_comm]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

noncomputable def mTilde (k : ℤ) (ξ : R3) : ℝ :=
  Real.exp (-(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) -
    Real.exp (-(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2))

noncomputable def mFull (k : ℤ) (ξ : R3) : ℝ :=
  Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) -
    Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(k - 1)) * ‖ξ‖ ^ 2))

lemma mFull_eq_factor (k : ℤ) (ξ : R3) :
    mFull k ξ =
      (Real.exp (-(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) +
        Real.exp (-(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2))) * mTilde k ξ := by
  unfold mFull mTilde
  have h4 : (4 : ℝ) ^ (-(k - 1)) = 4 * (4 : ℝ) ^ (-k) := by
    rw [show -(k - 1) = 1 + (-k) by ring, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one]
  rw [h4]
  have h1 : Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) =
      Real.exp (-(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) *
        Real.exp (-(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(4 * π ^ 2 * (4 * (4 : ℝ) ^ (-k)) * ‖ξ‖ ^ 2)) =
      Real.exp (-(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) *
        Real.exp (-(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma mTilde_nonneg (k : ℤ) (ξ : R3) : 0 ≤ mTilde k ξ := by
  unfold mTilde
  have hpos : 0 ≤ π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by positivity
  have hle : -(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2) ≤ -(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2) := by
    linarith
  linarith [Real.exp_le_exp.mpr hle]

lemma mTilde_le_one (k : ℤ) (ξ : R3) : mTilde k ξ ≤ 1 := by
  unfold mTilde
  have hpos : 0 ≤ π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by positivity
  have h1 : Real.exp (-(2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-(8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) := Real.exp_pos _
  linarith

lemma mTilde_term_le {u : ℝ} (hu : 0 < u) :
    (Real.exp (-u) - Real.exp (-4 * u)) ^ 2 / u ≤ min (9 * u) (1 / u) := by
  have hnn : 0 ≤ Real.exp (-u) - Real.exp (-4 * u) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -4 * u ≤ -u)]
  refine le_min ?_ ?_
  · have h1 : Real.exp (-u) - Real.exp (-4 * u) ≤ 3 * u := by
      have hfac : Real.exp (-u) - Real.exp (-4 * u) = Real.exp (-u) * (1 - Real.exp (-3 * u)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he2 : 1 - Real.exp (-3 * u) ≤ 3 * u := by
        linarith [Real.add_one_le_exp (-3 * u)]
      have he2_nn : 0 ≤ 1 - Real.exp (-3 * u) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -3 * u ≤ 0)]
      rw [hfac]
      nlinarith [Real.exp_pos (-u)]
    rw [div_le_iff₀ hu]
    nlinarith
  · have h2 : Real.exp (-u) - Real.exp (-4 * u) ≤ 1 := by
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (-4 * u)]
    rw [div_le_div_iff_of_pos_right hu]
    nlinarith

lemma tsum_int_split (f : ℤ → ℝ≥0∞) (k₀ : ℤ) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (k₀ - (n : ℤ))) + ∑' n : ℕ, f (k₀ + 1 + (n : ℤ)) := by
  let S : Set ℤ := Set.Iic k₀
  have h1 : ∑' k : ℤ, f k = (∑' k : S, f k.1) + ∑' k : (Sᶜ : Set ℤ), f k.1 :=
    (ENNReal.summable.tsum_add_tsum_compl (s := S) ENNReal.summable).symm
  rw [h1]
  congr 1
  · let e1 : ℕ ≃ S :=
      { toFun := fun n => ⟨k₀ - (n : ℤ), by show k₀ - (n : ℤ) ≤ k₀; omega⟩
        invFun := fun x => (k₀ - x.1).toNat
        left_inv := fun n => by simp
        right_inv := fun x => by
          ext; have hx : x.1 ≤ k₀ := x.2; dsimp; omega }
    exact (e1.tsum_eq fun x : S => f x.1).symm
  · let e2 : ℕ ≃ (Sᶜ : Set ℤ) :=
      { toFun := fun n => ⟨k₀ + 1 + (n : ℤ), by show ¬ (k₀ + 1 + (n : ℤ) ≤ k₀); omega⟩
        invFun := fun x => (x.1 - (k₀ + 1)).toNat
        left_inv := fun n => by simp
        right_inv := fun x => by
          ext; have hx : ¬ x.1 ≤ k₀ := x.2; dsimp; omega }
    exact (e2.tsum_eq fun x : (Sᶜ : Set ℤ) => f x.1).symm

lemma sqrt_one_half_pow (n : ℕ) :
    Real.sqrt ((1 / 2 : ℝ) ^ n) = (1 / Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih, Real.sqrt_div (by norm_num), Real.sqrt_one]

lemma zpow_floor_log_bounds {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    b ^ (Int.floor (Real.log x / Real.log b)) ≤ x ∧
      x < b ^ (Int.floor (Real.log x / Real.log b) + 1) := by
  have hb_pos : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  set k₀ : ℤ := Int.floor (Real.log x / Real.log b)
  constructor
  · have hle : (k₀ : ℝ) ≤ Real.log x / Real.log b := Int.floor_le _
    rw [le_div_iff₀ hlogb, mul_comm] at hle
    have h1 := Real.exp_le_exp.mpr hle
    rw [Real.exp_log hx, ← Real.rpow_def_of_pos hb_pos, Real.rpow_intCast] at h1
    exact h1
  · have hlt : Real.log x / Real.log b < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ hlogb, mul_comm ((k₀ : ℝ) + 1)] at hlt
    have h1 := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log hx, ← Real.rpow_def_of_pos hb_pos] at h1
    have hcast : b ^ ((k₀ : ℝ) + 1) = b ^ (k₀ + 1) := by
      have h2 := Real.rpow_intCast b (k₀ + 1)
      push_cast at h2
      exact h2
    rwa [hcast] at h1

lemma tsum_mTilde_sq_le (ξ : R3) :
    ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2) ≤
      ENNReal.ofReal (30 * π ^ 2 * ‖ξ‖ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hzero : ∀ k : ℤ, mTilde k 0 = 0 := fun k => by simp [mTilde]
    simp [hzero]
  set r : ℝ := 2 * π ^ 2 * ‖ξ‖ ^ 2
  have hr : 0 < r := by positivity
  set k₀ : ℤ := Int.floor (Real.log r / Real.log 4)
  have ⟨h4_lo, h4_hi⟩ := zpow_floor_log_bounds (b := 4) (by norm_num) hr
  have hterm : ∀ k : ℤ, (2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2 ≤
      r * min (9 * (r * (4 : ℝ) ^ (-k))) (1 / (r * (4 : ℝ) ^ (-k))) := fun k => by
    have hu : 0 < r * (4 : ℝ) ^ (-k) := by positivity
    have hpow2 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
    have hrew : (2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2 =
        r * ((Real.exp (-(r * (4 : ℝ) ^ (-k))) - Real.exp (-4 * (r * (4 : ℝ) ^ (-k)))) ^ 2 /
          (r * (4 : ℝ) ^ (-k))) := by
      have hm : mTilde k ξ = Real.exp (-(r * (4 : ℝ) ^ (-k))) - Real.exp (-4 * (r * (4 : ℝ) ^ (-k))) := by
        unfold mTilde; congr 2 <;> dsimp only [r] <;> ring
      rw [hm, hpow2, zpow_neg]
      field_simp [hr.ne', (zpow_pos (by norm_num : (0 : ℝ) < 4) k).ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (mTilde_term_le hu) hr.le
  rw [tsum_int_split _ k₀]
  have hsum1 : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k₀ - (n : ℤ))) * (mTilde (k₀ - (n : ℤ)) ξ) ^ 2) ≤
      ENNReal.ofReal (r * (4 / 3)) := by
    have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k₀ - (n : ℤ))) * (mTilde (k₀ - (n : ℤ)) ξ) ^ 2) ≤
        ENNReal.ofReal r * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := fun n => by
      rw [← ENNReal.ofReal_mul hr.le]
      refine ENNReal.ofReal_le_ofReal ((hterm _).trans ?_)
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hr.le
      have hlow : (4 : ℝ) ^ n ≤ r * (4 : ℝ) ^ (-(k₀ - (n : ℤ))) := by
        rw [show -(k₀ - (n : ℤ)) = (n : ℤ) - k₀ by ring, zpow_sub₀ (by norm_num),
          zpow_natCast, mul_div_assoc', le_div_iff₀ (zpow_pos (by norm_num) k₀)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) hlow
    refine (ENNReal.tsum_le_tsum hle_n).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = ENNReal.ofReal (4 / 3) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hgeom, ← ENNReal.ofReal_mul hr.le]
  have hsum2 : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k₀ + 1 + (n : ℤ))) * (mTilde (k₀ + 1 + (n : ℤ)) ξ) ^ 2) ≤
      ENNReal.ofReal (r * 12) := by
    have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k₀ + 1 + (n : ℤ))) * (mTilde (k₀ + 1 + (n : ℤ)) ξ) ^ 2) ≤
        ENNReal.ofReal (9 * r) * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := fun n => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hterm _).trans ?_)
      have hhi : r * (4 : ℝ) ^ (-(k₀ + 1 + (n : ℤ))) ≤ (1 / 4 : ℝ) ^ n := by
        rw [show -(k₀ + 1 + (n : ℤ)) = -(k₀ + 1) - (n : ℤ) by ring, zpow_sub₀ (by norm_num),
          zpow_neg, zpow_natCast, one_div, inv_pow, ← mul_div_assoc,
          div_le_iff₀ (by positivity)]
        have h1 : r * ((4 : ℝ) ^ (k₀ + 1))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (zpow_pos (by norm_num) _)]
          exact h4_hi.le
        have h2 : (4 : ℝ) ^ n * ((4 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
      calc r * min (9 * (r * (4 : ℝ) ^ (-(k₀ + 1 + (n : ℤ))))) _
          ≤ r * (9 * (r * (4 : ℝ) ^ (-(k₀ + 1 + (n : ℤ))))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
        _ ≤ r * (9 * (1 / 4 : ℝ) ^ n) := by gcongr
        _ = 9 * r * (1 / 4 : ℝ) ^ n := by ring
    refine (ENNReal.tsum_le_tsum hle_n).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = ENNReal.ofReal (4 / 3) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (add_le_add hsum1 hsum2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [r]; nlinarith [sq_nonneg π, sq_nonneg ‖ξ‖]

noncomputable def schurW (h : R3) (k : ℤ) : ℝ :=
  if h = 0 then 0 else Real.sqrt (min ((2 : ℝ) ^ k * ‖h‖) (((2 : ℝ) ^ k * ‖h‖)⁻¹))

lemma schurW_nonneg (h : R3) (k : ℤ) : 0 ≤ schurW h k := by
  unfold schurW; split_ifs <;> positivity

lemma tsum_inv_sqrt2_le :
    ∑' n : ℕ, ENNReal.ofReal ((1 / Real.sqrt 2) ^ n) ≤ ENNReal.ofReal 5 := by
  set q : ℝ := 1 / Real.sqrt 2
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_of_lt_one hq_nn hq_lt1),
    tsum_geometric_of_lt_one hq_nn hq_lt1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hq_le : q ≤ 5 / 7 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  linarith

lemma tsum_schurW_le (h : R3) :
    ∑' k : ℤ, ENNReal.ofReal (schurW h k) ≤ ENNReal.ofReal 10 := by
  by_cases hh : h = 0
  · simp [schurW, hh]
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hinv_pos : 0 < ‖h‖⁻¹ := inv_pos.mpr hnorm
  set k₀ : ℤ := Int.floor (Real.log ‖h‖⁻¹ / Real.log 2)
  have ⟨h2_lo', h2_hi'⟩ := zpow_floor_log_bounds (b := 2) (by norm_num) hinv_pos
  have h2_lo : (2 : ℝ) ^ k₀ * ‖h‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2_lo' hnorm.le
    rwa [inv_mul_cancel₀ hnorm.ne'] at this
  have h2_hi : 1 < (2 : ℝ) ^ (k₀ + 1) * ‖h‖ := by
    have := mul_lt_mul_of_pos_right h2_hi' hnorm
    rwa [inv_mul_cancel₀ hnorm.ne'] at this
  rw [tsum_int_split _ k₀]
  have hsum1 : ∑' n : ℕ, ENNReal.ofReal (schurW h (k₀ - (n : ℤ))) ≤ ENNReal.ofReal 5 := by
    refine (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_).trans tsum_inv_sqrt2_le
    simp only [schurW, hh, ite_false]
    have hle : (2 : ℝ) ^ (k₀ - (n : ℤ)) * ‖h‖ ≤ (1 / 2 : ℝ) ^ n := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, div_mul_eq_mul_div, one_div, inv_pow,
        div_eq_mul_inv]
      have h1 := mul_le_mul_of_nonneg_right h2_lo (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
      simpa only [one_mul] using h1
    calc Real.sqrt (min ((2 : ℝ) ^ (k₀ - (n : ℤ)) * ‖h‖) _)
        ≤ Real.sqrt ((2 : ℝ) ^ (k₀ - (n : ℤ)) * ‖h‖) := Real.sqrt_le_sqrt (min_le_left _ _)
      _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ n) := Real.sqrt_le_sqrt hle
      _ = (1 / Real.sqrt 2) ^ n := sqrt_one_half_pow n
  have hsum2 : ∑' n : ℕ, ENNReal.ofReal (schurW h (k₀ + 1 + (n : ℤ))) ≤ ENNReal.ofReal 5 := by
    refine (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_).trans tsum_inv_sqrt2_le
    simp only [schurW, hh, ite_false]
    have hge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (k₀ + 1 + (n : ℤ)) * ‖h‖ := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, mul_right_comm]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hle : ((2 : ℝ) ^ (k₀ + 1 + (n : ℤ)) * ‖h‖)⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hge
    calc Real.sqrt (min _ (((2 : ℝ) ^ (k₀ + 1 + (n : ℤ)) * ‖h‖)⁻¹))
        ≤ Real.sqrt (((2 : ℝ) ^ (k₀ + 1 + (n : ℤ)) * ‖h‖)⁻¹) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ n) := Real.sqrt_le_sqrt hle
      _ = (1 / Real.sqrt 2) ^ n := sqrt_one_half_pow n
  refine (add_le_add hsum1 hsum2).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma lintegral_schurW_le :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ k : ℤ,
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) ≤ ENNReal.ofReal C_s := by
  have hvol_fin : volume (Metric.closedBall (0 : R3) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨8 * Real.sqrt 2 * (V1 + 1) * 10 + 1, by positivity, fun k => ?_⟩
  let S : ℤ → Set R3 := fun m => {h : R3 | (2 : ℝ) ^ m ≤ ‖h‖ ∧ ‖h‖ < (2 : ℝ) ^ (m + 1)}
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun m =>
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hcover : ({(0 : R3)}ᶜ : Set R3) ⊆ ⋃ m : ℤ, S m := by
    intro h hh
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hh)
    exact Set.mem_iUnion.mpr ⟨Int.floor (Real.log ‖h‖ / Real.log 2),
      zpow_floor_log_bounds (b := 2) (by norm_num) hpos⟩
  have hzero_ae : (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k)) =
      ∫⁻ h in ({(0 : R3)}ᶜ : Set R3), ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) := by
    symm
    exact setLIntegral_eq_of_support_subset fun h hh h0 => by
      simp only [Set.mem_singleton_iff] at h0
      subst h0
      simp [schurW] at hh
  rw [hzero_ae]
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le S _).trans ?_)
  have hshell : ∀ m : ℤ,
      ∫⁻ h in S m, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) ≤
        ENNReal.ofReal (8 * Real.sqrt 2 * (V1 + 1)) *
          ENNReal.ofReal ((1 / Real.sqrt 2) ^ (Int.natAbs (k + m))) := fun m => by
    have hpt : ∀ h ∈ S m, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-3 * m) * (Real.sqrt 2 * (1 / Real.sqrt 2) ^ (Int.natAbs (k + m)))) := by
      intro h hh
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < ‖h‖ := lt_of_lt_of_le (zpow_pos (by norm_num) m) hh.1
      have hh0 : h ≠ 0 := norm_pos_iff.mp hpos
      have h3 : ‖h‖ ^ (-(3 : ℝ)) ≤ (2 : ℝ) ^ (-3 * m) := by
        rw [Real.rpow_neg hpos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
          show -3 * m = -(m * 3) by ring, zpow_neg, zpow_mul, zpow_ofNat]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh.1 3)
      have hw : schurW h k ≤ Real.sqrt 2 * (1 / Real.sqrt 2) ^ (Int.natAbs (k + m)) := by
        simp only [schurW, hh0, ite_false]
        by_cases hkm : 0 ≤ k + m
        · have habs : (Int.natAbs (k + m) : ℤ) = k + m := Int.natAbs_of_nonneg hkm
          have hge : (2 : ℝ) ^ (Int.natAbs (k + m)) ≤ (2 : ℝ) ^ k * ‖h‖ := by
            rw [← zpow_natCast, habs, zpow_add₀ (by norm_num)]
            exact mul_le_mul_of_nonneg_left hh.1 (by positivity)
          have hle : ((2 : ℝ) ^ k * ‖h‖)⁻¹ ≤ (1 / 2 : ℝ) ^ (Int.natAbs (k + m)) := by
            rw [one_div, inv_pow]
            exact inv_anti₀ (by positivity) hge
          calc Real.sqrt (min _ (((2 : ℝ) ^ k * ‖h‖)⁻¹))
              ≤ Real.sqrt (((2 : ℝ) ^ k * ‖h‖)⁻¹) := Real.sqrt_le_sqrt (min_le_right _ _)
            _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ (Int.natAbs (k + m))) := Real.sqrt_le_sqrt hle
            _ = (1 / Real.sqrt 2) ^ (Int.natAbs (k + m)) := sqrt_one_half_pow _
            _ ≤ Real.sqrt 2 * (1 / Real.sqrt 2) ^ (Int.natAbs (k + m)) := by
                have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
                nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (Int.natAbs (k + m))]
        · have hneg : k + m < 0 := lt_of_not_ge hkm
          have habs : (Int.natAbs (k + m) : ℤ) = -(k + m) := Int.ofNat_natAbs_of_nonpos hneg.le
          have hle : (2 : ℝ) ^ k * ‖h‖ ≤ 2 * (1 / 2 : ℝ) ^ (Int.natAbs (k + m)) := by
            have h1 : (2 : ℝ) ^ k * ‖h‖ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hh.2.le (by positivity)
            refine h1.trans_eq ?_
            rw [← zpow_add₀ (by norm_num), show k + (m + 1) = 1 - (-(k + m)) by ring,
              zpow_sub₀ (by norm_num), zpow_one, ← habs, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
          calc Real.sqrt (min ((2 : ℝ) ^ k * ‖h‖) _)
              ≤ Real.sqrt ((2 : ℝ) ^ k * ‖h‖) := Real.sqrt_le_sqrt (min_le_left _ _)
            _ ≤ Real.sqrt (2 * (1 / 2 : ℝ) ^ (Int.natAbs (k + m))) := Real.sqrt_le_sqrt hle
            _ = Real.sqrt 2 * (1 / Real.sqrt 2) ^ (Int.natAbs (k + m)) := by
                rw [Real.sqrt_mul (by norm_num), sqrt_one_half_pow]
      exact mul_le_mul h3 hw (schurW_nonneg _ _) (by positivity)
    refine (setLIntegral_mono' (hS_meas m) hpt).trans ?_
    rw [setLIntegral_const]
    have hvol_le : volume (S m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * (m + 1))) * ENNReal.ofReal (V1 + 1) := by
      have hsub : S m ⊆ Metric.closedBall (0 : R3) ((2 : ℝ) ^ (m + 1)) := fun h hh => by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact hh.2.le
      refine (measure_mono hsub).trans ?_
      have hrpos : 0 < (2 : ℝ) ^ (m + 1) := zpow_pos (by norm_num) _
      have hsmul : Metric.closedBall (0 : R3) ((2 : ℝ) ^ (m + 1)) =
          ((2 : ℝ) ^ (m + 1)) • Metric.closedBall (0 : R3) 1 := by
        ext x
        simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
        constructor
        · intro hx
          refine ⟨((2 : ℝ) ^ (m + 1))⁻¹ • x, ?_, smul_inv_smul₀ hrpos.ne' x⟩
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos]
          rwa [inv_mul_le_iff₀ hrpos, mul_one]
        · rintro ⟨y, hy, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
          nlinarith
      rw [hsmul, Measure.addHaar_smul volume ((2 : ℝ) ^ (m + 1)) _]
      have hdim : Module.finrank ℝ R3 = 3 := by simp [R3]
      rw [hdim, abs_of_pos (pow_pos hrpos 3)]
      have hpow3 : ((2 : ℝ) ^ (m + 1)) ^ (3 : ℕ) = (2 : ℝ) ^ (3 * (m + 1)) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast
      rw [hpow3]
      gcongr
      rw [← ENNReal.ofReal_toReal hvol_fin]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (mul_le_mul_of_nonneg_left hvol_le (by positivity)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : (2 : ℝ) ^ (-3 * m) * (2 : ℝ) ^ (3 * (m + 1)) = 8 := by
      rw [← zpow_add₀ (by norm_num)]
      have : (-3 * m : ℤ) + 3 * (m + 1) = 3 := by ring
      rw [this]; norm_num
    exact le_of_eq (calc (2 : ℝ) ^ (-3 * m) * (Real.sqrt 2 * (1 / Real.sqrt 2) ^ Int.natAbs (k + m)) *
          (2 : ℝ) ^ (3 * (m + 1)) * (V1 + 1)
        = ((2 : ℝ) ^ (-3 * m) * (2 : ℝ) ^ (3 * (m + 1))) *
            (Real.sqrt 2 * (V1 + 1) * (1 / Real.sqrt 2) ^ Int.natAbs (k + m)) := by ring
      _ = 8 * Real.sqrt 2 * (V1 + 1) * (1 / Real.sqrt 2) ^ Int.natAbs (k + m) := by rw [hcancel]; ring)
  refine (ENNReal.tsum_le_tsum hshell).trans ?_
  rw [ENNReal.tsum_mul_left]
  have hsum_abs : ∑' m : ℤ, ENNReal.ofReal ((1 / Real.sqrt 2) ^ Int.natAbs (k + m)) ≤ ENNReal.ofReal 10 := by
    have hshift : ∑' m : ℤ, ENNReal.ofReal ((1 / Real.sqrt 2) ^ Int.natAbs (k + m)) =
        ∑' j : ℤ, ENNReal.ofReal ((1 / Real.sqrt 2) ^ Int.natAbs j) :=
      (Equiv.addLeft k).tsum_eq (fun j => ENNReal.ofReal ((1 / Real.sqrt 2) ^ Int.natAbs j))
    rw [hshift, tsum_int_split _ 0]
    set q : ℝ := 1 / Real.sqrt 2
    have hq_lt1 : q < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs1 : ∑' n : ℕ, ENNReal.ofReal (q ^ Int.natAbs (0 - (n : ℤ))) ≤ ENNReal.ofReal 5 := by
      have heq : (fun n : ℕ => ENNReal.ofReal (q ^ Int.natAbs (0 - (n : ℤ)))) =
          fun n : ℕ => ENNReal.ofReal ((1 / Real.sqrt 2) ^ n) := by
        ext n; simp [q]
      rw [heq]; exact tsum_inv_sqrt2_le
    have hs2 : ∑' n : ℕ, ENNReal.ofReal (q ^ Int.natAbs (0 + 1 + (n : ℤ))) ≤ ENNReal.ofReal 5 := by
      refine (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_).trans tsum_inv_sqrt2_le
      have habs : Int.natAbs (0 + 1 + (n : ℤ)) = n + 1 := by omega
      rw [habs, pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ q) n]
    refine (add_le_add hs1 hs2).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma tsum_holder_ennreal {p q : ℝ} (hpq : Real.HolderConjugate p q) (f g : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, f k * g k ≤
      (∑' k : ℤ, (f k) ^ p) ^ (1 / p) * (∑' k : ℤ, (g k) ^ q) ^ (1 / q) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hpq
    (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable) (f := f) (g := g)
  simpa only [lintegral_count, Pi.mul_apply] using h1

lemma schur_B8s_bound {C_s : ℝ} (_hCs_pos : 0 < C_s)
    (hCs : ∀ k : ℤ, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) ≤ ENNReal.ofReal C_s)
    {f : R3 → ℂ} {a : ℤ → ℝ≥0∞} {C_w : ℝ} (hCw : 0 ≤ C_w)
    (hbound : ∀ h : R3, h ≠ 0 →
      (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal C_w * ∑' k : ℤ, ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) * a k) :
    B8s f ≤ ENNReal.ofReal ((10 ^ 7 * C_s) * C_w ^ 8) *
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ) := by
  have hzero_ae : B8s f = ∫⁻ h in ({(0 : R3)}ᶜ : Set R3),
      ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) := by
    unfold B8s
    symm
    exact setLIntegral_eq_of_support_subset fun h hh h0 => by
      simp only [Set.mem_singleton_iff] at h0
      subst h0
      simp at hh
  rw [hzero_ae]
  have hpt : ∀ h ∈ ({(0 : R3)}ᶜ : Set R3),
      ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (10 ^ 7 * C_w ^ 8) *
          ∑' k : ℤ, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) *
            (ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ)) := by
    intro h hh
    have hh0 : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
    have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hpow2 : (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) =
        ((∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    rw [hpow2]
    have h1 := ENNReal.rpow_le_rpow (hbound h hh0) (by norm_num : (0 : ℝ) ≤ 8)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
    have hCw8 : (ENNReal.ofReal C_w) ^ (8 : ℝ) = ENNReal.ofReal (C_w ^ 8) := by
      rw [show (8 : ℝ) = (8 : ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow hCw]
    rw [hCw8] at h1
    have hhol : (∑' k : ℤ, ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) * a k) ^ (8 : ℝ) ≤
        ENNReal.ofReal (10 ^ 7) *
          ∑' k : ℤ, ENNReal.ofReal (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4) * (a k) ^ (8 : ℝ) := by
      have hfactor : ∀ k : ℤ,
          ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) * a k =
            (ENNReal.ofReal (schurW h k)) ^ (7 / 8 : ℝ) *
              ((ENNReal.ofReal (schurW h k)) ^ (1 / 8 : ℝ) *
                ENNReal.ofReal (((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ)) * a k) := fun k => by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg (7 / 8) (1 / 8) (by norm_num) (by norm_num)]
        have h78 : (7 / 8 : ℝ) + 1 / 8 = 1 := by norm_num
        rw [h78, ENNReal.rpow_one, ← ENNReal.ofReal_mul (schurW_nonneg _ _)]
        congr 2
        simp only [schurW, hh0, ite_false]
        set x : ℝ := (2 : ℝ) ^ k * ‖h‖
        have hx : 0 < x := by positivity
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
        by_cases hx1 : x ≤ 1
        · have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx1
          rw [min_eq_right hx1, min_eq_left (hx1.trans hxinv), Real.sqrt_mul_self hx.le]
        · have hxgt : 1 < x := lt_of_not_ge hx1
          have hxinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxgt.le
          rw [min_eq_left hxgt.le, min_eq_right (hxinv.trans hxgt.le), inv_mul_cancel₀ hx.ne', Real.sqrt_one]
      simp_rw [hfactor]
      have hconj : Real.HolderConjugate (8 / 7 : ℝ) 8 := by
        rw [Real.holderConjugate_iff]; norm_num
      have hts := tsum_holder_ennreal hconj
        (fun k : ℤ => (ENNReal.ofReal (schurW h k)) ^ (7 / 8 : ℝ))
        (fun k : ℤ => (ENNReal.ofReal (schurW h k)) ^ (1 / 8 : ℝ) *
          ENNReal.ofReal (((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ)) * a k)
      have h8 := ENNReal.rpow_le_rpow hts (by norm_num : (0 : ℝ) ≤ 8)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h8
      have h18 : (1 / (8 / 7 : ℝ)) * 8 = 7 := by norm_num
      have h88 : (1 / (8 : ℝ)) * 8 = 1 := by norm_num
      rw [h18, h88, ENNReal.rpow_one] at h8
      refine h8.trans ?_
      have hleft : (∑' k : ℤ, ((ENNReal.ofReal (schurW h k)) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ)) ^ (7 : ℝ) ≤
          ENNReal.ofReal (10 ^ 7) := by
        have hsimp : ∀ k : ℤ, ((ENNReal.ofReal (schurW h k)) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ) =
            ENNReal.ofReal (schurW h k) := fun k => by
          rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [hsimp]
        rw [show (10 : ℝ) ^ 7 = (10 : ℝ) ^ (7 : ℝ) by norm_num,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
        exact ENNReal.rpow_le_rpow (tsum_schurW_le h) (by norm_num)
      refine mul_le_mul hleft (le_of_eq ?_) (by positivity) (by positivity)
      refine tsum_congr fun k => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one]
      have hx_pow : (ENNReal.ofReal (((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ))) ^ (8 : ℝ) =
          ENNReal.ofReal (((2 : ℝ) ^ k * ‖h‖) ^ 4) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hx_pow, ← ENNReal.ofReal_mul (schurW_nonneg _ _)]
    have h2 : ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        ((∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) ≤
        ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (ENNReal.ofReal (C_w ^ 8) * (ENNReal.ofReal (10 ^ 7) *
            ∑' k : ℤ, ENNReal.ofReal (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4) * (a k) ^ (8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hhol (by positivity))) (by positivity)
    refine h2.trans_eq ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hpow_comb : ‖h‖ ^ (-(7 : ℝ)) * (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4) =
        (‖h‖ ^ (-(3 : ℝ)) * schurW h k) * (2 : ℝ) ^ (4 * k) := by
      rw [mul_pow, show ((2 : ℝ) ^ k) ^ 4 = (2 : ℝ) ^ (4 * k) by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast]
      have h4 : ‖h‖ ^ (-(7 : ℝ)) * ‖h‖ ^ (4 : ℕ) = ‖h‖ ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast ‖h‖ 4, ← Real.rpow_add hnorm]; norm_num
      calc ‖h‖ ^ (-(7 : ℝ)) * (schurW h k * ((2 : ℝ) ^ (4 * k) * ‖h‖ ^ 4))
          = (‖h‖ ^ (-(7 : ℝ)) * ‖h‖ ^ 4) * schurW h k * (2 : ℝ) ^ (4 * k) := by ring
        _ = (‖h‖ ^ (-(3 : ℝ)) * schurW h k) * (2 : ℝ) ^ (4 * k) := by rw [h4]
    have hnn_sw : 0 ≤ schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4 := mul_nonneg (schurW_nonneg _ _) (by positivity)
    have hnn_3 : 0 ≤ ‖h‖ ^ (-(3 : ℝ)) * schurW h k := mul_nonneg (by positivity) (schurW_nonneg _ _)
    calc ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (ENNReal.ofReal (C_w ^ 8) * (ENNReal.ofReal (10 ^ 7) *
            (ENNReal.ofReal (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4) * (a k) ^ (8 : ℝ))))
        = (ENNReal.ofReal (10 ^ 7) * ENNReal.ofReal (C_w ^ 8)) *
            ((ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * ENNReal.ofReal (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4)) * (a k) ^ (8 : ℝ)) := by
          ring
      _ = ENNReal.ofReal (10 ^ 7 * C_w ^ 8) *
            (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)) * (schurW h k * ((2 : ℝ) ^ k * ‖h‖) ^ 4)) * (a k) ^ (8 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (10 ^ 7 * C_w ^ 8) *
            (ENNReal.ofReal ((‖h‖ ^ (-(3 : ℝ)) * schurW h k) * (2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ)) := by
          rw [hpow_comb]
      _ = ENNReal.ofReal (10 ^ 7 * C_w ^ 8) *
            (ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) * (ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ))) := by
          rw [ENNReal.ofReal_mul hnn_3, mul_assoc]
  refine (setLIntegral_mono' (measurableSet_singleton (0 : R3)).compl hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm_w : ∀ k : ℤ, Measurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k)) := fun k =>
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_norm.measurable.pow_const _).mul
        (Measurable.ite (measurableSet_singleton 0) measurable_const
          (Real.continuous_sqrt.measurable.comp
            ((measurable_const.mul continuous_norm.measurable).min
              (measurable_const.mul continuous_norm.measurable).inv))))
  have hm_term : ∀ k : ℤ, AEMeasurable (fun h : R3 =>
      ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) *
        (ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ))) (volume.restrict ({(0 : R3)}ᶜ : Set R3)) := fun k =>
    ((hm_w k).mul measurable_const).aemeasurable
  rw [lintegral_tsum hm_term]
  have hterm_le : ∀ k : ℤ,
      (∫⁻ h in ({(0 : R3)}ᶜ : Set R3), ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) *
          (ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ))) ≤
        ENNReal.ofReal C_s * (ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) * (a k) ^ (8 : ℝ)) := fun k => by
    rw [lintegral_mul_const _ (hm_w k)]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans (hCs k)
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hterm_le) (by positivity)).trans ?_
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have heqc : 10 ^ 7 * C_w ^ 8 * C_s = 10 ^ 7 * C_s * C_w ^ 8 := by ring
  rw [heqc]

lemma tsum_sq_le_sq_tsum (a : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, (a k) ^ (2 : ℝ) ≤ (∑' k : ℤ, a k) ^ (2 : ℝ) := by
  have hpt : ∀ k : ℤ, (a k) ^ (2 : ℝ) ≤ a k * ∑' j : ℤ, a j := fun k => by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
    exact mul_le_mul_of_nonneg_left (ENNReal.le_tsum k) (by positivity)
  refine (ENNReal.tsum_le_tsum hpt).trans_eq ?_
  rw [ENNReal.tsum_mul_right, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]

lemma holder_L4_sq_L10_L52 {f : R3 → ℂ} (hf : Measurable f) :
    (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 4)) ^ (2 : ℝ) ≤
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 10)) ^ (2 / 5 : ℝ) *
        ((∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (4 : ℝ) := by
  have hconj : Real.HolderConjugate (5 : ℝ) (5 / 4 : ℝ) := by
    rw [Real.holderConjugate_iff]; norm_num
  have hsplit : ∀ y : R3, ENNReal.ofReal (‖f y‖ ^ 4) =
      ENNReal.ofReal (‖f y‖ ^ 2) * ENNReal.ofReal (‖f y‖ ^ 2) := fun y => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  simp_rw [hsplit]
  have hm : AEMeasurable (fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 2)) volume :=
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hf).pow_const 2)).aemeasurable
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm hm
  have hsq := ENNReal.rpow_le_rpow hhol (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  refine hsq.trans_eq ?_
  have h1 : ∀ y : R3, (ENNReal.ofReal (‖f y‖ ^ 2)) ^ (5 : ℝ) = ENNReal.ofReal (‖f y‖ ^ 10) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.rpow_natCast ‖f y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h2 : ∀ y : R3, (ENNReal.ofReal (‖f y‖ ^ 2)) ^ (5 / 4 : ℝ) = ENNReal.ofReal (‖f y‖ ^ (5 / 2 : ℝ)) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.rpow_natCast ‖f y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [h1, h2]
  rw [← ENNReal.rpow_mul]
  congr 1 <;> norm_num

lemma free_wave_L10_lintegral_eq
    (hp116 : ∀ {t : ℝ}, t ≠ 0 → ∀ ψ : SchwartzMap R3 ℂ,
      ∀ᵐ x, ‖Ufree t ψ x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖(ψ : R3 → ℂ) y‖)
    (hp_L2 : ∀ t : ℝ, ∀ ψ : SchwartzMap R3 ℂ,
      Integrable (fun x : R3 => ‖Ufree t ψ x‖ ^ 2) volume ∧
      ∫ x : R3, ‖Ufree t ψ x‖ ^ 2 = ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2)
    (ψ : SchwartzMap R3 ℂ) :
    ∫⁻ t : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree t ψ y‖ ^ 10) =
      ENNReal.ofReal (∫ t : ℝ, ∫ y : R3, ‖Ufree t ψ y‖ ^ 10) := by
  have hbasic := OMA.R_NLSCritical_NLS_apriori_R2.U_schwartz_basic ψ
  obtain ⟨_, hcont, ⟨B, hB_nn, hB⟩⟩ := hbasic
  have hcont' : Continuous (Function.uncurry fun t y => Ufree t ψ y) := hcont
  have hB' : ∀ t y, ‖Ufree t ψ y‖ ≤ B := hB
  have hint_y : ∀ t : ℝ, Integrable (fun y : R3 => ‖Ufree t ψ y‖ ^ 10) volume := fun t => by
    refine ((hp_L2 t ψ).1.const_mul (B ^ 8)).mono'
      (((hcont'.comp (continuous_const.prodMk continuous_id)).norm.pow 10).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h8 : ‖Ufree t ψ y‖ ^ 8 ≤ B ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (hB' t y) 8
    calc ‖Ufree t ψ y‖ ^ 10 = ‖Ufree t ψ y‖ ^ 8 * ‖Ufree t ψ y‖ ^ 2 := by ring
      _ ≤ B ^ 8 * ‖Ufree t ψ y‖ ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  have hinner_eq : ∀ t : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree t ψ y‖ ^ 10) =
      ENNReal.ofReal (∫ y : R3, ‖Ufree t ψ y‖ ^ 10) := fun t =>
    (ofReal_integral_eq_lintegral_ofReal (hint_y t) (Eventually.of_forall fun _ => by positivity)).symm
  simp_rw [hinner_eq]
  set L1 : ℝ := ∫ y : R3, ‖(ψ : R3 → ℂ) y‖
  set L2sq : ℝ := ∫ y : R3, ‖(ψ : R3 → ℂ) y‖ ^ 2
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2sq := integral_nonneg fun _ => sq_nonneg _
  set C1 : ℝ := B ^ 8 * L2sq
  set C2 : ℝ := ((4 * π) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 * L2sq
  let dom : ℝ → ℝ := fun t => if |t| ≤ 1 then C1 else C2 * |t| ^ (-(12 : ℝ))
  have hdom_int : Integrable dom volume := by
    have h1 : IntegrableOn dom (Icc (-1) 1) volume := by
      have heq : EqOn dom (fun _ => C1) (Icc (-1) 1) := fun t ht => by
        dsimp only [dom]; rw [if_pos (abs_le.mpr ht)]
      exact IntegrableOn.congr_fun (integrableOn_const (hs := measure_Icc_lt_top.ne)) heq.symm measurableSet_Icc
    have h2 : IntegrableOn dom (Ioi (1 : ℝ)) volume := by
      have heq : EqOn dom (fun t => C2 * t ^ (-(12 : ℝ))) (Ioi (1 : ℝ)) := fun t ht => by
        have hgt : 1 < t := ht
        have habs : ¬ |t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
        dsimp only [dom]; rw [if_neg habs, abs_of_pos (by linarith)]
      have hint : IntegrableOn (fun t : ℝ => C2 * t ^ (-(12 : ℝ))) (Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-12 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul C2
      exact IntegrableOn.congr_fun hint heq.symm measurableSet_Ioi
    have h3 : IntegrableOn dom (Iio (-1 : ℝ)) volume := by
      have heq : EqOn dom (fun t => C2 * (-t) ^ (-(12 : ℝ))) (Iio (-1 : ℝ)) := fun t ht => by
        have hlt : t < -1 := ht
        have habs : ¬ |t| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
        dsimp only [dom]; rw [if_neg habs, abs_of_neg (by linarith)]
      have hcomp : IntegrableOn (fun t : ℝ => C2 * (-t) ^ (-(12 : ℝ))) (Iio (-1 : ℝ)) volume := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : Neg.neg ⁻¹' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
        have hint : IntegrableOn (fun t : ℝ => C2 * t ^ (-(12 : ℝ))) (Ioi (1 : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-12 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul C2
        have hcont_io : ContinuousOn (fun t : ℝ => C2 * (-t) ^ (-(12 : ℝ))) (Iio (-1 : ℝ)) :=
          continuousOn_const.mul (continuousOn_neg.rpow_const fun t ht => Or.inl (by show -t ≠ 0; have : t < -1 := ht; linarith))
        refine ⟨hcont_io.aestronglyMeasurable measurableSet_Iio, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Iio fun t ht => by
          have : 0 < -t := by have : t < -1 := ht; linarith
          positivity)]
        rw [← hpre, hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun t => ENNReal.ofReal (C2 * t ^ (-(12 : ℝ)))) (Ioi 1)]
        rw [← hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have : 0 < t := by have : 1 < t := ht; linarith
          positivity)]
        exact hint.2
      exact IntegrableOn.congr_fun hcomp heq.symm measurableSet_Iio
    have hun : (Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ)) ∪ Iio (-1 : ℝ) = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
      rcases lt_or_ge t (-1) with hlt | hge
      · exact Or.inr hlt
      · rcases le_or_gt t 1 with hle | hgt
        · exact Or.inl (Or.inl ⟨hge, hle⟩)
        · exact Or.inl (Or.inr hgt)
    rw [← integrableOn_univ, ← hun]
    exact (h1.union h2).union h3
  have hint_t : Integrable (fun t : ℝ => ∫ y : R3, ‖Ufree t ψ y‖ ^ 10) volume := by
    refine hdom_int.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((hcont'.norm.pow 10).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      dsimp only [dom]
      split_ifs with hle
      · calc ∫ y : R3, ‖Ufree t ψ y‖ ^ 10
            ≤ ∫ y : R3, B ^ 8 * ‖Ufree t ψ y‖ ^ 2 := by
              refine integral_mono (hint_y t) ((hp_L2 t ψ).1.const_mul _) fun y => ?_
              have h8 := pow_le_pow_left₀ (norm_nonneg _) (hB' t y) 8
              calc ‖Ufree t ψ y‖ ^ 10 = ‖Ufree t ψ y‖ ^ 8 * ‖Ufree t ψ y‖ ^ 2 := by ring
                _ ≤ B ^ 8 * ‖Ufree t ψ y‖ ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
          _ = C1 := by rw [integral_const_mul, (hp_L2 t ψ).2]
      · have habs_gt : 1 < |t| := lt_of_not_ge hle
        have ht0 : t ≠ 0 := by intro h0; subst h0; simp at habs_gt; linarith
        have hae := hp116 ht0 ψ
        have hpt : (fun y : R3 => ‖Ufree t ψ y‖ ^ 10) ≤ᵐ[volume]
            fun y : R3 => (((4 * π) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 * |t| ^ (-(12 : ℝ))) * ‖Ufree t ψ y‖ ^ 2 := by
          filter_upwards [hae] with y hy
          have hpow8 : ‖Ufree t ψ y‖ ^ 8 ≤ ((4 * π * |t|) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 :=
            pow_le_pow_left₀ (norm_nonneg _) hy 8
          have hsplit : ((4 * π * |t|) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 =
              ((4 * π) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 * |t| ^ (-(12 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (abs_nonneg t), mul_right_comm, mul_pow,
              ← Real.rpow_natCast (|t| ^ (-(3 / 2 : ℝ))) 8, ← Real.rpow_mul (abs_nonneg t)]
            norm_num
          rw [← hsplit]
          calc ‖Ufree t ψ y‖ ^ 10 = ‖Ufree t ψ y‖ ^ 8 * ‖Ufree t ψ y‖ ^ 2 := by ring
            _ ≤ ((4 * π * |t|) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 * ‖Ufree t ψ y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hpow8 (sq_nonneg _)
        calc ∫ y : R3, ‖Ufree t ψ y‖ ^ 10
            ≤ ∫ y : R3, (((4 * π) ^ (-(3 / 2 : ℝ)) * L1) ^ 8 * |t| ^ (-(12 : ℝ))) * ‖Ufree t ψ y‖ ^ 2 :=
              integral_mono_ae (hint_y t) ((hp_L2 t ψ).1.const_mul _) hpt
          _ = C2 * |t| ^ (-(12 : ℝ)) := by
              rw [integral_const_mul, (hp_L2 t ψ).2]; dsimp only [C2]; ring
  exact (ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)).symm

noncomputable def phase (t : ℝ) (ξ : R3) : ℂ :=
  Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma phase_norm (t : ℝ) (ξ : R3) : ‖phase t ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_continuous (t : ℝ) : Continuous (phase t) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)

lemma mTilde_continuous (k : ℤ) : Continuous (mTilde k) :=
  (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).sub
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg))

lemma mFull_continuous (k : ℤ) : Continuous (mFull k) :=
  (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).sub
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg))

lemma mFull_abs_le (k : ℤ) (ξ : R3) : |mFull k ξ| ≤ 2 := by
  unfold mFull
  have h1 : 0 < Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) := Real.exp_pos _
  have h2 : Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 by positivity])
  have h3 : 0 < Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(k - 1)) * ‖ξ‖ ^ 2)) := Real.exp_pos _
  have h4 : Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(k - 1)) * ‖ξ‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * (4 : ℝ) ^ (-(k - 1)) * ‖ξ‖ ^ 2 by positivity])
  rw [abs_le]; constructor <;> linarith

noncomputable def vTildeFn (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (y : R3) : ℂ :=
  ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (phase τ ξ * (((mTilde k ξ : ℝ) : ℂ) * (𝓕 g : SchwartzMap R3 ℂ) ξ))

noncomputable def vFullFn (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (y : R3) : ℂ :=
  ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (phase τ ξ * (((mFull k ξ : ℝ) : ℂ) * (𝓕 g : SchwartzMap R3 ℂ) ξ))

lemma vTildeFn_continuous (g : SchwartzMap R3 ℂ) (k : ℤ) :
    Continuous (Function.uncurry (vTildeFn g k)) := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  refine continuous_of_dominated (bound := fun ξ => ‖Fg ξ‖) ?_ ?_ Fg.integrable.norm ?_
  · intro p
    exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous))).aestronglyMeasurable
  · intro p; refine Eventually.of_forall fun ξ => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, phase_norm, one_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)
  · refine Eventually.of_forall fun ξ => ?_
    have hc1 : Continuous (fun p : ℝ × R3 => fourierChar (inner ℝ ξ p.2)) :=
      continuous_fourierChar.comp (continuous_const.inner continuous_snd)
    have hc2 : Continuous (fun p : ℝ × R3 => phase p.1 ξ) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_const.mul continuous_fst).mul continuous_const).neg)).mul continuous_const)
    exact hc1.smul (hc2.mul continuous_const)

lemma vFullFn_continuous (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) :
    Continuous (vFullFn g k τ) := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  refine continuous_of_dominated (bound := fun ξ => 2 * ‖Fg ξ‖) ?_ ?_ (Fg.integrable.norm.const_mul 2) ?_
  · intro y
    exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mFull_continuous k)).mul Fg.continuous))).aestronglyMeasurable
  · intro y; refine Eventually.of_forall fun ξ => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, phase_norm, one_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mFull_abs_le k ξ) (norm_nonneg _)
  · refine Eventually.of_forall fun ξ =>
      (continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul continuous_const

lemma Ufree_eq_integral (g : SchwartzMap R3 ℂ) (τ : ℝ) (y : R3) :
    Ufree τ g y = ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (phase τ ξ * (𝓕 g : SchwartzMap R3 ℂ) ξ) := by
  unfold Ufree phase
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [(congrFun (SchwartzMap.fourier_coe g) ξ).symm]

lemma vTildeFn_bdd (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (y : R3) :
    ‖vTildeFn g k τ y‖ ≤ ∫ ξ : R3, ‖((𝓕 g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  dsimp only [vTildeFn]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ Fg.integrable.norm fun ξ => ?_)
  · refine Fg.integrable.norm.mono'
      (((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous))).norm.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe,
      one_mul, norm_mul, phase_norm, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)
  · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, phase_norm,
      one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)

lemma vTildeFn_conv (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (y : R3) :
    vTildeFn g k τ y = ∫ z : R3,
      (((gauss3 ((4 : ℝ) ^ (-k) / 2) z - gauss3 (2 * (4 : ℝ) ^ (-k)) z : ℝ) : ℂ)) * Ufree τ g (y - z) := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  set s1 : ℝ := (4 : ℝ) ^ (-k) / 2
  set s2 : ℝ := 2 * (4 : ℝ) ^ (-k)
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  have hh_int : Integrable (fun ξ : R3 => phase τ ξ * Fg ξ) volume := by
    refine Fg.integrable.norm.mono' ((phase_continuous _).mul Fg.continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, phase_norm, one_mul]
  have hint_s : ∀ s : ℝ, 0 < s → Integrable (fun ξ : R3 => fourierChar (inner ℝ ξ y) •
      (((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (phase τ ξ * Fg ξ))) volume := fun s hs => by
    refine Fg.integrable.norm.mono'
      (((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg))).mul ((phase_continuous _).mul Fg.continuous)))).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, phase_norm, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * s * ‖ξ‖ ^ 2 by positivity]))
  obtain ⟨_, hUc, Bv, hBv_nn, hBv⟩ := OMA.R_NLSCritical_NLS_apriori_R2.U_schwartz_basic g
  have hint_z : ∀ s : ℝ, 0 < s → Integrable (fun z : R3 => (gauss3 s z : ℂ) * Ufree τ g (y - z)) volume := fun s hs => by
    refine ((gauss3_integrable hs).const_mul Bv).mono'
      ((Complex.continuous_ofReal.comp (gauss3_continuous s)).mul
        ((hUc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss3_pos hs z).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBv τ (y - z)) (gauss3_pos hs z).le
  have hsub_xi : vTildeFn g k τ y =
      (∫ ξ : R3, fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s1 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (phase τ ξ * Fg ξ))) -
      (∫ ξ : R3, fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (phase τ ξ * Fg ξ))) := by
    rw [← integral_sub (hint_s s1 hs1) (hint_s s2 hs2)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [mTilde, s1, s2]
    have h41 : 4 * π ^ 2 * ((4 : ℝ) ^ (-k) / 2) * ‖ξ‖ ^ 2 = 2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by ring
    have h42 : 4 * π ^ 2 * (2 * (4 : ℝ) ^ (-k)) * ‖ξ‖ ^ 2 = 8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by ring
    rw [h41, h42]
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_sub]
    ring
  rw [hsub_xi, fourierInv_gauss3_mul hs1 hh_int y, fourierInv_gauss3_mul hs2 hh_int y]
  have hconv_u : ∀ z : R3, (∫ ξ : R3, fourierChar (inner ℝ ξ (y - z)) • (phase τ ξ * Fg ξ)) = Ufree τ g (y - z) :=
    fun z => (Ufree_eq_integral g τ (y - z)).symm
  simp_rw [hconv_u]
  rw [← integral_sub (hint_z s1 hs1) (hint_z s2 hs2)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  push_cast; ring

lemma vFullFn_conv (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (y : R3) :
    vFullFn g k τ y = ∫ z : R3,
      (((gauss3 ((4 : ℝ) ^ (-k) / 2) z + gauss3 (2 * (4 : ℝ) ^ (-k)) z : ℝ) : ℂ)) * vTildeFn g k τ (y - z) := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  set s1 : ℝ := (4 : ℝ) ^ (-k) / 2
  set s2 : ℝ := 2 * (4 : ℝ) ^ (-k)
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  let hξ : R3 → ℂ := fun ξ => phase τ ξ * (((mTilde k ξ : ℝ) : ℂ) * Fg ξ)
  have hh_int : Integrable hξ volume := by
    refine Fg.integrable.norm.mono'
      ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    dsimp only [hξ]
    rw [norm_mul, phase_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)
  have hint_s : ∀ s : ℝ, 0 < s → Integrable (fun ξ : R3 => fourierChar (inner ℝ ξ y) •
      (((Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * hξ ξ)) volume := fun s hs => by
    refine hh_int.norm.mono'
      ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg))).mul
          ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous)))).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * s * ‖ξ‖ ^ 2 by positivity]))
  set Bvt : ℝ := ∫ ξ : R3, ‖(Fg : R3 → ℂ) ξ‖
  have hint_z : ∀ s : ℝ, 0 < s → Integrable (fun z : R3 => (gauss3 s z : ℂ) * vTildeFn g k τ (y - z)) volume := fun s hs => by
    refine ((gauss3_integrable hs).const_mul Bvt).mono'
      ((Complex.continuous_ofReal.comp (gauss3_continuous s)).mul
        ((vTildeFn_continuous g k).comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss3_pos hs z).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (vTildeFn_bdd g k τ (y - z)) (gauss3_pos hs z).le
  have hadd_xi : vFullFn g k τ y =
      (∫ ξ : R3, fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s1 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * hξ ξ)) +
      (∫ ξ : R3, fourierChar (inner ℝ ξ y) • (((Real.exp (-(4 * π ^ 2 * s2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * hξ ξ)) := by
    rw [← integral_add (hint_s s1 hs1) (hint_s s2 hs2)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [hξ, s1, s2]
    have h41 : 4 * π ^ 2 * ((4 : ℝ) ^ (-k) / 2) * ‖ξ‖ ^ 2 = 2 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by ring
    have h42 : 4 * π ^ 2 * (2 * (4 : ℝ) ^ (-k)) * ‖ξ‖ ^ 2 = 8 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2 := by ring
    rw [h41, h42, mFull_eq_factor k ξ]
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  rw [hadd_xi, fourierInv_gauss3_mul hs1 hh_int y, fourierInv_gauss3_mul hs2 hh_int y]
  change (∫ z : R3, (gauss3 s1 z : ℂ) * vTildeFn g k τ (y - z)) +
    (∫ z : R3, (gauss3 s2 z : ℂ) * vTildeFn g k τ (y - z)) = _
  rw [← integral_add (hint_z s1 hs1) (hint_z s2 hs2)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  push_cast; ring

lemma vTildeFn_L10 (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) :
    ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 10) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 10) * ∫⁻ y : R3, ENNReal.ofReal (‖Ufree τ g y‖ ^ 10) := by
  set s1 : ℝ := (4 : ℝ) ^ (-k) / 2
  set s2 : ℝ := 2 * (4 : ℝ) ^ (-k)
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  have hK_L1 : ∫⁻ z : R3, ENNReal.ofReal |gauss3 s1 z - gauss3 s2 z| ≤ ENNReal.ofReal 2 := by
    have hpt : ∀ z : R3, ENNReal.ofReal |gauss3 s1 z - gauss3 s2 z| ≤
        ENNReal.ofReal (gauss3 s1 z) + ENNReal.ofReal (gauss3 s2 z) := fun z => by
      rw [← ENNReal.ofReal_add (gauss3_pos hs1 z).le (gauss3_pos hs2 z).le]
      exact ENNReal.ofReal_le_ofReal (by
        calc |gauss3 s1 z - gauss3 s2 z| ≤ |gauss3 s1 z| + |gauss3 s2 z| := abs_sub _ _
          _ = gauss3 s1 z + gauss3 s2 z := by rw [abs_of_pos (gauss3_pos hs1 z), abs_of_pos (gauss3_pos hs2 z)])
    refine (lintegral_mono hpt).trans ?_
    have hm1 : Measurable (fun z : R3 => ENNReal.ofReal (gauss3 s1 z)) :=
      ENNReal.continuous_ofReal.measurable.comp (gauss3_continuous s1).measurable
    rw [lintegral_add_left hm1, gauss3_lintegral hs1, gauss3_lintegral hs2]
    norm_num
  have hUc := (OMA.R_NLSCritical_NLS_apriori_R2.U_schwartz_basic g).2.1
  have hyoung := young_conv_lintegral (p := 10) (by norm_num)
    ((gauss3_continuous s1).sub (gauss3_continuous s2)).measurable
    (hUc.comp ((continuous_const (y := τ)).prodMk continuous_id)).measurable
    (by norm_num : (0 : ℝ) ≤ 2) hK_L1
  simpa only [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast, vTildeFn_conv g k τ,
    Function.comp_apply, Function.uncurry_apply_pair, Pi.sub_apply, id_eq, s1, s2, Ufree] using hyoung

lemma vFullFn_diff_L4 (g : SchwartzMap R3 ℂ) (k : ℤ) (τ : ℝ) (h : R3) :
    (∫⁻ y : R3, ENNReal.ofReal (‖vFullFn g k τ (y + h) - vFullFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (8 * min 1 ((2 : ℝ) ^ k * ‖h‖)) *
        (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
  set s1 : ℝ := (4 : ℝ) ^ (-k) / 2
  set s2 : ℝ := 2 * (4 : ℝ) ^ (-k)
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  let K : R3 → ℝ := fun z => gauss3 s1 z + gauss3 s2 z
  let dK : R3 → ℝ := fun z => K (z + h) - K z
  have hdiff_eq : ∀ y : R3, vFullFn g k τ (y + h) - vFullFn g k τ y =
      ∫ z : R3, (dK z : ℂ) * vTildeFn g k τ (y - z) := fun y => by
    rw [vFullFn_conv g k τ (y + h), vFullFn_conv g k τ y]
    have hshift : ∫ z : R3, (K z : ℂ) * vTildeFn g k τ (y + h - z) =
        ∫ z : R3, (K (z + h) : ℂ) * vTildeFn g k τ (y - z) := by
      have h1 := integral_add_right_eq_self (μ := (volume : Measure R3))
        (fun z : R3 => (K z : ℂ) * vTildeFn g k τ (y + h - z)) h
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [show y + h - (z + h) = y - z by abel]
    rw [hshift]
    set Bvt : ℝ := ∫ ξ : R3, ‖((𝓕 g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖
    have hK_int : Integrable K volume := (gauss3_integrable hs1).add (gauss3_integrable hs2)
    have hK_pos : ∀ z, 0 < K z := fun z => add_pos (gauss3_pos hs1 z) (gauss3_pos hs2 z)
    have h1_int : Integrable (fun z : R3 => (K (z + h) : ℂ) * vTildeFn g k τ (y - z)) volume := by
      refine ((hK_int.comp_add_right h).const_mul Bvt).mono'
        ((Complex.continuous_ofReal.comp (((gauss3_continuous s1).add (gauss3_continuous s2)).comp (continuous_id.add continuous_const))).mul
          ((vTildeFn_continuous g k).comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (vTildeFn_bdd g k τ _) (hK_pos _).le
    have h2_int : Integrable (fun z : R3 => (K z : ℂ) * vTildeFn g k τ (y - z)) volume := by
      refine (hK_int.const_mul Bvt).mono'
        ((Complex.continuous_ofReal.comp ((gauss3_continuous s1).add (gauss3_continuous s2))).mul
          ((vTildeFn_continuous g k).comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (vTildeFn_bdd g k τ _) (hK_pos _).le
    rw [← integral_sub h1_int h2_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [dK]; push_cast; ring
  have hdK_L1_A : ∫⁻ z : R3, ENNReal.ofReal |dK z| ≤ ENNReal.ofReal 4 := by
    have hpt : ∀ z : R3, ENNReal.ofReal |dK z| ≤
        ENNReal.ofReal (gauss3 s1 (z + h)) + ENNReal.ofReal (gauss3 s2 (z + h)) +
        (ENNReal.ofReal (gauss3 s1 z) + ENNReal.ofReal (gauss3 s2 z)) := fun z => by
      rw [← ENNReal.ofReal_add (gauss3_pos hs1 _).le (gauss3_pos hs2 _).le,
        ← ENNReal.ofReal_add (gauss3_pos hs1 _).le (gauss3_pos hs2 _).le,
        ← ENNReal.ofReal_add (by linarith [gauss3_pos hs1 (z + h), gauss3_pos hs2 (z + h)])
          (by linarith [gauss3_pos hs1 z, gauss3_pos hs2 z])]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [dK, K]
      calc |gauss3 s1 (z + h) + gauss3 s2 (z + h) - (gauss3 s1 z + gauss3 s2 z)|
          ≤ |gauss3 s1 (z + h) + gauss3 s2 (z + h)| + |gauss3 s1 z + gauss3 s2 z| := abs_sub _ _
        _ = gauss3 s1 (z + h) + gauss3 s2 (z + h) + (gauss3 s1 z + gauss3 s2 z) := by
            rw [abs_of_pos (add_pos (gauss3_pos hs1 _) (gauss3_pos hs2 _)),
              abs_of_pos (add_pos (gauss3_pos hs1 _) (gauss3_pos hs2 _))]
    refine (lintegral_mono hpt).trans ?_
    have hm1 : Measurable (fun z : R3 => ENNReal.ofReal (gauss3 s1 (z + h))) :=
      ENNReal.continuous_ofReal.measurable.comp ((gauss3_continuous s1).comp (continuous_id.add continuous_const)).measurable
    have hm2 : Measurable (fun z : R3 => ENNReal.ofReal (gauss3 s2 (z + h))) :=
      ENNReal.continuous_ofReal.measurable.comp ((gauss3_continuous s2).comp (continuous_id.add continuous_const)).measurable
    have hm3 : Measurable (fun z : R3 => ENNReal.ofReal (gauss3 s1 z)) :=
      ENNReal.continuous_ofReal.measurable.comp (gauss3_continuous s1).measurable
    have hm12 : Measurable (fun z : R3 => ENNReal.ofReal (gauss3 s1 (z + h)) + ENNReal.ofReal (gauss3 s2 (z + h))) :=
      hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1, lintegral_add_left hm3,
      lintegral_add_right_eq_self (fun z => ENNReal.ofReal (gauss3 s1 z)) h,
      lintegral_add_right_eq_self (fun z => ENNReal.ofReal (gauss3 s2 z)) h,
      gauss3_lintegral hs1, gauss3_lintegral hs2]
    norm_num
  have hdK_L1_B : ∫⁻ z : R3, ENNReal.ofReal |dK z| ≤ ENNReal.ofReal (8 * ((2 : ℝ) ^ k * ‖h‖)) := by
    have hpt : ∀ z : R3, ENNReal.ofReal |dK z| ≤
        ENNReal.ofReal |gauss3 s1 (z + h) - gauss3 s1 z| +
        ENNReal.ofReal |gauss3 s2 (z + h) - gauss3 s2 z| := fun z => by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [dK, K]
      rw [show gauss3 s1 (z + h) + gauss3 s2 (z + h) - (gauss3 s1 z + gauss3 s2 z) =
        (gauss3 s1 (z + h) - gauss3 s1 z) + (gauss3 s2 (z + h) - gauss3 s2 z) by ring]
      exact abs_add_le _ _
    refine (lintegral_mono hpt).trans ?_
    have hm1 : Measurable (fun z : R3 => ENNReal.ofReal |gauss3 s1 (z + h) - gauss3 s1 z|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (((gauss3_continuous s1).comp (continuous_id.add continuous_const)).sub (gauss3_continuous s1)).measurable)
    rw [lintegral_add_left hm1]
    refine (add_le_add (gauss3_diff_L1 hs1 h) (gauss3_diff_L1 hs2 h)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq4 : Real.sqrt ((4 : ℝ) ^ (-k)) = ((2 : ℝ) ^ k)⁻¹ := by
      have h1 : (4 : ℝ) ^ (-k) = (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
        calc (4 : ℝ) ^ (-k) = ((2 : ℝ) ^ (2 : ℤ)) ^ (-k) := by norm_num
          _ = (2 : ℝ) ^ (-(2 * k)) := by rw [← zpow_mul]; congr 1; ring
          _ = (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
            rw [inv_pow, ← zpow_natCast, ← zpow_mul, ← zpow_neg]; congr 1; ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hinv1 : 2 ^ (3 / 2 : ℝ) / Real.sqrt s1 = 4 * (2 : ℝ) ^ k := by
      dsimp only [s1]
      rw [Real.sqrt_div (by positivity), hsq4, h232]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (zpow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hinv2 : 2 ^ (3 / 2 : ℝ) / Real.sqrt s2 = 2 * (2 : ℝ) ^ k := by
      dsimp only [s2]
      rw [Real.sqrt_mul (by norm_num), hsq4, h232]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (zpow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    rw [hinv1, hinv2]
    have hnn : 0 ≤ (2 : ℝ) ^ k * ‖h‖ := by positivity
    linarith
  have hdK_L1 : ∫⁻ z : R3, ENNReal.ofReal |dK z| ≤ ENNReal.ofReal (8 * min 1 ((2 : ℝ) ^ k * ‖h‖)) := by
    rcases le_total 1 ((2 : ℝ) ^ k * ‖h‖) with hle | hge
    · rw [min_eq_left hle]
      exact hdK_L1_A.trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · rw [min_eq_right hge]
      exact hdK_L1_B
  have hyoung := young_conv_lintegral (p := 4) (by norm_num)
    ((((gauss3_continuous s1).add (gauss3_continuous s2)).comp (continuous_id.add (continuous_const (y := h)))).sub
      ((gauss3_continuous s1).add (gauss3_continuous s2))).measurable
    ((vTildeFn_continuous g k).comp ((continuous_const (y := τ)).prodMk continuous_id)).measurable
    (by positivity) hdK_L1
  have hy4 : ∫⁻ y : R3, ENNReal.ofReal (‖vFullFn g k τ (y + h) - vFullFn g k τ y‖ ^ 4) ≤
      ENNReal.ofReal ((8 * min 1 ((2 : ℝ) ^ k * ‖h‖)) ^ 4) *
        ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4) := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, hdiff_eq, dK, K,
      Function.comp_apply, Function.uncurry_apply_pair, Pi.sub_apply, Pi.add_apply, id_eq] using hyoung
  have hpow := ENNReal.rpow_le_rpow hy4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hpow
  simpa only [show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using hpow

lemma vFullFn_tele_lim (g : SchwartzMap R3 ℂ) (τ : ℝ) (y : R3) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), vFullFn g k τ y) atTop (𝓝 (Ufree τ g y)) := by
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), vFullFn g k τ y =
      ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (phase τ ξ *
        (((Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) -
           Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) * Fg ξ) := fun M => by
    have hint_k : ∀ k : ℤ, Integrable (fun ξ : R3 =>
        fourierChar (inner ℝ ξ y) • (phase τ ξ * (((mFull k ξ : ℝ) : ℂ) * Fg ξ))) volume := fun k => by
      refine (Fg.integrable.norm.const_mul 2).mono'
        ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((phase_continuous _).mul ((Complex.continuous_ofReal.comp (mFull_continuous k)).mul Fg.continuous))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, phase_norm,
        one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mFull_abs_le k ξ) (norm_nonneg _)
    dsimp only [vFullFn]
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have htele : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), mFull k ξ =
        Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) -
          Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) := by
      let G : ℤ → ℝ := fun k => Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-k) * ‖ξ‖ ^ 2))
      have hstep : ∀ k : ℤ, mFull k ξ = G k - G (k - 1) := fun _ => rfl
      simp_rw [hstep]; clear hstep
      induction M with
      | zero => simp [G]
      | succ m ih =>
        have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
        have hb : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        have hc : -(-((m + 1 : ℕ) : ℤ)) = ((m : ℤ) + 1) := by omega
        have hd : -(-((m + 1 : ℕ) : ℤ) - 1) = (((m + 1 : ℕ) : ℤ) + 1) := by omega
        simp only [G] at *
        rw [hb, hc, hd]; ring
    have hpull : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        fourierChar (inner ℝ ξ y) • (phase τ ξ * (((mFull k ξ : ℝ) : ℂ) * Fg ξ)) =
        fourierChar (inner ℝ ξ y) • (phase τ ξ *
          (((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), mFull k ξ : ℝ) : ℂ)) * Fg ξ) := by
      simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    dsimp only
    rw [hpull, htele]
  simp_rw [hsum_eq, Ufree_eq_integral g τ y]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖Fg ξ‖) ?_ Fg.integrable.norm ?_ ?_
  · intro M
    exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (((phase_continuous _).mul (Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).sub
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg))))).mul Fg.continuous)).aestronglyMeasurable
  · intro M; refine Eventually.of_forall fun ξ => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_mul,
      phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 < Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) := Real.exp_pos _
    have h2 : Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2 by positivity])
    have h3 : 0 < Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) := Real.exp_pos _
    have h4 : Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ 4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2 by positivity])
    have habs : |Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) -
        Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  · have hae_ne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with ξ hξ
    have hnorm_pos : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hlim1 : Tendsto (fun M : ℕ => Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2))) atTop (𝓝 1) := by
      have hpow : Tendsto (fun M : ℕ => (1 / 4 : ℝ) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have harg : Tendsto (fun M : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) atTop (𝓝 0) := by
        have heq : (fun M : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ (-(M : ℤ)) * ‖ξ‖ ^ 2)) =
            fun M : ℕ => (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) * (1 / 4 : ℝ) ^ M := by
          ext M; rw [zpow_neg, zpow_natCast, one_div, inv_pow]; ring
        rw [heq]; simpa using hpow.const_mul (-(4 * π ^ 2 * ‖ξ‖ ^ 2))
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
    have hlim2 : Tendsto (fun M : ℕ => Real.exp (-(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun M : ℕ => (4 : ℝ) ^ (M + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp (tendsto_add_atTop_nat 1)
      have harg : Tendsto (fun M : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) atTop atBot := by
        have heq : (fun M : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ ((M : ℤ) + 1) * ‖ξ‖ ^ 2)) =
            fun M : ℕ => -((4 * π ^ 2 * ‖ξ‖ ^ 2) * (4 : ℝ) ^ (M + 1)) := by
          ext M; rw [show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring
        rw [heq]
        exact Filter.tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hnorm_pos)
      exact Real.tendsto_exp_atBot.comp harg
    have hdiff := (Complex.continuous_ofReal.tendsto _).comp (hlim1.sub hlim2)
    simp only [sub_zero, Complex.ofReal_one] at hdiff
    have hfinal := ((tendsto_const_nhds (x := phase τ ξ)).mul hdiff).mul_const (Fg ξ)
    simpa using (tendsto_const_nhds (x := fourierChar (inner ℝ ξ y))).smul hfinal

lemma dyadic_B8s_bound {C_s : ℝ} (hCs_pos : 0 < C_s)
    (hCs : ∀ k : ℤ, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * schurW h k) ≤ ENNReal.ofReal C_s)
    (g : SchwartzMap R3 ℂ) (τ : ℝ) :
    B8s (Ufree τ g) ≤ ENNReal.ofReal ((10 ^ 7 * C_s) * (8 : ℝ) ^ 8) *
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) *
        (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (2 : ℝ) := by
  have hL4_sub : ∀ h : R3, h ≠ 0 →
      (∫⁻ y : R3, ENNReal.ofReal (‖Ufree τ g (y + h) - Ufree τ g y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal 8 * ∑' k : ℤ, ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) *
          (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
    intro h _
    let S_M : ℕ → R3 → ℂ := fun M y => ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (vFullFn g k τ (y + h) - vFullFn g k τ y)
    have hS_lim : ∀ y : R3, Tendsto (fun M : ℕ => ENNReal.ofReal (‖S_M M y‖ ^ 4)) atTop
        (𝓝 (ENNReal.ofReal (‖Ufree τ g (y + h) - Ufree τ g y‖ ^ 4))) := fun y => by
      have h1 : Tendsto (fun M : ℕ => S_M M y) atTop (𝓝 (Ufree τ g (y + h) - Ufree τ g y)) := by
        have heq : ∀ M : ℕ, S_M M y =
            (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), vFullFn g k τ (y + h)) -
            (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), vFullFn g k τ y) := fun M => Finset.sum_sub_distrib _ _
        simp_rw [heq]
        exact (vFullFn_tele_lim g τ (y + h)).sub (vFullFn_tele_lim g τ y)
      exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.norm.pow 4)
    have hfatou : ∫⁻ y : R3, ENNReal.ofReal (‖Ufree τ g (y + h) - Ufree τ g y‖ ^ 4) ≤
        liminf (fun M : ℕ => ∫⁻ y : R3, ENNReal.ofReal (‖S_M M y‖ ^ 4)) atTop := by
      have hmeas : ∀ M : ℕ, Measurable (fun y : R3 => ENNReal.ofReal (‖S_M M y‖ ^ 4)) := fun M =>
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_finsetSum _ fun k _ => ((vFullFn_continuous g k τ).comp (continuous_id.add continuous_const)).sub
            (vFullFn_continuous g k τ)).norm.pow 4).measurable
      have hlim_eq : (fun y : R3 => ENNReal.ofReal (‖Ufree τ g (y + h) - Ufree τ g y‖ ^ 4)) =
          fun y : R3 => liminf (fun M : ℕ => ENNReal.ofReal (‖S_M M y‖ ^ 4)) atTop := by
        ext y; exact (hS_lim y).liminf_eq.symm
      rw [hlim_eq]
      exact lintegral_liminf_le hmeas
    have hM_bound : ∀ M : ℕ,
        (∫⁻ y : R3, ENNReal.ofReal (‖S_M M y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal 8 * ∑' k : ℤ, ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) *
            (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ) := fun M => by
      have heLp_eq : ∀ f : R3 → ℂ, (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 4)) ^ (1 / 4 : ℝ) = eLpNorm f 4 volume := fun f => by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      rw [heLp_eq]
      have hgen : ∀ (s : Finset ℤ), eLpNorm (fun y => ∑ k ∈ s, (vFullFn g k τ (y + h) - vFullFn g k τ y)) 4 volume ≤
          ∑ k ∈ s, eLpNorm (fun y => vFullFn g k τ (y + h) - vFullFn g k τ y) 4 volume := by
        intro s; classical
        induction s using Finset.induction with
        | empty => simp
        | @insert a s' ha ih =>
          have hfun : (fun y => ∑ k ∈ insert a s', (vFullFn g k τ (y + h) - vFullFn g k τ y)) =
              (fun y => vFullFn g a τ (y + h) - vFullFn g a τ y) +
                fun y => ∑ k ∈ s', (vFullFn g k τ (y + h) - vFullFn g k τ y) := by
            ext y; simp [Finset.sum_insert ha]
          rw [hfun, Finset.sum_insert ha]
          have htri := eLpNorm_add_le (μ := volume)
            (f := fun y => vFullFn g a τ (y + h) - vFullFn g a τ y)
            (g := fun y => ∑ k ∈ s', (vFullFn g k τ (y + h) - vFullFn g k τ y))
            (((vFullFn_continuous g a τ).comp (continuous_id.add continuous_const)).sub (vFullFn_continuous g a τ)).aestronglyMeasurable
            ((continuous_finsetSum s' fun k _ => ((vFullFn_continuous g k τ).comp (continuous_id.add continuous_const)).sub
              (vFullFn_continuous g k τ)).aestronglyMeasurable) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
          exact htri.trans (add_le_add le_rfl ih)
      refine (hgen _).trans ?_
      have hterm : ∀ k : ℤ, eLpNorm (fun y => vFullFn g k τ (y + h) - vFullFn g k τ y) 4 volume ≤
          ENNReal.ofReal 8 * (ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) *
            (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ)) := fun k => by
        rw [← heLp_eq]
        refine (vFullFn_diff_L4 g k τ h).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [← Finset.mul_sum]
      gcongr
      exact ENNReal.sum_le_tsum _
    set R_rhs : ℝ≥0∞ := ENNReal.ofReal 8 * ∑' k : ℤ, ENNReal.ofReal (min 1 ((2 : ℝ) ^ k * ‖h‖)) *
      (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k τ y‖ ^ 4)) ^ (1 / 4 : ℝ)
    have hM_4 : ∀ M : ℕ, ∫⁻ y : R3, ENNReal.ofReal (‖S_M M y‖ ^ 4) ≤ R_rhs ^ (4 : ℝ) := fun M => by
      have h := ENNReal.rpow_le_rpow (hM_bound M) (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul] at h
      simpa only [show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one] using h
    have hlim_le : liminf (fun M : ℕ => ∫⁻ y : R3, ENNReal.ofReal (‖S_M M y‖ ^ 4)) atTop ≤ R_rhs ^ (4 : ℝ) :=
      liminf_le_of_frequently_le' (Eventually.of_forall hM_4).frequently
    have hfinal := ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← ENNReal.rpow_mul] at hfinal
    simpa only [show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hfinal
  have hschur := schur_B8s_bound hCs_pos hCs (by norm_num : (0 : ℝ) ≤ 8) hL4_sub
  refine hschur.trans_eq ?_
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  rw [← ENNReal.rpow_mul]; norm_num

lemma free_wave_B8_interp
    (p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3)
    (hp0_fourier : ∀ (t : ℝ) (h : R3 → ℂ) (_hh1 : Integrable h volume) (hh2 : MemLp h 2 volume),
      ((p0 t ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hh2.toLp h)) : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun y => ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (phase t ξ * h ξ))
    (hp68_20_3 : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (f : L2R3),
      (∫⁻ t in Icc (-T) T,
        ((∫⁻ x : R3, ENNReal.ofReal (‖(p0 t f : R3 → ℂ) x‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ)) ^ (3 / 20 : ℝ) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖f‖)
    (hp116 : ∀ {t : ℝ}, t ≠ 0 → ∀ ψ : SchwartzMap R3 ℂ,
      ∀ᵐ x, ‖Ufree t ψ x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖(ψ : R3 → ℂ) y‖)
    (hp_L2 : ∀ t : ℝ, ∀ ψ : SchwartzMap R3 ℂ,
      Integrable (fun x : R3 => ‖Ufree t ψ x‖ ^ 2) volume ∧
      ∫ x : R3, ‖Ufree t ψ x‖ ^ 2 = ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2)
    (E₀ : ℝ) (hE₀ : 0 < E₀) :
    ∃ C_u > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ t₀ ∈ Icc (-l) l, ∀ f₁ f₂ g₁ g₂ : SchwartzMap R3 ℂ,
        (∀ y, (f₁ : R3 → ℂ) y - (f₂ : R3 → ℂ) y = (g₁ : R3 → ℂ) y + (g₂ : R3 → ℂ) y) →
        NLSCritical.energy f₁ ≤ E₀ → NLSCritical.energy f₂ ≤ 2 * E₀ →
        B8 (-l) l (fun t => Ufree (t - t₀) (fun z => (g₁ : R3 → ℂ) z + (g₂ : R3 → ℂ) z)) ≤
          ENNReal.ofReal (C_u * ((∫ t : ℝ, ∫ y : R3, ‖Ufree t g₁ y‖ ^ 10) +
            (∫ t : ℝ, ∫ y : R3, ‖Ufree t g₂ y‖ ^ 10)) ^ (2 / 5 : ℝ)) := by
  obtain ⟨C_str, hCstr_pos, hstr⟩ := hp68_20_3
  obtain ⟨C_s, hCs_pos, hCs⟩ := lintegral_schurW_le
  set C_B : ℝ := 10 ^ 7 * C_s
  set C_u : ℝ := C_B * (8 : ℝ) ^ 8 * (2 : ℝ) ^ 8 * C_str ^ 4 * (90 * E₀) ^ 2
  refine ⟨C_u, by positivity, fun l hl t₀ ht₀ f₁ f₂ g₁ g₂ hfg hf₁ hf₂ => ?_⟩
  let g : SchwartzMap R3 ℂ := g₁ + g₂
  have hg_coe : (fun z : R3 => (g₁ : R3 → ℂ) z + (g₂ : R3 → ℂ) z) = (g : R3 → ℂ) := rfl
  rw [hg_coe]
  let Fg : SchwartzMap R3 ℂ := 𝓕 g
  have hFg_eq : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = Fg ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe g) ξ).symm
  -- Step 1: Integrate dyadic_B8s_bound over t in Icc (-l) l
  have hB8_step1 : B8 (-l) l (fun t => Ufree (t - t₀) g) ≤ ENNReal.ofReal (C_B * (8 : ℝ) ^ 8) *
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) *
        ∫⁻ t in Icc (-l) l, (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ) := by
    unfold B8
    refine (setLIntegral_mono' measurableSet_Icc fun t _ => dyadic_B8s_bound hCs_pos hCs g (t - t₀)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm_k : ∀ k : ℤ, Measurable (fun t : ℝ =>
        ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) *
          (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ)) := fun k => by
      have hm_int : Measurable (fun t : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) :=
        Measurable.lintegral_prod_right' (f := fun p : ℝ × R3 => ENNReal.ofReal (‖vTildeFn g k (p.1 - t₀) p.2‖ ^ 4))
          (ENNReal.continuous_ofReal.measurable.comp
            ((((vTildeFn_continuous g k).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 4).measurable))
      exact measurable_const.mul (hm_int.pow_const 2)
    rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
    refine le_of_eq (congrArg (ENNReal.ofReal (C_B * (8 : ℝ) ^ 8) * ·) (tsum_congr fun k => ?_))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 2: Bound L10 of Ufree (t - t₀) g by 2^10 * A10
  set A10 : ℝ := (∫ t : ℝ, ∫ y : R3, ‖Ufree t g₁ y‖ ^ 10) + (∫ t : ℝ, ∫ y : R3, ‖Ufree t g₂ y‖ ^ 10)
  have hA10_nn : 0 ≤ A10 :=
    add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
  have hv_L10_le : ∫⁻ t in Icc (-l) l, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) g y‖ ^ 10) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 10 * A10) := by
    have hv_add : ∀ t y, Ufree (t - t₀) g y = Ufree (t - t₀) g₁ y + Ufree (t - t₀) g₂ y := by
      intro t y
      rw [Ufree_eq_integral g, Ufree_eq_integral g₁, Ufree_eq_integral g₂]
      have hint_g : ∀ ψ : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 =>
          fourierChar (inner ℝ ξ y) • (phase (t - t₀) ξ * (𝓕 ψ : SchwartzMap R3 ℂ) ξ)) volume := fun ψ => by
        let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
        refine Fψ.integrable.norm.mono'
          ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
            ((phase_continuous _).mul Fψ.continuous)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, phase_norm, one_mul]
      rw [← integral_add (hint_g g₁) (hint_g g₂)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hmap : (𝓕 (g₁ + g₂) : SchwartzMap R3 ℂ) ξ = (𝓕 g₁ : SchwartzMap R3 ℂ) ξ + (𝓕 g₂ : SchwartzMap R3 ℂ) ξ := by
        change (SchwartzMap.fourierTransformCLM ℂ (g₁ + g₂)) ξ = _
        rw [map_add]; rfl
      dsimp only [g]; rw [hmap]
      simp only [Circle.smul_def, smul_eq_mul]; ring
    have hpt10 : ∀ t y, ENNReal.ofReal (‖Ufree (t - t₀) g y‖ ^ 10) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 10) *
          (ENNReal.ofReal (‖Ufree (t - t₀) g₁ y‖ ^ 10) + ENNReal.ofReal (‖Ufree (t - t₀) g₂ y‖ ^ 10)) := fun t y => by
      rw [hv_add t y, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h10 := OMA.R_NLSCritical_NLS_apriori_R2.norm_add_pow10_le (Ufree (t - t₀) g₁ y) (Ufree (t - t₀) g₂ y)
      linarith
    have hstep1 : ∫⁻ t in Icc (-l) l, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) g y‖ ^ 10) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal ((2 : ℝ) ^ 10) *
          ((∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) g₁ y‖ ^ 10)) +
           (∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) g₂ y‖ ^ 10))) := by
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
      refine (lintegral_mono (hpt10 t)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      have hm1 : Measurable (fun y : R3 => ENNReal.ofReal (‖Ufree (t - t₀) g₁ y‖ ^ 10)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((((OMA.R_NLSCritical_NLS_apriori_R2.U_schwartz_basic g₁).2.1).comp
            (continuous_const.prodMk continuous_id)).norm.pow 10).measurable
      rw [lintegral_add_left hm1]
    refine hstep1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmt1 : Measurable (fun t : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) g₁ y‖ ^ 10)) :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ × R3 => ENNReal.ofReal (‖Ufree (p.1 - t₀) g₁ p.2‖ ^ 10))
        (ENNReal.continuous_ofReal.measurable.comp
          ((((OMA.R_NLSCritical_NLS_apriori_R2.U_schwartz_basic g₁).2.1).comp
            ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 10).measurable)
    rw [lintegral_add_left hmt1,
      lintegral_sub_right_eq_self (fun t => ∫⁻ y : R3, ENNReal.ofReal (‖Ufree t g₁ y‖ ^ 10)) t₀,
      lintegral_sub_right_eq_self (fun t => ∫⁻ y : R3, ENNReal.ofReal (‖Ufree t g₂ y‖ ^ 10)) t₀,
      free_wave_L10_lintegral_eq hp116 hp_L2 g₁,
      free_wave_L10_lintegral_eq hp116 hp_L2 g₂,
      ← ENNReal.ofReal_add (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => integral_nonneg fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  -- Step 3: Per-k Holder + Strichartz p68(20/3, 5/2)
  have hgTilde_mem1 : ∀ k : ℤ, Integrable (fun ξ : R3 => ((mTilde k ξ : ℝ) : ℂ) * Fg ξ) volume := fun k => by
    refine Fg.integrable.norm.mono' ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)
  have hgTilde_mem2 : ∀ k : ℤ, MemLp (fun ξ : R3 => ((mTilde k ξ : ℝ) : ℂ) * Fg ξ) 2 volume := fun k => by
    refine (Fg.memLp 2 volume).mono ((Complex.continuous_ofReal.comp (mTilde_continuous k)).mul Fg.continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mTilde_nonneg k ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mTilde_le_one k ξ)
  let gTilde_L2 : ℤ → L2R3 := fun k =>
    (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hgTilde_mem2 k).toLp (fun ξ => ((mTilde k ξ : ℝ) : ℂ) * Fg ξ))
  have hk_bound : ∀ k : ℤ,
      ∫⁻ t in Icc (-l) l, (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 8 * C_str ^ 4) * ENNReal.ofReal (A10 ^ (2 / 5 : ℝ)) *
          (ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2)) ^ (2 : ℝ) := by
    intro k
    have hpt_t : ∀ t : ℝ, (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ) ≤
        (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10)) ^ (2 / 5 : ℝ) *
          ((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (4 : ℝ) := fun t =>
      holder_L4_sq_L10_L52 ((vTildeFn_continuous g k).comp (continuous_const.prodMk continuous_id)).measurable
    refine (setLIntegral_mono' measurableSet_Icc fun t _ => hpt_t t).trans ?_
    have hconj_t : Real.HolderConjugate (5 / 2 : ℝ) (5 / 3 : ℝ) := by
      rw [Real.holderConjugate_iff]; norm_num
    have hvt_c : Continuous (fun p : ℝ × R3 => vTildeFn g k (p.1 - t₀) p.2) :=
      (vTildeFn_continuous g k).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    have hmA : AEMeasurable (fun t : ℝ => (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10)) ^ (2 / 5 : ℝ))
        (volume.restrict (Icc (-l) l)) :=
      ((Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp (hvt_c.norm.pow 10).measurable)).pow_const _).aemeasurable
    have hmB : AEMeasurable (fun t : ℝ => ((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (4 : ℝ))
        (volume.restrict (Icc (-l) l)) :=
      (((Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp (hvt_c.norm.measurable.pow_const _))).pow_const _).pow_const _).aemeasurable
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (-l) l)) hconj_t hmA hmB).trans ?_
    have hsimpA : ∀ t : ℝ, ((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10)) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) =
        ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10) := fun t => by
      rw [← ENNReal.rpow_mul]; norm_num
    have hsimpB : ∀ t : ℝ, (((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (4 : ℝ)) ^ (5 / 3 : ℝ) =
        ((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ) := fun t => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hsimpA, hsimpB]
    have hpartA : (∫⁻ t in Icc (-l) l, ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10)) ^ (1 / (5 / 2 : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 8) * ENNReal.ofReal (A10 ^ (2 / 5 : ℝ)) := by
      have h1 : ∫⁻ t in Icc (-l) l, ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 10) ≤
          ENNReal.ofReal ((2 : ℝ) ^ 20 * A10) := by
        refine (setLIntegral_mono' measurableSet_Icc fun t _ => vTildeFn_L10 g k (t - t₀)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_of_nonneg_left hv_L10_le (by positivity)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / (5 / 2 : ℝ))
      refine h2.trans_eq ?_
      rw [show (1 / (5 / 2 : ℝ)) = 2 / 5 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) hA10_nn,
        ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpartB : (∫⁻ t in Icc (-l) l,
        ((∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ)) ^ (1 / (5 / 3 : ℝ)) ≤
        ENNReal.ofReal (C_str ^ 4) * (ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2)) ^ (2 : ℝ) := by
      have hae_eq : ∀ t : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ (5 / 2 : ℝ)) =
          ∫⁻ y : R3, ENNReal.ofReal (‖(p0 (t - t₀) (gTilde_L2 k) : R3 → ℂ) y‖ ^ (5 / 2 : ℝ)) := fun t => by
        refine lintegral_congr_ae ?_
        filter_upwards [hp0_fourier (t - t₀) _ (hgTilde_mem1 k) (hgTilde_mem2 k)] with y hy
        rw [hy]; rfl
      simp_rw [hae_eq]
      have hshift : ∫⁻ t in Icc (-l) l,
          ((∫⁻ y : R3, ENNReal.ofReal (‖(p0 (t - t₀) (gTilde_L2 k) : R3 → ℂ) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ) ≤
          ∫⁻ s in Icc (-(2 * l)) (2 * l),
            ((∫⁻ y : R3, ENNReal.ofReal (‖(p0 s (gTilde_L2 k) : R3 → ℂ) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ) := by
        let G : ℝ → ℝ≥0∞ := fun s =>
          ((∫⁻ y : R3, ENNReal.ofReal (‖(p0 s (gTilde_L2 k) : R3 → ℂ) y‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ)
        have h1 : ∫⁻ t in Icc (-l) l, G (t - t₀) = ∫⁻ s in Icc (-l - t₀) (l - t₀), G s := by
          have hpre : (fun t : ℝ => t - t₀) ⁻¹' (Icc (-l - t₀) (l - t₀)) = Icc (-l) l := by
            ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
          have hmp := measurePreserving_sub_right (volume : Measure ℝ) t₀
          rw [← hpre]
          exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight t₀) G (Icc (-l - t₀) (l - t₀))
        rw [h1]
        exact lintegral_mono_set (Icc_subset_Icc (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.1, ht₀.2]))
      have hpow_str := ENNReal.rpow_le_rpow (hstr (2 * l) (by positivity) (gTilde_L2 k)) (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpow_str
      have h320 : (3 / 20 : ℝ) * 4 = 1 / (5 / 3 : ℝ) := by norm_num
      rw [h320] at hpow_str
      refine (ENNReal.rpow_le_rpow hshift (by norm_num : (0 : ℝ) ≤ 1 / (5 / 3 : ℝ))).trans (hpow_str.trans_eq ?_)
      have hc4 : (ENNReal.ofReal C_str) ^ (4 : ℝ) = ENNReal.ofReal (C_str ^ 4) := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hCstr_pos.le]
      have hn4 : (ENNReal.ofReal ‖gTilde_L2 k‖) ^ (4 : ℝ) = (ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2)) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
        norm_num
      rw [hc4, hn4]
    refine (mul_le_mul hpartA hpartB (by positivity) (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  -- Step 4: Plancherel kinetic bound on ∑ 2^{2k} ‖gTilde_L2 k‖^2
  have hL2_sq_eq : ∀ k : ℤ, ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2) =
      ∫⁻ ξ : R3, ENNReal.ofReal ((mTilde k ξ) ^ 2 * ‖Fg ξ‖ ^ 2) := fun k => by
    have hiso : ‖gTilde_L2 k‖ = ‖(hgTilde_mem2 k).toLp (fun ξ => ((mTilde k ξ : ℝ) : ℂ) * Fg ξ)‖ :=
      (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
    rw [hiso, Lp.norm_def]
    have heLp : eLpNorm (((hgTilde_mem2 k).toLp (fun ξ => ((mTilde k ξ : ℝ) : ℂ) * Fg ξ) : L2R3) : R3 → ℂ) 2 volume =
        (∫⁻ ξ : R3, ENNReal.ofReal ((mTilde k ξ) ^ 2 * ‖Fg ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae (hgTilde_mem2 k).coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1; refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mTilde_nonneg k ξ), mul_pow]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), heLp,
      ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  have hkin_g : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖Fg ξ‖ ^ 2 ≤ 3 * E₀ / π ^ 2 := by
    have hpk := OMA.R_NLSCritical_NLS_apriori_R2.plancherel_kinetic_schwartz g
    simp_rw [hFg_eq] at hpk
    have hg_eq_sub : (g : R3 → ℂ) = (f₁ : R3 → ℂ) - (f₂ : R3 → ℂ) := by
      ext y; exact (hfg y).symm
    have hkin_le : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (g : R3 → ℂ) y (single j 1)‖ ^ 2 ≤ 12 * E₀ := by
      have hfd_sub : ∀ (j : Fin 3) (y : R3),
          fderiv ℝ (g : R3 → ℂ) y (single j 1) =
            fderiv ℝ (f₁ : R3 → ℂ) y (single j 1) - fderiv ℝ (f₂ : R3 → ℂ) y (single j 1) := fun j y => by
        rw [hg_eq_sub]
        have hd1 : DifferentiableAt ℝ (f₁ : R3 → ℂ) y := (f₁.smooth 1).differentiable (by norm_num) y
        have hd2 : DifferentiableAt ℝ (f₂ : R3 → ℂ) y := (f₂.smooth 1).differentiable (by norm_num) y
        rw [fderiv_sub hd1 hd2]; rfl
      have hint_j : ∀ (ψ : SchwartzMap R3 ℂ) (j : Fin 3),
          Integrable (fun y : R3 => ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2) volume := fun ψ j => by
        let dψ : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)
        exact (dψ.memLp 2 volume).norm.integrable_sq
      have hsum_step : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (g : R3 → ℂ) y (single j 1)‖ ^ 2 ≤
          2 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f₁ : R3 → ℂ) y (single j 1)‖ ^ 2) +
          2 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f₂ : R3 → ℂ) y (single j 1)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hint_j f₁ j).const_mul 2) ((hint_j f₂ j).const_mul 2)]
        refine integral_mono (hint_j g j) (((hint_j f₁ j).const_mul 2).add ((hint_j f₂ j).const_mul 2)) fun y => ?_
        rw [hfd_sub j y]
        have htri : ‖fderiv ℝ (f₁ : R3 → ℂ) y (single j 1) - fderiv ℝ (f₂ : R3 → ℂ) y (single j 1)‖ ≤
            ‖fderiv ℝ (f₁ : R3 → ℂ) y (single j 1)‖ + ‖fderiv ℝ (f₂ : R3 → ℂ) y (single j 1)‖ := norm_sub_le _ _
        nlinarith [sq_nonneg (‖fderiv ℝ (f₁ : R3 → ℂ) y (single j 1)‖ - ‖fderiv ℝ (f₂ : R3 → ℂ) y (single j 1)‖),
          norm_nonneg (fderiv ℝ (f₁ : R3 → ℂ) y (single j 1) - fderiv ℝ (f₂ : R3 → ℂ) y (single j 1))]
      have he_kin : ∀ ψ : SchwartzMap R3 ℂ,
          (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2 ≤ NLSCritical.energy ψ := fun ψ => by
        unfold NLSCritical.energy
        have hsum_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2) volume :=
          (integrable_finsetSum _ fun j _ => hint_j ψ j).const_mul _
        have h6_int : Integrable (fun y : R3 => (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) volume := by
          obtain ⟨Bψ, hBψ⟩ := ψ.decay' 0 0
          have hBψ_nn : 0 ≤ Bψ := le_trans (norm_nonneg _) (by simpa [norm_iteratedFDeriv_zero] using hBψ 0)
          refine (((ψ.memLp 2 volume).norm.integrable_sq.const_mul (Bψ ^ 4)).const_mul (1 / 6 : ℝ)).mono'
            ((ψ.continuous.norm.pow 6).const_mul _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have hy : ‖(ψ : R3 → ℂ) y‖ ≤ Bψ := by
            have := hBψ y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
          have hy4 : ‖(ψ : R3 → ℂ) y‖ ^ 4 ≤ Bψ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hy 4
          have : ‖(ψ : R3 → ℂ) y‖ ^ 6 = ‖(ψ : R3 → ℂ) y‖ ^ 4 * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by ring
          nlinarith [sq_nonneg ‖(ψ : R3 → ℂ) y‖]
        rw [← integral_finsetSum _ fun j _ => hint_j ψ j, ← integral_const_mul]
        refine integral_mono hsum_int (hsum_int.add h6_int) fun y => ?_
        linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 by positivity]
      linarith [he_kin f₁, he_kin f₂]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
    linarith
  have hsum_k2 : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2) ≤
      ENNReal.ofReal (90 * E₀) := by
    simp_rw [hL2_sq_eq]
    have hpull : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
        ∫⁻ ξ : R3, ENNReal.ofReal ((mTilde k ξ) ^ 2 * ‖Fg ξ‖ ^ 2) =
        ∫⁻ ξ : R3, ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2) * ENNReal.ofReal (‖Fg ξ‖ ^ 2) := fun k => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ => ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp_rw [hpull]
    have hm_t : ∀ k : ℤ, AEMeasurable (fun ξ : R3 =>
        ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2) * ENNReal.ofReal (‖Fg ξ‖ ^ 2)) volume := fun k =>
      ((ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul ((mTilde_continuous k).pow 2).measurable)).mul
        (ENNReal.continuous_ofReal.measurable.comp (Fg.continuous.norm.pow 2).measurable)).aemeasurable
    rw [← lintegral_tsum hm_t]
    have hpt_xi : ∀ ξ : R3,
        ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (mTilde k ξ) ^ 2) * ENNReal.ofReal (‖Fg ξ‖ ^ 2) ≤
          ENNReal.ofReal (30 * π ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2 * ‖Fg ξ‖ ^ 2) := fun ξ => by
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_of_nonneg_right (tsum_mTilde_sq_le ξ) (by positivity)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (lintegral_mono hpt_xi).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_xi : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖Fg ξ‖ ^ 2) volume := by
      obtain ⟨B, hB⟩ := Fg.decay' 0 0
      have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (by simpa [norm_iteratedFDeriv_zero] using hB 0)
      refine ((Fg.integrable_pow_mul volume 2).const_mul B).mono'
        (((continuous_norm.pow 2).mul (Fg.continuous.norm.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hb : ‖(Fg : R3 → ℂ) ξ‖ ≤ B := by
        have := hB ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
      calc ‖ξ‖ ^ 2 * ‖Fg ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖Fg ξ‖) * ‖Fg ξ‖ := by ring
        _ ≤ (‖ξ‖ ^ 2 * ‖Fg ξ‖) * B := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = B * (‖ξ‖ ^ 2 * ‖Fg ξ‖) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_xi (Eventually.of_forall fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hkin_g (by positivity : (0 : ℝ) ≤ 30 * π ^ 2)
    have hsimp : 30 * π ^ 2 * (3 * E₀ / π ^ 2) = 90 * E₀ := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Step 5: Final assembly
  refine hB8_step1.trans ?_
  have hsum_le : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) *
        ∫⁻ t in Icc (-l) l, (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 8 * C_str ^ 4) * ENNReal.ofReal (A10 ^ (2 / 5 : ℝ)) *
        (ENNReal.ofReal (90 * E₀)) ^ (2 : ℝ) := by
    have hterm : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) *
        ∫⁻ t in Icc (-l) l, (∫⁻ y : R3, ENNReal.ofReal (‖vTildeFn g k (t - t₀) y‖ ^ 4)) ^ (2 : ℝ) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ 8 * C_str ^ 4) * ENNReal.ofReal (A10 ^ (2 / 5 : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖gTilde_L2 k‖ ^ 2)) ^ (2 : ℝ) := fun k => by
      refine (mul_le_mul_of_nonneg_left (hk_bound k) (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have h24 : (ENNReal.ofReal ((2 : ℝ) ^ (2 * k))) ^ (2 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (4 * k)) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
          ← zpow_natCast, ← zpow_mul]
        congr 2; ring
      rw [h24]; ring
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact (tsum_sq_le_sq_tsum _).trans (ENNReal.rpow_le_rpow hsum_k2 (by norm_num))
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C_u]; ring

end NLSCriticalH2Part2





namespace NLSCriticalH2Part1

open MeasureTheory Filter Set Real Complex FourierTransform EuclideanSpace Function
open scoped Topology ENNReal NNReal ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

noncomputable def p3 (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  (∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) ^ (1 / r)

lemma p3_congr_ae {r : ℝ} {v : L2R3} {g : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] g) :
    p3 r v = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ r)) ^ (1 / r) := by
  unfold p3; congr 1
  exact lintegral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

lemma p3_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (v : L2R3) :
    p3 r (c • v) = ENNReal.ofReal ‖c‖ * p3 r v := by
  rw [p3_congr_ae (Lp.coeFn_smul c v)]
  have h1 : ∀ x : R3, ENNReal.ofReal (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
      ENNReal.ofReal (‖c‖ ^ r) * ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
  rfl

lemma p3_add_le {r : ℝ} (hr : 1 ≤ r) (v₁ v₂ : L2R3) :
    p3 r (v₁ + v₂) ≤ p3 r v₁ + p3 r v₂ := by
  have hr_pos : 0 < r := by linarith
  have h1 : p3 r (v₁ + v₂) ≤
      (∫⁻ x : R3, (ENNReal.ofReal ‖(v₁ : R3 → ℂ) x‖ + ENNReal.ofReal ‖(v₂ : R3 → ℂ) x‖) ^ r) ^ (1 / r) := by
    rw [p3_congr_ae (Lp.coeFn_add v₁ v₂)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
  have h2 := ENNReal.lintegral_Lp_add_le
    ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
  have hrew : ∀ v : L2R3, (∫⁻ x : R3, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = p3 r v := fun v => by
    unfold p3; congr 1
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le
  rw [hrew v₁, hrew v₂] at h2
  exact h1.trans h2

lemma p3_pow_lsc {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    ∫⁻ x : R3, ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r) ≤
      atTop.liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v n : R3 → ℂ) x‖ ^ r)) := by
  by_cases htop : atTop.liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v n : R3 → ℂ) x‖ ^ r)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v n : R3 → ℂ) x‖ ^ r))
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.comp hφ_atTop
  have hmeas : TendstoInMeasure volume (fun n => ((v (φ n) : L2R3) : R3 → ℂ)) atTop ((w : R3 → ℂ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hvφ
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : ∫⁻ x : R3, ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r) ≤
      atTop.liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
    have hpt : (fun x : R3 => ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r)) =ᵐ[volume]
        fun x => atTop.liminf (fun n => ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
      filter_upwards [hψ_ae] with x hx
      have hc : Continuous (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hr.le)
      exact ((hc.tendsto _).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    exact lintegral_liminf_le' fun n =>
      (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
  have hsub_lim : atTop.liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) =
      atTop.liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v n : R3 → ℂ) x‖ ^ r)) :=
    (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
  rwa [hsub_lim] at hfatou

lemma p3_lsc {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    p3 r w ≤ atTop.liminf (fun n => p3 r (v n)) := by
  have hmono := ENNReal.rpow_le_rpow (p3_pow_lsc hr hlim) (by positivity : 0 ≤ 1 / r)
  refine hmono.trans_eq ?_
  exact Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (1 / r))
    (fun _ _ hab => ENNReal.rpow_le_rpow hab (by positivity))
    (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖(v n : R3 → ℂ) x‖ ^ r))
    ENNReal.continuous_rpow_const.continuousAt

lemma p3_measurable {r : ℝ} (hr : 0 < r) {X : Type*} [MeasurableSpace X]
    {f : X → L2R3} (hf : StronglyMeasurable f) :
    Measurable (fun x => p3 r (f x)) := by
  let _ : MeasurableSpace L2R3 := borel L2R3
  have _ : BorelSpace L2R3 := ⟨rfl⟩
  have hcl : ∀ c : ℝ≥0∞, IsClosed {v : L2R3 | ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) ≤ c} := fun c => by
    rw [← isSeqClosed_iff_isClosed]
    intro v w hv hlim
    exact (p3_pow_lsc hr hlim).trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently)
  have hm_pow : Measurable (fun v : L2R3 => ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) := by
    refine measurable_of_Ioi fun c => ?_
    have hopen : IsOpen ((fun v : L2R3 => ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) ⁻¹' Ioi c) := by
      have heq : (fun v : L2R3 => ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) ⁻¹' Ioi c =
          {v : L2R3 | ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) ≤ c}ᶜ := by
        ext v; simp [Set.mem_Ioi, not_le]
      rw [heq]
      exact (hcl c).isOpen_compl
    exact hopen.measurableSet
  exact (hm_pow.pow_const (1 / r)).comp hf.measurable

noncomputable def kin (f : R3 → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2

noncomputable def Res (u : ℝ → R3 → ℂ) (t : ℝ) (z : R3) : ℂ :=
  Complex.I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z

noncomputable def L10 (a b : ℝ) (f : ℝ → R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖f t y‖ ^ 10)

noncomputable def B8s (f : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)

noncomputable def B8 (a b : ℝ) (f : ℝ → R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, B8s (f t)

noncomputable def Eres (a b : ℝ) (u : ℝ → R3 → ℂ) : ℝ≥0∞ :=
  (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3,
    ENNReal.ofReal (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)

lemma lintegral_Icc_split {G : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ t in Icc a c, G t = (∫⁻ t in Icc a b, G t) + ∫⁻ t in Icc b c, G t := by
  have hun : Icc a c = Icc a b ∪ Ioc b c := (Icc_union_Ioc_eq_Icc hab hbc).symm
  have hdisj : Disjoint (Icc a b) (Ioc b c) := Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  rw [hun, lintegral_union measurableSet_Ioc hdisj, Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma lintegral_Icc_self_zero (G : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Icc a a, G t = 0 := by
  rw [Set.Icc_self, Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]

lemma continuousOn_lintegral_toReal {G : ℝ → ℝ≥0∞} (hG : Measurable G) {a b : ℝ}
    (_hab : a ≤ b) (hfin : ∫⁻ t in Icc a b, G t ≠ ⊤) :
    ContinuousOn (fun t => (∫⁻ r in Icc a t, G r).toReal) (Icc a b) := by
  let f : ℝ → ℝ := (Icc a b).indicator (fun r => (G r).toReal)
  have hf_int : Integrable f volume := by
    refine ⟨(hG.ennreal_toReal.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => by
      dsimp only [f]; by_cases h : r ∈ Icc a b <;> simp [h, ENNReal.toReal_nonneg])]
    have hle : ∫⁻ r, ENNReal.ofReal (f r) ≤ ∫⁻ r in Icc a b, G r := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun r => ?_
      dsimp only [f]
      by_cases h : r ∈ Icc a b
      · simp [h, ENNReal.ofReal_toReal_le]
      · simp [h]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin)
  have hcont : Continuous (fun t => ∫ r in a..t, f r) :=
    intervalIntegral.continuous_primitive (fun x y => hf_int.intervalIntegrable) a
  have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc a b)), G r ≠ ⊤ :=
    ae_lt_top hG hfin |>.mono fun _ hr => hr.ne
  refine hcont.continuousOn.congr fun t ht => ?_
  dsimp only; symm
  rw [intervalIntegral.integral_of_le ht.1]
  have hsub : Ioc a t ⊆ Icc a b := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have h1 : ∫ r in Ioc a t, f r = ∫ r in Ioc a t, (G r).toReal :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => Set.indicator_of_mem (hsub hr) _
  rw [h1]
  have hf_sub : IntegrableOn (fun r => (G r).toReal) (Ioc a t) volume :=
    (hf_int.integrableOn.mono_set hsub).congr_fun (fun r hr => Set.indicator_of_mem (hsub hr) _) measurableSet_Ioc
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf_sub.aestronglyMeasurable]
  congr 1
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine lintegral_congr_ae ?_
  have hae_sub : ∀ᵐ r ∂(volume.restrict (Ioc a t)), G r ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_lt
  exact hae_sub.mono fun r hr => ENNReal.ofReal_toReal hr

lemma chop_Icc_lintegral {G : ℝ → ℝ≥0∞} (hG : Measurable G) {η : ℝ} (hη : 0 < η) :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∫⁻ r in Icc a b, G r ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) →
      ∃ t : Fin (n + 2) → ℝ,
        t 0 = a ∧ t ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = b ∧
        (∀ k : Fin (n + 1), t k.castSucc ≤ t k.succ) ∧
        (∀ k : Fin (n + 1), ∫⁻ r in Icc (t k.castSucc) (t k.succ), G r ≤ ENNReal.ofReal η) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hle
    refine ⟨Fin.cons a (fun _ => b), rfl, rfl, fun k => ?_, fun k => ?_⟩
    · fin_cases k; exact hab
    · fin_cases k; simpa using hle
  | succ m ih =>
    intro a b hab hle
    by_cases hsmall : ∫⁻ r in Icc a b, G r ≤ ENNReal.ofReal η
    · refine ⟨Fin.cons a (fun _ => b), rfl, rfl, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun _ => le_rfl) k
        exact hab
      · refine Fin.cases ?_ (fun _ => by simp) k
        exact hsmall
    · have hgt : ENNReal.ofReal η < ∫⁻ r in Icc a b, G r := lt_of_not_ge hsmall
      have hfin : ∫⁻ r in Icc a b, G r ≠ ⊤ :=
        (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
      let F : ℝ → ℝ := fun t => (∫⁻ r in Icc a t, G r).toReal
      have hF_cont : ContinuousOn F (Icc a b) := continuousOn_lintegral_toReal hG hab hfin
      have hFa : F a = 0 := by simp [F]
      have hFb : η < F b := by
        have hlt := ENNReal.toReal_strict_mono hfin hgt
        rwa [ENNReal.toReal_ofReal hη.le] at hlt
      have hmem : η ∈ Icc (F a) (F b) := ⟨by linarith, hFb.le⟩
      obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc hab hF_cont hmem
      have hac_fin : ∫⁻ r in Icc a c, G r ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right hc.2)) (lt_top_iff_ne_top.mpr hfin)).ne
      have hac_eq : ∫⁻ r in Icc a c, G r = ENNReal.ofReal η := by
        rw [← hFc, ENNReal.ofReal_toReal hac_fin]
      have hcb_le : ∫⁻ r in Icc c b, G r ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
        have hsp := lintegral_Icc_split (G := G) hc.1 hc.2
        rw [hac_eq] at hsp
        have hsum : ENNReal.ofReal η + ∫⁻ r in Icc c b, G r ≤
            ENNReal.ofReal η + ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
          rw [← hsp, ← ENNReal.ofReal_add hη.le (by positivity)]
          refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
          push_cast; ring_nf; exact le_rfl
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
      obtain ⟨t', ht'0, ht'last, ht'mono, ht'int⟩ := ih c b hc.2 hcb_le
      refine ⟨Fin.cons a t', rfl, ht'last, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun j => by simpa using ht'mono j) k
        simpa [ht'0] using hc.1
      · refine Fin.cases ?_ (fun j => by simpa using ht'int j) k
        simp [ht'0, hac_eq]

/-- MVT bound for `hpoinc`: `‖f (y + h) - f y‖ ≤ ‖h‖ * ∫ θ in Icc 0 1, ∑ j, ‖∂_j f (y + θ • h)‖`. -/
lemma mvt_grad_lintegral {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (h y : R3) :
    ENNReal.ofReal ‖f (y + h) - f y‖ ≤
      ENNReal.ofReal ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1,
        ∑ j : Fin 3, ENNReal.ofReal ‖fderiv ℝ f (y + θ • h) (single j 1)‖ := by
  let φ : ℝ → ℂ := fun θ => f (y + θ • h)
  let φ' : ℝ → ℂ := fun θ => fderiv ℝ f (y + θ • h) h
  have hder : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ => by
    have hline : HasDerivAt (fun t : ℝ => y + t • h) h θ := by
      simpa using (hasDerivAt_id θ).smul_const h |>.const_add y
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt θ hline
  have hcont' : Continuous φ' := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    exact (hfd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : f (y + h) - f y = ∫ θ in (0 : ℝ)..1, φ' θ := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) (hcont'.intervalIntegrable 0 1)
    simpa [φ] using this.symm
  have hpt : ∀ θ : ℝ, ‖φ' θ‖ ≤ ‖h‖ * ∑ j : Fin 3, ‖fderiv ℝ f (y + θ • h) (single j 1)‖ := fun θ => by
    dsimp only [φ']
    have hdecomp : h = ∑ j : Fin 3, (h j) • single j (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hmap : fderiv ℝ f (y + θ • h) h = ∑ j : Fin 3, (h j) • fderiv ℝ f (y + θ • h) (single j 1) := by
      have h1 : fderiv ℝ f (y + θ • h) h = fderiv ℝ f (y + θ • h) (∑ j : Fin 3, (h j) • single j 1) :=
        congrArg (fderiv ℝ f (y + θ • h)) hdecomp
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [hmap]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hj : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) h j
    exact mul_le_mul_of_nonneg_right hj (norm_nonneg _)
  have hnorm_le : ‖f (y + h) - f y‖ ≤ ‖h‖ * ∫ θ in (0 : ℝ)..1, ∑ j : Fin 3, ‖fderiv ℝ f (y + θ • h) (single j 1)‖ := by
    rw [hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hcont_rhs : Continuous (fun θ : ℝ => ∑ j : Fin 3, ‖fderiv ℝ f (y + θ • h) (single j 1)‖) :=
      continuous_finsetSum _ fun j _ =>
        (((hf.continuous_fderiv (by norm_num)).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).norm
    exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont'.norm.intervalIntegrable 0 1) ((hcont_rhs.const_mul ‖h‖).intervalIntegrable 0 1) fun θ _ => hpt θ
  refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  gcongr
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont_rhs : Continuous (fun θ : ℝ => ∑ j : Fin 3, ‖fderiv ℝ f (y + θ • h) (single j 1)‖) :=
    continuous_finsetSum _ fun j _ =>
      (((hf.continuous_fderiv (by norm_num)).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).norm
  have hint : IntegrableOn (fun θ : ℝ => ∑ j : Fin 3, ‖fderiv ℝ f (y + θ • h) (single j 1)‖) (Ioc 0 1) volume :=
    hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine (lintegral_congr fun θ => ?_).le
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]

/-- Difference quotient of `Res u0` bounded in `L^{10/7}` by `∂_j (Res u0)` via FTC + Jensen. -/
lemma diff_quot_L107_le {a b h : ℝ} (hh : 0 < h) (j : Fin 3) {g : ℝ → R3 → ℂ}
    (hg : ContDiff ℝ 1 (uncurry g)) :
    ∫⁻ t in Icc a b, ∫⁻ y : R3,
        ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (g t (y + h • single j 1) - g t y)‖ ^ (10 / 7 : ℝ)) ≤
      ∫⁻ t in Icc a b, ∫⁻ y : R3,
        ENNReal.ofReal (‖fderiv ℝ (g t) y (single j 1)‖ ^ (10 / 7 : ℝ)) := by
  have hpt : ∀ (t : ℝ) (y : R3),
      ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (g t (y + h • single j 1) - g t y)‖ ^ (10 / 7 : ℝ)) ≤
        ∫⁻ θ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ ^ (10 / 7 : ℝ)) := by
    intro t y
    have hgt : ContDiff ℝ 1 (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
    let φ : ℝ → ℂ := fun θ => g t (y + (θ * h) • single j 1)
    let φ' : ℝ → ℂ := fun θ => (h : ℂ) * fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)
    have hder : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ => by
      have hline : HasDerivAt (fun r : ℝ => y + (r * h) • single j 1) (h • single j 1) θ := by
        have h1 : HasDerivAt (fun r : ℝ => r * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
        simpa using (h1.smul_const (single j (1 : ℝ))).const_add y
      have h2 := ((hgt.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt θ hline
      have hsmul : fderiv ℝ (g t) (y + (θ * h) • single j 1) (h • single j 1) = φ' θ := by
        dsimp only [φ']; rw [map_smul, Complex.real_smul]
      rw [hsmul] at h2
      exact h2
    have hcont' : Continuous φ' :=
      continuous_const.mul (((hgt.continuous_fderiv (by norm_num)).comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply continuous_const)
    have hftc : ((h⁻¹ : ℝ) : ℂ) * (g t (y + h • single j 1) - g t y) =
        ∫ θ in (0 : ℝ)..1, fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1) := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) (hcont'.intervalIntegrable 0 1)
      have hval : φ 1 - φ 0 = g t (y + h • single j 1) - g t y := by simp [φ]
      rw [hval] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [φ']
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh.ne', Complex.ofReal_one, one_mul]
    have hnorm : ENNReal.ofReal ‖((h⁻¹ : ℝ) : ℂ) * (g t (y + h • single j 1) - g t y)‖ ≤
        ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ := by
      rw [hftc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h1 : ENNReal.ofReal ‖∫ θ in Ioc (0 : ℝ) 1, fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ ≤
          ∫⁻ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ₑ := by
        rw [ofReal_norm]; exact enorm_integral_le_lintegral_enorm _
      refine h1.trans_eq (lintegral_congr fun θ => ?_)
      rw [← ofReal_norm]
    have hconj : Real.HolderConjugate (10 / 7 : ℝ) (10 / 3 : ℝ) := by
      rw [Real.holderConjugate_iff]; norm_num
    have hm1 : AEMeasurable (fun θ : ℝ => ENNReal.ofReal ‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖)
        (volume.restrict (Ioc 0 1)) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (((hgt.continuous_fderiv (by norm_num)).comp
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply continuous_const).norm.measurable).aemeasurable
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 1)) hconj hm1 aemeasurable_const (g := fun _ => (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one] at hhol
    have hpow := ENNReal.rpow_le_rpow (hnorm.trans hhol) (by norm_num : (0 : ℝ) ≤ 10 / 7)
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← ENNReal.rpow_mul,
      show (1 / (10 / 7 : ℝ)) * (10 / 7 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
    refine hpow.trans_eq (lintegral_congr fun θ => ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
  refine (lintegral_mono (hpt t)).trans ?_
  have hgt : ContDiff ℝ 1 (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hm_prod : AEMeasurable (Function.uncurry fun (y : R3) (θ : ℝ) =>
      ENNReal.ofReal (‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ ^ (10 / 7 : ℝ)))
      (volume.prod (volume.restrict (Ioc 0 1))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((((hgt.continuous_fderiv (by norm_num)).comp
        (continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const))).clm_apply continuous_const).norm.measurable.pow_const _)).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  have hshift : ∀ θ : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (g t) (y + (θ * h) • single j 1) (single j 1)‖ ^ (10 / 7 : ℝ)) =
      ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (g t) y (single j 1)‖ ^ (10 / 7 : ℝ)) := fun θ =>
    lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖fderiv ℝ (g t) y (single j 1)‖ ^ (10 / 7 : ℝ))) ((θ * h) • single j 1)
  simp_rw [hshift]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Interpolation `L^{10/3}` from `L^2` and `L^6`: `∫⁻ ‖f‖^{10/3} ≤ (∫⁻ ‖f‖^2)^{2/3} * (∫⁻ ‖f‖^6)^{1/3}`. -/
lemma holder_L103_L2_L6 {f : R3 → ℂ} (hf : Measurable f) :
    ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ (10 / 3 : ℝ)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 2)) ^ (2 / 3 : ℝ) *
        (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 3 : ℝ) := by
  have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hsplit : ∀ x : R3, ENNReal.ofReal (‖f x‖ ^ (10 / 3 : ℝ)) =
      ENNReal.ofReal (‖f x‖ ^ (4 / 3 : ℝ)) * ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast ‖f x‖ 2]
    by_cases h0 : ‖f x‖ = 0
    · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; norm_num
  simp_rw [hsplit]
  have hm1 : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ (4 / 3 : ℝ))) volume :=
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hf).pow_const _)).aemeasurable
  have hm2 : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 2)) volume :=
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hf).pow_const 2)).aemeasurable
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1 hm2).trans_eq ?_
  have h1 : ∀ x : R3, (ENNReal.ofReal (‖f x‖ ^ (4 / 3 : ℝ))) ^ (3 / 2 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h2 : ∀ x : R3, (ENNReal.ofReal (‖f x‖ ^ 2)) ^ (3 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 6) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast ‖f x‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [h1, h2]
  congr 1; norm_num

/-- Nonlinear difference-quotient bound in `L^{10/7}` via `p182` and Holder `(7/10 = 4/10 + 3/10)`. -/
lemma nonlin_diff_quot_L107_le {a b h : ℝ} (hh : 0 < h) (j : Fin 3) {u : ℝ → R3 → ℂ}
    (hu_m : Measurable (uncurry u))
    (hp182 : ∀ z w : ℂ, ‖(‖z‖ ^ 4 : ℂ) * z - (‖w‖ ^ 4 : ℂ) * w‖ ≤ 5 * (‖z‖ ^ 4 + ‖w‖ ^ 4) * ‖z - w‖) :
    (∫⁻ t in Icc a b, ∫⁻ y : R3,
        ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (((‖u t (y + h • single j 1)‖ ^ 4 : ℝ) : ℂ) * u t (y + h • single j 1) -
          ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y)‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) ≤
      ENNReal.ofReal 20 * (L10 a b u) ^ (2 / 5 : ℝ) *
        (∫⁻ t in Icc a b, ∫⁻ y : R3,
          ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (u t (y + h • single j 1) - u t y)‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) := by
  set d : R3 := h • single j (1 : ℝ)
  let V : ℝ → R3 → ℂ := fun t y => ((h⁻¹ : ℝ) : ℂ) * (u t (y + d) - u t y)
  have hpt : ∀ (t : ℝ) (y : R3),
      ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (((‖u t (y + d)‖ ^ 4 : ℝ) : ℂ) * u t (y + d) -
          ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y)‖ ^ (10 / 7 : ℝ)) ≤
        ENNReal.ofReal (5 ^ (10 / 7 : ℝ)) *
          ((ENNReal.ofReal (‖u t (y + d)‖ ^ 4) + ENNReal.ofReal (‖u t y‖ ^ 4)) ^ (10 / 7 : ℝ) *
            ENNReal.ofReal (‖V t y‖ ^ (10 / 7 : ℝ))) := fun t y => by
    have hnorm : ‖((h⁻¹ : ℝ) : ℂ) * (((‖u t (y + d)‖ ^ 4 : ℝ) : ℂ) * u t (y + d) -
        ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y)‖ ≤ 5 * (‖u t (y + d)‖ ^ 4 + ‖u t y‖ ^ 4) * ‖V t y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      have h182 := hp182 (u t (y + d)) (u t y)
      have hcast : ((‖u t (y + d)‖ ^ 4 : ℝ) : ℂ) * u t (y + d) - ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y =
          (‖u t (y + d)‖ ^ 4 : ℂ) * u t (y + d) - (‖u t y‖ ^ 4 : ℂ) * u t y := by push_cast; rfl
      rw [hcast]
      have hV : ‖V t y‖ = h⁻¹ * ‖u t (y + d) - u t y‖ := by
        dsimp only [V]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      rw [hV]
      have := mul_le_mul_of_nonneg_left h182 (inv_nonneg.mpr hh.le)
      linarith
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num : (0 : ℝ) ≤ 10 / 7)
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by norm_num) (by positivity)] at hrpow
    refine (ENNReal.ofReal_le_ofReal hrpow).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u t (y + d)‖ ^ 4 + ‖u t y‖ ^ 4) (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc]
  have hsum_rpow : ∀ (x y : ℝ≥0∞), (x + y) ^ (10 / 7 : ℝ) ≤ ENNReal.ofReal (2 ^ (10 / 7 : ℝ)) * (x ^ (10 / 7 : ℝ) + y ^ (10 / 7 : ℝ)) := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have h1 : x + y ≤ ENNReal.ofReal 2 * y := by
        rw [ENNReal.ofReal_ofNat, two_mul]; exact add_le_add hxy le_rfl
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 10 / 7)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left le_add_self (by positivity))
    · have h1 : x + y ≤ ENNReal.ofReal 2 * x := by
        rw [ENNReal.ofReal_ofNat, two_mul]; exact add_le_add le_rfl hyx
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 10 / 7)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left le_self_add (by positivity))
  have hconj : Real.HolderConjugate (7 / 4 : ℝ) (7 / 3 : ℝ) := by
    rw [Real.holderConjugate_iff]; norm_num
  let μI : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
  have hprod_eq : ∀ (F : ℝ × R3 → ℝ≥0∞), Measurable F →
      ∫⁻ t in Icc a b, ∫⁻ y : R3, F (t, y) = ∫⁻ p : ℝ × R3, F p ∂μI := fun F hF =>
    (lintegral_prod F hF.aemeasurable).symm
  have hmV : Measurable (uncurry V) :=
    measurable_const.mul ((hu_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hu_m)
  have hterm_hol : ∀ (W : ℝ → R3 → ℂ), Measurable (uncurry W) →
      ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖W p.1 p.2‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI ≤
        (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖W p.1 p.2‖ ^ 10) ∂μI) ^ (4 / 7 : ℝ) *
          (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 3 : ℝ)) ∂μI) ^ (3 / 7 : ℝ) := by
    intro W hW
    have hmA : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal (‖W p.1 p.2‖ ^ 4) ^ (10 / 7 : ℝ)) μI :=
      ((ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hW).pow_const 4)).pow_const _).aemeasurable
    have hmB : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ))) μI :=
      (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hmV).pow_const _)).aemeasurable
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μI hconj hmA hmB).trans_eq ?_
    have h1 : ∀ p : ℝ × R3, (ENNReal.ofReal (‖W p.1 p.2‖ ^ 4) ^ (10 / 7 : ℝ)) ^ (7 / 4 : ℝ) =
        ENNReal.ofReal (‖W p.1 p.2‖ ^ 10) := fun p => by
      rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖W p.1 p.2‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have h2 : ∀ p : ℝ × R3, (ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ))) ^ (7 / 3 : ℝ) =
        ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 3 : ℝ)) := fun p => by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    simp_rw [h1, h2]
    congr 1 <;> norm_num
  have hu_shift_L10 : ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖u p.1 (p.2 + d)‖ ^ 10) ∂μI = L10 a b u := by
    have hm_sh : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖u p.1 (p.2 + d)‖ ^ 10)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.measurable.comp (hu_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))).pow_const 10)
    rw [← hprod_eq _ hm_sh]
    unfold L10
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖u t y‖ ^ 10)) d
  have hu_L10 : ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖u p.1 p.2‖ ^ 10) ∂μI = L10 a b u := by
    have hm_u : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖u p.1 p.2‖ ^ 10)) :=
      ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hu_m).pow_const 10)
    rw [← hprod_eq _ hm_u]
    rfl
  have hV_L103 : ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 3 : ℝ)) ∂μI =
      ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖V t y‖ ^ (10 / 3 : ℝ)) := by
    have hm_v : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 3 : ℝ))) :=
      ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hmV).pow_const _)
    exact (hprod_eq _ hm_v).symm
  have hLHS_le : ∫⁻ t in Icc a b, ∫⁻ y : R3,
      ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (((‖u t (y + d)‖ ^ 4 : ℝ) : ℂ) * u t (y + d) -
        ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y)‖ ^ (10 / 7 : ℝ)) ≤
      ENNReal.ofReal (20 ^ (10 / 7 : ℝ)) * (L10 a b u) ^ (4 / 7 : ℝ) *
        (∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖V t y‖ ^ (10 / 3 : ℝ))) ^ (3 / 7 : ℝ) := by
    have hstep1 : ∫⁻ t in Icc a b, ∫⁻ y : R3,
        ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (((‖u t (y + d)‖ ^ 4 : ℝ) : ℂ) * u t (y + d) -
          ((‖u t y‖ ^ 4 : ℝ) : ℂ) * u t y)‖ ^ (10 / 7 : ℝ)) ≤
        ∫⁻ t in Icc a b, ∫⁻ y : R3,
          ENNReal.ofReal (5 ^ (10 / 7 : ℝ)) * ENNReal.ofReal (2 ^ (10 / 7 : ℝ)) *
            (ENNReal.ofReal (‖u t (y + d)‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V t y‖ ^ (10 / 7 : ℝ)) +
             ENNReal.ofReal (‖u t y‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V t y‖ ^ (10 / 7 : ℝ))) := by
      refine setLIntegral_mono' measurableSet_Icc fun t _ => lintegral_mono fun y => (hpt t y).trans ?_
      have hsr := hsum_rpow (ENNReal.ofReal (‖u t (y + d)‖ ^ 4)) (ENNReal.ofReal (‖u t y‖ ^ 4))
      have hmul := mul_le_mul_of_nonneg_right hsr (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (‖V t y‖ ^ (10 / 7 : ℝ)))
      refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
      ring
    refine hstep1.trans ?_
    have hm_t1 : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (‖u p.1 (p.2 + d)‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ))) :=
      ((ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.measurable.comp (hu_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))).pow_const 4)).pow_const _).mul
      (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hmV).pow_const _))
    have hm_t2 : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (‖u p.1 p.2‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ))) :=
      ((ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hu_m).pow_const 4)).pow_const _).mul
      (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp hmV).pow_const _))
    have hm_tot : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (5 ^ (10 / 7 : ℝ)) * ENNReal.ofReal (2 ^ (10 / 7 : ℝ)) *
          (ENNReal.ofReal (‖u p.1 (p.2 + d)‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ)) +
           ENNReal.ofReal (‖u p.1 p.2‖ ^ 4) ^ (10 / 7 : ℝ) * ENNReal.ofReal (‖V p.1 p.2‖ ^ (10 / 7 : ℝ)))) :=
      measurable_const.mul (hm_t1.add hm_t2)
    rw [hprod_eq _ hm_tot,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_add_left hm_t1]
    have hb1 := hterm_hol (fun t y => u t (y + d)) (hu_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))
    have hb2 := hterm_hol u hu_m
    rw [hu_shift_L10, hV_L103] at hb1
    rw [hu_L10, hV_L103] at hb2
    refine (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)).trans ?_
    have hc_le : (5 : ℝ) ^ (10 / 7 : ℝ) * (2 : ℝ) ^ (10 / 7 : ℝ) * 2 ≤ (20 : ℝ) ^ (10 / 7 : ℝ) := by
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (10 / 7 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hprod : (5 : ℝ) ^ (10 / 7 : ℝ) * (2 : ℝ) ^ (10 / 7 : ℝ) * (2 : ℝ) ^ (10 / 7 : ℝ) = (20 : ℝ) ^ (10 / 7 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left h2_le (by positivity)
    have hcoeff : ENNReal.ofReal ((5 : ℝ) ^ (10 / 7 : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (10 / 7 : ℝ)) * (2 : ℝ≥0∞) ≤
        ENNReal.ofReal ((20 : ℝ) ^ (10 / 7 : ℝ)) := by
      have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      rw [h2e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hc_le
    set X : ℝ≥0∞ := (L10 a b u) ^ (4 / 7 : ℝ) *
      (∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖V t y‖ ^ (10 / 3 : ℝ))) ^ (3 / 7 : ℝ)
    calc ENNReal.ofReal ((5 : ℝ) ^ (10 / 7 : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (10 / 7 : ℝ)) * (X + X)
        = (ENNReal.ofReal ((5 : ℝ) ^ (10 / 7 : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (10 / 7 : ℝ)) * (2 : ℝ≥0∞)) * X := by
            rw [← two_mul]; ring
      _ ≤ ENNReal.ofReal ((20 : ℝ) ^ (10 / 7 : ℝ)) * X := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ENNReal.ofReal ((20 : ℝ) ^ (10 / 7 : ℝ)) * (L10 a b u) ^ (4 / 7 : ℝ) *
            (∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖V t y‖ ^ (10 / 3 : ℝ))) ^ (3 / 7 : ℝ) := by
            dsimp only [X]; ring
  have hpow := ENNReal.rpow_le_rpow hLHS_le (by norm_num : (0 : ℝ) ≤ 7 / 10)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_mul (by norm_num)] at hpow
  simpa only [show (10 / 7 : ℝ) * (7 / 10 : ℝ) = 1 by norm_num, Real.rpow_one,
    show (4 / 7 : ℝ) * (7 / 10 : ℝ) = 2 / 5 by norm_num,
    show (3 / 7 : ℝ) * (7 / 10 : ℝ) = 3 / 10 by norm_num] using hpow

lemma duhamel_cutoff_inner_tendsto
    (p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3)
    (p2 : SchwartzMap R3 ℂ → ℝ → R3 → ℂ)
    (hp2_ae : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ), (p0 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] p2 ψ τ)
    (hp2_cont : ∀ ψ : SchwartzMap R3 ℂ, Continuous (uncurry (p2 ψ)))
    (hp2_bdd : ∀ ψ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 ψ τ x‖ ≤ B)
    (p7 : ℝ → R3 → ℝ)
    (hp7_cont : ∀ R : ℝ, Continuous (p7 R))
    (hp7_nn : ∀ R x, 0 ≤ p7 R x)
    (hp7_le1 : ∀ R x, p7 R x ≤ 1)
    (hp7_one : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, ‖x‖ ≤ R → p7 R x = 1)
    {a b τ₀ t : ℝ} (hτ₀ : τ₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (F : ℝ → R3 → ℂ) (hF_cont : Continuous (uncurry F))
    (hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤)
    (ψ : SchwartzMap R3 ℂ) :
    Tendsto (fun n : ℕ => ∫ σ in τ₀..t, ∫ x : R3,
        starRingEnd ℂ (p2 ψ (σ - t) x) * (((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x))
      atTop (𝓝 (∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x)) := by
  obtain ⟨Bψ, hBψ_nn, hBψ⟩ := hp2_bdd ψ
  have hp2_L103 : ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ (10 / 3 : ℝ)) < ⊤ := by
    have hpt_σ : ∀ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ (10 / 3 : ℝ)) ≤
        ENNReal.ofReal (Bψ ^ (4 / 3 : ℝ) * ‖ψ.toLp 2 volume‖ ^ 2) := fun σ => by
      have hae := hp2_ae ψ (σ - t)
      have hpt_x : ∀ x : R3, ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ (10 / 3 : ℝ)) ≤
          ENNReal.ofReal (Bψ ^ (4 / 3 : ℝ)) * ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ 2) := fun x => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : ‖p2 ψ (σ - t) x‖ ^ (10 / 3 : ℝ) = ‖p2 ψ (σ - t) x‖ ^ (4 / 3 : ℝ) * ‖p2 ψ (σ - t) x‖ ^ 2 := by
          rw [← Real.rpow_natCast _ 2]
          by_cases h0 : ‖p2 ψ (σ - t) x‖ = 0
          · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hBψ _ _) (by norm_num)) (sq_nonneg _)
      refine (lintegral_mono hpt_x).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hL2_eq : ∫⁻ x : R3, ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ 2) = ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) := by
        have hnorm : ‖p0 (σ - t) (ψ.toLp 2 volume)‖ = ‖ψ.toLp 2 volume‖ := (p0 (σ - t)).norm_map _
        rw [← hnorm, Lp.norm_def]
        have heLp : eLpNorm (p0 (σ - t) (ψ.toLp 2 volume) : R3 → ℂ) 2 volume =
            (∫⁻ x : R3, ENNReal.ofReal (‖p2 ψ (σ - t) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          congr 1; refine lintegral_congr fun x => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          heLp, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
        norm_num
      rw [hL2_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun σ _ => hpt_σ σ) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have hdom_prod : Integrable (fun p : ℝ × R3 => ‖p2 ψ (p.1 - t) p.2‖ * ‖F p.1 p.2‖)
      ((volume.restrict (Icc a b)).prod volume) := by
    have hc_p2 : Continuous (fun p : ℝ × R3 => p2 ψ (p.1 - t) p.2) :=
      (hp2_cont ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    refine ⟨(hc_p2.norm.mul hF_cont.norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    have hconj : Real.HolderConjugate (10 / 3 : ℝ) (10 / 7 : ℝ) := by
      rw [Real.holderConjugate_iff]; norm_num
    have hm1 : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖p2 ψ (p.1 - t) p.2‖)
        ((volume.restrict (Icc a b)).prod volume) :=
      (ENNReal.continuous_ofReal.measurable.comp hc_p2.norm.measurable).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖F p.1 p.2‖)
        ((volume.restrict (Icc a b)).prod volume) :=
      (ENNReal.continuous_ofReal.measurable.comp hF_cont.norm.measurable).aemeasurable
    have hmul_eq : (fun p : ℝ × R3 => ENNReal.ofReal (‖p2 ψ (p.1 - t) p.2‖ * ‖F p.1 p.2‖)) =
        fun p => ENNReal.ofReal ‖p2 ψ (p.1 - t) p.2‖ * ENNReal.ofReal ‖F p.1 p.2‖ := by
      ext p; exact ENNReal.ofReal_mul (norm_nonneg _)
    rw [hmul_eq]
    refine lt_of_le_of_lt (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj hm1 hm2) ?_
    have h1 : ∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖p2 ψ (p.1 - t) p.2‖) ^ (10 / 3 : ℝ) ∂((volume.restrict (Icc a b)).prod volume) < ⊤ := by
      have heq : ∀ p : ℝ × R3, (ENNReal.ofReal ‖p2 ψ (p.1 - t) p.2‖) ^ (10 / 3 : ℝ) =
          ENNReal.ofReal (‖p2 ψ (p.1 - t) p.2‖ ^ (10 / 3 : ℝ)) := fun p =>
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
      simp_rw [heq]
      rw [lintegral_prod (f := fun p : ℝ × R3 => ENNReal.ofReal (‖p2 ψ (p.1 - t) p.2‖ ^ (10 / 3 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hc_p2.norm.measurable.pow_const _)).aemeasurable]
      exact hp2_L103
    have h2 : ∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖F p.1 p.2‖) ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume) < ⊤ := by
      have heq : ∀ p : ℝ × R3, (ENNReal.ofReal ‖F p.1 p.2‖) ^ (10 / 7 : ℝ) =
          ENNReal.ofReal (‖F p.1 p.2‖ ^ (10 / 7 : ℝ)) := fun p =>
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
      simp_rw [heq]
      rw [lintegral_prod (f := fun p : ℝ × R3 => ENNReal.ofReal (‖F p.1 p.2‖ ^ (10 / 7 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hF_cont.norm.measurable.pow_const _)).aemeasurable]
      exact hF_fin
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.ne)
  have hdom_σ : IntegrableOn (fun σ : ℝ => ∫ x : R3, ‖p2 ψ (σ - t) x‖ * ‖F σ x‖) (Icc a b) volume :=
    hdom_prod.integral_prod_left
  have hae_x_int : ∀ᵐ σ ∂(volume.restrict (Icc a b)), Integrable (fun x : R3 => ‖p2 ψ (σ - t) x‖ * ‖F σ x‖) volume :=
    hdom_prod.prod_right_ae
  have hsub_uIoc : uIoc τ₀ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hτ₀ ht)
  have hae_uIoc : ∀ᵐ σ ∂volume, σ ∈ uIoc τ₀ t → Integrable (fun x : R3 => ‖p2 ψ (σ - t) x‖ * ‖F σ x‖) volume :=
    (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset hsub_uIoc hae_x_int)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun σ : ℝ => ∫ x : R3, ‖p2 ψ (σ - t) x‖ * ‖F σ x‖)
    (Eventually.of_forall fun n => by
      have hc_n : Continuous (fun p : ℝ × R3 =>
          starRingEnd ℂ (p2 ψ (p.1 - t) p.2) * (((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2)) :=
        (Complex.continuous_conj.comp ((hp2_cont ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))).mul
          ((Complex.continuous_ofReal.comp ((hp7_cont _).comp continuous_snd)).mul hF_cont)
      exact (hc_n.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
    (Eventually.of_forall fun n => by
      filter_upwards [hae_uIoc] with σ hσ hmem
      have hσ' := hσ hmem
      refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hσ' fun x => ?_)
      · refine hσ'.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Complex.continuous_conj.comp ((hp2_cont ψ).comp ((continuous_const (y := σ - t)).prodMk continuous_id))).mul
            ((Complex.continuous_ofReal.comp (hp7_cont _)).mul (hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id)))).norm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_conj,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 _ _)) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn _ _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 _ _)) (norm_nonneg _))
    ((hdom_σ.mono_set (Set.uIcc_subset_Icc hτ₀ ht)).intervalIntegrable)
    (by
      filter_upwards [hae_uIoc] with σ hσ hmem
      refine tendsto_integral_of_dominated_convergence (fun x : R3 => ‖p2 ψ (σ - t) x‖ * ‖F σ x‖)
        (fun n => ((Complex.continuous_conj.comp ((hp2_cont ψ).comp ((continuous_const (y := σ - t)).prodMk continuous_id))).mul
          ((Complex.continuous_ofReal.comp (hp7_cont _)).mul (hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id)))).aestronglyMeasurable)
        (hσ hmem)
        (fun n => Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 _ _)) (norm_nonneg _))
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          dsimp only; rw [hp7_one (by positivity) hle, Complex.ofReal_one, one_mul]))

lemma duhamel_cutoff_Fn_props
    (p7 : ℝ → R3 → ℝ)
    (hp7_cont : ∀ R : ℝ, Continuous (p7 R))
    (hp7_nn : ∀ R x, 0 ≤ p7 R x)
    (hp7_le1 : ∀ R x, p7 R x ≤ 1)
    (hp7_one : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, ‖x‖ ≤ R → p7 R x = 1)
    (hp7_zero : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, 2 * R ≤ ‖x‖ → p7 R x = 0)
    {a b : ℝ} (F : ℝ → R3 → ℂ) (hF_cont : Continuous (uncurry F))
    (hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤) :
    ∃ (FnL2 : ℕ → ℝ → L2R3),
      (∀ (n : ℕ) (σ : ℝ), (FnL2 n σ : R3 → ℂ) =ᵐ[volume] fun x => ((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x) ∧
      (∀ n : ℕ, ContinuousOn (FnL2 n) (Icc a b)) ∧
      (∀ n : ℕ, ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x - F σ x‖ ^ (10 / 7 : ℝ)) =
        ENNReal.ofReal (∫ p : ℝ × R3, ‖((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume))) ∧
      Tendsto (fun n : ℕ => ∫ p : ℝ × R3,
        ‖((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume)) atTop (𝓝 0) := by
  let Fn : ℕ → ℝ → R3 → ℂ := fun n σ x => ((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x
  have hFn_L2 : ∀ (n : ℕ) (σ : ℝ), MemLp (Fn n σ) 2 volume := fun n σ => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hcomp : IsCompact (Metric.closedBall (0 : R3) (2 * R)) := isCompact_closedBall _ _
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
      ((hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id)).continuousOn)
    set B0 : ℝ := max B 0
    have hmeas : AEStronglyMeasurable (Fn n σ) volume :=
      ((Complex.continuous_ofReal.comp (hp7_cont R)).mul (hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hpt : ∀ x : R3, ‖Fn n σ x‖ₑ ^ (2 : ℝ) ≤
        (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => ENNReal.ofReal (B0 ^ 2)) x := fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [Fn]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn R x)]
        have hb : ‖F σ x‖ ≤ B := by
          simpa [Function.comp_apply, Function.uncurry_apply_pair] using hB x hx
        have hle : p7 R x * ‖F σ x‖ ≤ B0 :=
          (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 R x)).trans (hb.trans (le_max_left _ _))
        exact pow_le_pow_left₀ (mul_nonneg (hp7_nn R x) (norm_nonneg _)) hle 2
      · rw [Set.indicator_of_notMem hx]
        have hgt : 2 * R ≤ ‖x‖ := by
          have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          linarith
        dsimp only [Fn]
        rw [hp7_zero hR hgt, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  let FnL2 : ℕ → ℝ → L2R3 := fun n σ => (hFn_L2 n σ).toLp (Fn n σ)
  have hFnL2_cont : ∀ n : ℕ, ContinuousOn (FnL2 n) (Icc a b) := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hF_cont.continuousOn
    set B0 : ℝ := max B 0
    have hball_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => (2 * B0) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    intro σ₀ hσ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ σ : ℝ, ‖FnL2 n σ - FnL2 n σ₀‖ ^ 2 = ∫ x : R3, ‖Fn n σ x - Fn n σ₀ x‖ ^ 2 := fun σ => by
      have hae : ((FnL2 n σ - FnL2 n σ₀ : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => Fn n σ x - Fn n σ₀ x := by
        filter_upwards [Lp.coeFn_sub (FnL2 n σ) (FnL2 n σ₀), (hFn_L2 n σ).coeFn_toLp, (hFn_L2 n σ₀).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hmem := (Lp.memLp (FnL2 n σ - FnL2 n σ₀)).ae_eq hae
      have heLp : eLpNorm ((FnL2 n σ - FnL2 n σ₀ : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - Fn n σ₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, heLp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_lim : Tendsto (fun σ => ∫ x : R3, ‖Fn n σ x - Fn n σ₀ x‖ ^ 2) (𝓝[Icc a b] σ₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => (2 * B0) ^ 2))
        (eventually_nhdsWithin_of_forall fun σ _ =>
          (((hFn_L2 n σ).aestronglyMeasurable.sub (hFn_L2 n σ₀).aestronglyMeasurable).norm.pow 2))
        (eventually_nhdsWithin_of_forall fun σ hσ => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
          · rw [Set.indicator_of_mem hx]
            have hle1 : ‖Fn n σ x‖ ≤ B0 := by
              dsimp only [Fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn R x)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 R x)).trans ((hB (σ, x) ⟨hσ, hx⟩).trans (le_max_left _ _))
            have hle2 : ‖Fn n σ₀ x‖ ≤ B0 := by
              dsimp only [Fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn R x)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 R x)).trans ((hB (σ₀, x) ⟨hσ₀, hx⟩).trans (le_max_left _ _))
            have htri : ‖Fn n σ x - Fn n σ₀ x‖ ≤ 2 * B0 := (norm_sub_le _ _).trans (by linarith)
            exact pow_le_pow_left₀ (norm_nonneg _) htri 2
          · rw [Set.indicator_of_notMem hx]
            have hgt : 2 * R ≤ ‖x‖ := by
              have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              linarith
            dsimp only [Fn]
            rw [hp7_zero hR hgt, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero, zero_pow (by norm_num)])
        hball_int
        (Eventually.of_forall fun x => by
          have hc : Continuous (fun σ : ℝ => ‖Fn n σ x - Fn n σ₀ x‖ ^ 2) :=
            (((continuous_const.mul (hF_cont.comp (continuous_id.prodMk (continuous_const (y := x))))).sub continuous_const).norm.pow 2)
          have hlim : Tendsto (fun σ : ℝ => ‖Fn n σ x - Fn n σ₀ x‖ ^ 2) (𝓝[Icc a b] σ₀) (𝓝 (‖Fn n σ₀ x - Fn n σ₀ x‖ ^ 2)) :=
            hc.continuousWithinAt
          simpa using hlim)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun σ => by dsimp only [Function.comp_apply]; rw [← hsq σ, Real.sqrt_sq (norm_nonneg _)]
  have hF_int_prod : Integrable (fun p : ℝ × R3 => ‖F p.1 p.2‖ ^ (10 / 7 : ℝ)) ((volume.restrict (Icc a b)).prod volume) := by
    refine ⟨(hF_cont.norm.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    rw [lintegral_prod (f := fun p : ℝ × R3 => ENNReal.ofReal (‖F p.1 p.2‖ ^ (10 / 7 : ℝ)))
      (ENNReal.continuous_ofReal.measurable.comp ((hF_cont.norm.measurable).pow_const _)).aemeasurable]
    exact hF_fin
  have hdiff_tail_eq : ∀ n : ℕ,
      ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ)) =
        ENNReal.ofReal (∫ p : ℝ × R3, ‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume)) := by
    intro n
    have hpt_le : ∀ p : ℝ × R3, ‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ≤ ‖F p.1 p.2‖ ^ (10 / 7 : ℝ) := fun p => by
      dsimp only [Fn]
      have hfac : ((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2 =
          (((p7 ((n : ℝ) + 1) p.2 - 1 : ℝ) : ℂ)) * F p.1 p.2 := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |p7 ((n : ℝ) + 1) p.2 - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hp7_nn ((n : ℝ) + 1) p.2, hp7_le1 ((n : ℝ) + 1) p.2]
      exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _) habs) (by norm_num)
    have hFn_cont_j : Continuous (fun p : ℝ × R3 => Fn n p.1 p.2 - F p.1 p.2) :=
      ((Complex.continuous_ofReal.comp ((hp7_cont _).comp continuous_snd)).mul hF_cont).sub hF_cont
    have hint_n : Integrable (fun p : ℝ × R3 => ‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ))
        ((volume.restrict (Icc a b)).prod volume) := by
      refine hF_int_prod.mono' (hFn_cont_j.norm.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt_le p
    rw [ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => by positivity),
      lintegral_prod (f := fun p : ℝ × R3 => ENNReal.ofReal (‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hFn_cont_j.norm.measurable.pow_const _)).aemeasurable]
  have htail_tendsto : Tendsto (fun n : ℕ =>
      ∫ p : ℝ × R3, ‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p : ℝ × R3, (0 : ℝ) ∂((volume.restrict (Icc a b)).prod volume) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun p : ℝ × R3 => ‖F p.1 p.2‖ ^ (10 / 7 : ℝ))
      (fun n => ((((Complex.continuous_ofReal.comp ((hp7_cont _).comp continuous_snd)).mul hF_cont).sub hF_cont).norm.rpow_const
        fun _ => Or.inr (by norm_num)).aestronglyMeasurable)
      hF_int_prod
      (fun n => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Fn]
        have hfac : ((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2 =
            (((p7 ((n : ℝ) + 1) p.2 - 1 : ℝ) : ℂ)) * F p.1 p.2 := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |p7 ((n : ℝ) + 1) p.2 - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hp7_nn ((n : ℝ) + 1) p.2, hp7_le1 ((n : ℝ) + 1) p.2]
        exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _) habs) (by norm_num))
      (Eventually.of_forall fun p => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖p.2‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hle : ‖p.2‖ ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        dsimp only [Fn]
        rw [hp7_one (by positivity) hle, Complex.ofReal_one, one_mul, sub_self, norm_zero, Real.zero_rpow (by norm_num)])
  exact ⟨FnL2, fun n σ => (hFn_L2 n σ).coeFn_toLp, hFnL2_cont, hdiff_tail_eq, htail_tendsto⟩

lemma duhamel_Wn_tendsto_W
    (p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3)
    (hp0_add : ∀ t s : ℝ, ∀ f : L2R3, p0 t (p0 s f) = p0 (t + s) f)
    (hp0_adj : ∀ t : ℝ, ∀ f g : L2R3, inner ℂ (p0 t f) g = inner ℂ f (p0 (-t) g))
    (hp0_int : ∀ {F : ℝ → L2R3} {E : Set ℝ}, IntegrableOn F E volume → IntegrableOn (fun s => p0 (-s) (F s)) E volume)
    (p2 : SchwartzMap R3 ℂ → ℝ → R3 → ℂ)
    (hp2_ae : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ), (p0 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] p2 ψ τ)
    (hp2_cont : ∀ ψ : SchwartzMap R3 ℂ, Continuous (uncurry (p2 ψ)))
    (hp2_bdd : ∀ ψ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 ψ τ x‖ ≤ B)
    (p7 : ℝ → R3 → ℝ)
    (hp7_cont : ∀ R : ℝ, Continuous (p7 R))
    (hp7_nn : ∀ R x, 0 ≤ p7 R x)
    (hp7_le1 : ∀ R x, p7 R x ≤ 1)
    (hp7_one : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, ‖x‖ ≤ R → p7 R x = 1)
    {C146 : ℝ} (hC146_pos : 0 < C146)
    (hp146 : ∀ (E : Set ℝ), MeasurableSet E → ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
      ENNReal.ofReal ‖∫ s in E, p0 (-s) (F s)‖ ≤
        ENNReal.ofReal C146 * (∫⁻ s in E, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ))
    {a b τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc a b)
    (vL2 : ℝ → L2R3)
    (F : ℝ → R3 → ℂ) (hF_cont : Continuous (uncurry F))
    (hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤)
    (FnL2 : ℕ → ℝ → L2R3)
    (hFnL2_ae : ∀ (n : ℕ) (σ : ℝ), (FnL2 n σ : R3 → ℂ) =ᵐ[volume] fun x => ((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x)
    (hFnL2_cont : ∀ n : ℕ, ContinuousOn (FnL2 n) (Icc a b))
    (hdiff_tail_eq : ∀ n : ℕ,
      ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x - F σ x‖ ^ (10 / 7 : ℝ)) =
        ENNReal.ofReal (∫ p : ℝ × R3, ‖((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume)))
    (htail_tendsto : Tendsto (fun n : ℕ => ∫ p : ℝ × R3,
      ‖((p7 ((n : ℝ) + 1) p.2 : ℝ) : ℂ) * F p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ) ∂((volume.restrict (Icc a b)).prod volume)) atTop (𝓝 0))
    (hweak : ∀ t ∈ Icc a b, ∀ ψ : SchwartzMap R3 ℂ,
      inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)) =
        -Complex.I * ∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x) :
    (∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
      ENNReal.ofReal ‖-Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))‖ ≤
        ENNReal.ofReal C146 * (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ∧
    (∀ t ∈ Icc a b, Tendsto (fun n : ℕ => -Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)))
      atTop (𝓝 (vL2 t - p0 (t - τ₀) (vL2 τ₀)))) := by
  let Fn : ℕ → ℝ → R3 → ℂ := fun n σ x => ((p7 ((n : ℝ) + 1) x : ℝ) : ℂ) * F σ x
  have hFnL2_int : ∀ n : ℕ, IntegrableOn (FnL2 n) (Icc a b) volume := fun n =>
    (hFnL2_cont n).integrableOn_Icc
  let Wn : ℕ → ℝ → L2R3 := fun n t => -Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))
  let W : ℝ → L2R3 := fun t => vL2 t - p0 (t - τ₀) (vL2 τ₀)
  have hWn_inner : ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b → ∀ ψ : SchwartzMap R3 ℂ,
      inner ℂ (ψ.toLp 2 volume) (Wn n t) =
        -Complex.I * ∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * Fn n σ x := by
    intro n t ht ψ
    dsimp only [Wn]
    rw [inner_smul_right]
    have hadj1 : inner ℂ (ψ.toLp 2 volume) (p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))) =
        inner ℂ (p0 (-t) (ψ.toLp 2 volume)) (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)) := by
      rw [hp0_adj, neg_neg]
    rw [hadj1]
    congr 1
    have hsub : uIcc τ₀ t ⊆ Icc a b := Set.uIcc_subset_Icc hτ₀ ht
    have hint_int : IntervalIntegrable (fun σ => p0 (-σ) (FnL2 n σ)) volume τ₀ t :=
      ((hp0_int (hFnL2_int n)).mono_set hsub).intervalIntegrable
    have hcomm := (innerSL ℂ (p0 (-t) (ψ.toLp 2 volume))).intervalIntegral_comp_comm hint_int
    simpa only [innerSL_apply_apply] using hcomm.symm.trans (intervalIntegral.integral_congr fun σ _ => by
      rw [innerSL_apply_apply]
      have hadj2 : inner ℂ (p0 (-t) (ψ.toLp 2 volume)) (p0 (-σ) (FnL2 n σ)) =
          inner ℂ (p0 (σ - t) (ψ.toLp 2 volume)) (FnL2 n σ) := by
        rw [show σ - t = σ + -t by ring, ← hp0_add, hp0_adj σ]
      rw [hadj2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hp2_ae ψ (σ - t), hFnL2_ae n σ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm])
  have hWn_sub_bound : ∀ (n m : ℕ) (t : ℝ), t ∈ Icc a b →
      ENNReal.ofReal ‖Wn n t - Wn m t‖ ≤
        ENNReal.ofReal C146 *
          (∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - Fn m σ x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) := by
    intro n m t ht
    have hsub : uIcc τ₀ t ⊆ Icc a b := Set.uIcc_subset_Icc hτ₀ ht
    have h1 : IntervalIntegrable (fun σ => p0 (-σ) (FnL2 n σ)) volume τ₀ t :=
      ((hp0_int (hFnL2_int n)).mono_set hsub).intervalIntegrable
    have h2 : IntervalIntegrable (fun σ => p0 (-σ) (FnL2 m σ)) volume τ₀ t :=
      ((hp0_int (hFnL2_int m)).mono_set hsub).intervalIntegrable
    have hrew : Wn n t - Wn m t =
        -Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ - FnL2 m σ)) := by
      dsimp only [Wn]
      rw [← smul_sub, ← map_sub, ← intervalIntegral.integral_sub h1 h2]
      congr 2; refine intervalIntegral.integral_congr fun σ _ => (map_sub _ _ _).symm
    rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul, (p0 t).norm_map]
    have hint_diff : IntegrableOn (fun σ => FnL2 n σ - FnL2 m σ) (Icc a b) volume :=
      (hFnL2_int n).sub (hFnL2_int m)
    have hnorm_eq : ‖∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ - FnL2 m σ)‖ =
        ‖∫ σ in uIoc τ₀ t, p0 (-σ) (FnL2 n σ - FnL2 m σ)‖ := by
      rcases le_total τ₀ t with hle | hle
      · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]
    rw [hnorm_eq]
    have hsub_set : uIoc τ₀ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans hsub
    have h146 := hp146 (uIoc τ₀ t) measurableSet_uIoc (fun σ => FnL2 n σ - FnL2 m σ) (hint_diff.mono_set hsub_set)
    refine h146.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) (by positivity))
    refine (lintegral_mono_set hsub_set).trans (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun σ _ => ?_))
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (FnL2 n σ) (FnL2 m σ), hFnL2_ae n σ, hFnL2_ae m σ] with x ha hb hc
    rw [ha, Pi.sub_apply, hb, hc]
  have hWn_norm_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
      ENNReal.ofReal ‖Wn n t‖ ≤
        ENNReal.ofReal C146 * (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) := by
    intro n t ht
    have hsub : uIcc τ₀ t ⊆ Icc a b := Set.uIcc_subset_Icc hτ₀ ht
    dsimp only [Wn]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, (p0 t).norm_map]
    have hnorm_eq : ‖∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)‖ = ‖∫ σ in uIoc τ₀ t, p0 (-σ) (FnL2 n σ)‖ := by
      rcases le_total τ₀ t with hle | hle
      · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]
    rw [hnorm_eq]
    have hsub_set : uIoc τ₀ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans hsub
    have h146 := hp146 (uIoc τ₀ t) measurableSet_uIoc (FnL2 n) ((hFnL2_int n).mono_set hsub_set)
    refine h146.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) (by positivity))
    refine (lintegral_mono_set hsub_set).trans (setLIntegral_mono' measurableSet_Icc fun σ _ => ?_)
    have hae := hFnL2_ae n σ
    rw [lintegral_congr_ae (hae.mono fun x hx => by rw [hx])]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn _ _)]
    exact Real.rpow_le_rpow (mul_nonneg (hp7_nn _ _) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 _ _)) (by norm_num)
  refine ⟨hWn_norm_bound, fun t ht => ?_⟩
  have hcauchy : CauchySeq (fun n : ℕ => Wn n t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ_pos : 0 < (ε / (2 * C146 + 1)) ^ (10 / 7 : ℝ) / 8 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tendsto) _ hδ_pos
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hbn := hN n hn
    have hbm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hbn hbm
    have hsub_le := hWn_sub_bound n m t ht
    have htri_int : ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - Fn m σ x‖ ^ (10 / 7 : ℝ)) ≤
        ENNReal.ofReal ((ε / (2 * C146 + 1)) ^ (10 / 7 : ℝ)) := by
      have hpt : ∀ σ x, ENNReal.ofReal (‖Fn n σ x - Fn m σ x‖ ^ (10 / 7 : ℝ)) ≤
          ENNReal.ofReal 4 * (ENNReal.ofReal (‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ)) +
            ENNReal.ofReal (‖Fn m σ x - F σ x‖ ^ (10 / 7 : ℝ))) := fun σ x => by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖Fn n σ x - Fn m σ x‖ ≤ ‖Fn n σ x - F σ x‖ + ‖Fn m σ x - F σ x‖ := by
          have := norm_sub_le (Fn n σ x - F σ x) (Fn m σ x - F σ x)
          simpa [sub_sub_sub_cancel_right] using this
        have h2 : ‖Fn n σ x - Fn m σ x‖ ≤ 2 * max ‖Fn n σ x - F σ x‖ ‖Fn m σ x - F σ x‖ :=
          h1.trans (by linarith [le_max_left ‖Fn n σ x - F σ x‖ ‖Fn m σ x - F σ x‖,
            le_max_right ‖Fn n σ x - F σ x‖ ‖Fn m σ x - F σ x‖])
        have h3 := Real.rpow_le_rpow (norm_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 10 / 7)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
        have h2pow : (2 : ℝ) ^ (10 / 7 : ℝ) ≤ 4 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hmax : max ‖Fn n σ x - F σ x‖ ‖Fn m σ x - F σ x‖ ^ (10 / 7 : ℝ) ≤
            ‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ) + ‖Fn m σ x - F σ x‖ ^ (10 / 7 : ℝ) := by
          rcases le_total ‖Fn n σ x - F σ x‖ ‖Fn m σ x - F σ x‖ with hle | hle
          · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (Fn n σ x - F σ x)) (10 / 7 : ℝ)]
          · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (Fn m σ x - F σ x)) (10 / 7 : ℝ)]
        exact h3.trans (mul_le_mul h2pow hmax (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _) (by norm_num))
      have hstep1 : ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - Fn m σ x‖ ^ (10 / 7 : ℝ)) ≤
          ENNReal.ofReal 4 * ((∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ))) +
            (∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Fn m σ x - F σ x‖ ^ (10 / 7 : ℝ)))) := by
        refine (setLIntegral_mono' measurableSet_Icc fun σ _ => lintegral_mono (hpt σ)).trans ?_
        have hm1 : ∀ σ, Measurable (fun x : R3 => ENNReal.ofReal (‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ))) := fun σ =>
          ENNReal.continuous_ofReal.measurable.comp
            ((((Complex.continuous_ofReal.comp (hp7_cont _)).mul (hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id))).sub
              (hF_cont.comp ((continuous_const (y := σ)).prodMk continuous_id))).norm.measurable.pow_const _)
        have hmt1 : Measurable (fun σ : ℝ => ∫⁻ x : R3, ENNReal.ofReal (‖Fn n σ x - F σ x‖ ^ (10 / 7 : ℝ))) :=
          Measurable.lintegral_prod_right' (f := fun p : ℝ × R3 => ENNReal.ofReal (‖Fn n p.1 p.2 - F p.1 p.2‖ ^ (10 / 7 : ℝ)))
            (ENNReal.continuous_ofReal.measurable.comp
              ((((Complex.continuous_ofReal.comp ((hp7_cont _).comp continuous_snd)).mul hF_cont).sub hF_cont).norm.measurable.pow_const _))
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp_rw [lintegral_add_left (hm1 _)]
        rw [lintegral_add_left hmt1]
      refine hstep1.trans ?_
      rw [hdiff_tail_eq n, hdiff_tail_eq m,
        ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have htot := hsub_le.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow htri_int (by norm_num)) (by positivity))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (by positivity), show (10 / 7 : ℝ) * (7 / 10 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← ENNReal.ofReal_mul hC146_pos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
    have hlt : C146 * (ε / (2 * C146 + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt htot hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_eq : L = W t := by
    suffices h0 : L - W t = 0 from sub_eq_zero.mp h0
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
      SchwartzMap.denseRange_toLpCLM (by norm_num)
    have hon_s : ∀ ψ : SchwartzMap R3 ℂ, inner ℂ (ψ.toLp 2 volume) (L - W t) = 0 := fun ψ => by
      rw [inner_sub_right, sub_eq_zero]
      have hlim1 : Tendsto (fun n : ℕ => inner ℂ (ψ.toLp 2 volume) (Wn n t)) atTop
          (𝓝 (inner ℂ (ψ.toLp 2 volume) L)) :=
        ((continuous_const.inner continuous_id).tendsto L).comp hL
      have hlim2 : Tendsto (fun n : ℕ => inner ℂ (ψ.toLp 2 volume) (Wn n t)) atTop
          (𝓝 (inner ℂ (ψ.toLp 2 volume) (W t))) := by
        dsimp only [W]
        simp_rw [hWn_inner _ t ht ψ, hweak t ht ψ]
        exact Tendsto.const_mul (-Complex.I)
          (duhamel_cutoff_inner_tendsto p0 p2 hp2_ae hp2_cont hp2_bdd p7 hp7_cont hp7_nn hp7_le1 hp7_one hτ₀ ht F hF_cont hF_fin ψ)
      exact tendsto_nhds_unique hlim1 hlim2
    have hcont_in : Continuous (fun u : L2R3 => inner ℂ u (L - W t)) := continuous_id.inner continuous_const
    exact congrFun (hdense.equalizer hcont_in continuous_const (funext hon_s)) (L - W t)
  rwa [hL_eq] at hL

private lemma duhamel_Wn_strichartz_bound
    (p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3)
    (hp0_add : ∀ t s : ℝ, ∀ f : L2R3, p0 t (p0 s f) = p0 (t + s) f)
    (hp0_int : ∀ {F : ℝ → L2R3} {E : Set ℝ}, IntegrableOn F E volume → IntegrableOn (fun s => p0 (-s) (F s)) E volume)
    (p7 : ℝ → R3 → ℝ)
    (hp7_nn : ∀ R x, 0 ≤ p7 R x)
    (hp7_le1 : ∀ R x, p7 R x ≤ 1)
    {q₁ r₁ Cret : ℝ} (hq₁_pos : 0 < q₁) (hr₁_pos : 0 < r₁)
    (hp76 : ∀ (D : ℝ), 0 < D → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-D) D) volume →
      (∫⁻ t in Icc (-D) D, (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal Cret * (∫⁻ s in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ))
    {a b τ₀ D : ℝ} (hτ₀ : τ₀ ∈ Icc a b) (hD : 0 < D) (hsub_D : Icc (a - τ₀) (b - τ₀) ⊆ Icc (-D) D)
    (F : ℝ → R3 → ℂ)
    (FnL2 : ℕ → ℝ → L2R3)
    (hFnL2_ae : ∀ (n : ℕ) (σ : ℝ), (FnL2 n σ : R3 → ℂ) =ᵐ[volume] fun x => (p7 ((n : ℝ) + 1) x : ℂ) * F σ x)
    (hFnL2_cont : ∀ n : ℕ, ContinuousOn (FnL2 n) (Icc a b))
    (n : ℕ) :
    ∫⁻ t in Icc a b, (p3 r₁ (-Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)))) ^ q₁ ≤
      (ENNReal.ofReal Cret *
        (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ^ q₁ := by
  let Wn_n : ℝ → L2R3 := fun t => -Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))
  let G : ℝ → L2R3 := (Icc (a - τ₀) (b - τ₀)).indicator (fun s => FnL2 n (τ₀ + s))
  have hG_int_all : Integrable G volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hcont_s : ContinuousOn (fun s : ℝ => FnL2 n (τ₀ + s)) (Icc (a - τ₀) (b - τ₀)) :=
      (hFnL2_cont n).comp (continuous_const.add continuous_id).continuousOn fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hcont_s.integrableOn_Icc
  have hG_int : IntegrableOn G (Icc (-D) D) volume := hG_int_all.integrableOn
  have hshift_L : ∫⁻ t in Icc a b, (p3 r₁ (Wn_n t)) ^ q₁ =
      ∫⁻ s in Icc (a - τ₀) (b - τ₀), (p3 r₁ (Wn_n (τ₀ + s))) ^ q₁ := by
    have hpre : (fun s : ℝ => τ₀ + s) ⁻¹' Icc a b = Icc (a - τ₀) (b - τ₀) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp := measurePreserving_add_left (volume : Measure ℝ) τ₀
    rw [← hpre]
    exact (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft τ₀) (fun t => (p3 r₁ (Wn_n t)) ^ q₁) (Icc a b)).symm
  have hWn_eq : ∀ s ∈ Icc (a - τ₀) (b - τ₀),
      p3 r₁ (Wn_n (τ₀ + s)) = p3 r₁ (p0 s (∫ r in (0 : ℝ)..s, p0 (-r) (G r))) := fun s hs => by
    have h0_mem : (0 : ℝ) ∈ Icc (a - τ₀) (b - τ₀) := ⟨by linarith [hτ₀.1], by linarith [hτ₀.2]⟩
    have hsub_u : uIcc (0 : ℝ) s ⊆ Icc (a - τ₀) (b - τ₀) := Set.uIcc_subset_Icc h0_mem hs
    have hG_int_0s : IntervalIntegrable (fun r : ℝ => p0 (-r) (G r)) volume 0 s :=
      ((hp0_int hG_int_all.integrableOn).mono_set (Set.subset_univ _)).intervalIntegrable
    have hcov : ∫ σ in τ₀..(τ₀ + s), p0 (-σ) (FnL2 n σ) =
        p0 (-τ₀) (∫ r in (0 : ℝ)..s, p0 (-r) (G r)) := by
      have h1 := intervalIntegral.integral_comp_add_left (f := fun σ : ℝ => p0 (-σ) (FnL2 n σ)) (a := (0 : ℝ)) (b := s) τ₀
      rw [add_zero] at h1
      rw [← h1]
      have h2 : ∫ r in (0 : ℝ)..s, p0 (-(τ₀ + r)) (FnL2 n (τ₀ + r)) =
          ∫ r in (0 : ℝ)..s, (p0 (-τ₀)).toContinuousLinearMap (p0 (-r) (G r)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hmem : r ∈ Icc (a - τ₀) (b - τ₀) := hsub_u hr
        dsimp only [G]; rw [Set.indicator_of_mem hmem]
        change p0 (-(τ₀ + r)) (FnL2 n (τ₀ + r)) = p0 (-τ₀) (p0 (-r) (FnL2 n (τ₀ + r)))
        rw [hp0_add]; congr 1; ring
      rw [h2, (p0 (-τ₀)).toContinuousLinearMap.intervalIntegral_comp_comm hG_int_0s]
      rfl
    have hrew : Wn_n (τ₀ + s) = -Complex.I • p0 s (∫ r in (0 : ℝ)..s, p0 (-r) (G r)) := by
      dsimp only [Wn_n]
      rw [hcov, hp0_add, show τ₀ + s + -τ₀ = s by ring]
    rw [hrew, p3_smul hr₁_pos, norm_neg, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  have hLHS_le : ∫⁻ t in Icc a b, (p3 r₁ (Wn_n t)) ^ q₁ ≤
      ∫⁻ s in Icc (-D) D, (p3 r₁ (p0 s (∫ r in (0 : ℝ)..s, p0 (-r) (G r)))) ^ q₁ := by
    rw [hshift_L]
    refine (setLIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hWn_eq s hs]).le.trans ?_
    exact lintegral_mono_set hsub_D
  have h76 := ENNReal.rpow_le_rpow (hp76 D hD G hG_int) hq₁_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one] at h76
  refine (hLHS_le.trans h76).trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow ?_ (by norm_num)) (by positivity)) hq₁_pos.le)
  have hRHS_eq : ∫⁻ s in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖(G s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ)) =
      ∫⁻ s in Icc (a - τ₀) (b - τ₀), ∫⁻ x : R3, ENNReal.ofReal (‖(FnL2 n (τ₀ + s) : R3 → ℂ) x‖ ^ (10 / 7 : ℝ)) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc (a - τ₀) (b - τ₀)
    · rw [Set.indicator_of_mem (hsub_D hs), Set.indicator_of_mem hs]
      dsimp only [G]; rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      by_cases hsD : s ∈ Icc (-D) D
      · rw [Set.indicator_of_mem hsD]
        have hG0 : G s = 0 := Set.indicator_of_notMem hs _
        rw [hG0]
        have h0 : ((0 : L2R3) : R3 → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
        rw [lintegral_congr_ae (h0.mono fun x hx => by
          rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow (by norm_num : (10 / 7 : ℝ) ≠ 0), ENNReal.ofReal_zero])]
        simp
      · rw [Set.indicator_of_notMem hsD]
  rw [hRHS_eq]
  have hshift_R : ∫⁻ s in Icc (a - τ₀) (b - τ₀), ∫⁻ x : R3, ENNReal.ofReal (‖(FnL2 n (τ₀ + s) : R3 → ℂ) x‖ ^ (10 / 7 : ℝ)) =
      ∫⁻ σ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖(FnL2 n σ : R3 → ℂ) x‖ ^ (10 / 7 : ℝ)) := by
    have hpre : (fun s : ℝ => τ₀ + s) ⁻¹' Icc a b = Icc (a - τ₀) (b - τ₀) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp := measurePreserving_add_left (volume : Measure ℝ) τ₀
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft τ₀)
      (fun σ => ∫⁻ x : R3, ENNReal.ofReal (‖(FnL2 n σ : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) (Icc a b)
  rw [hshift_R]
  refine setLIntegral_mono' measurableSet_Icc fun σ _ => ?_
  rw [lintegral_congr_ae ((hFnL2_ae n σ).mono fun x hx => by rw [hx])]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp7_nn _ _)]
  exact Real.rpow_le_rpow (mul_nonneg (hp7_nn _ _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hp7_le1 _ _)) (by norm_num)

lemma duhamel_strichartz_from_weak
    (p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3)
    (hp0_add : ∀ t s : ℝ, ∀ f : L2R3, p0 t (p0 s f) = p0 (t + s) f)
    (hp0_adj : ∀ t : ℝ, ∀ f g : L2R3, inner ℂ (p0 t f) g = inner ℂ f (p0 (-t) g))
    (hp0_cont : ∀ f : L2R3, Continuous (fun t : ℝ => p0 t f))
    (hp0_int : ∀ {F : ℝ → L2R3} {E : Set ℝ}, IntegrableOn F E volume → IntegrableOn (fun s => p0 (-s) (F s)) E volume)
    (p2 : SchwartzMap R3 ℂ → ℝ → R3 → ℂ)
    (hp2_ae : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ), (p0 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] p2 ψ τ)
    (hp2_cont : ∀ ψ : SchwartzMap R3 ℂ, Continuous (uncurry (p2 ψ)))
    (hp2_bdd : ∀ ψ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 ψ τ x‖ ≤ B)
    (p7 : ℝ → R3 → ℝ)
    (hp7_cont : ∀ R : ℝ, Continuous (p7 R))
    (hp7_nn : ∀ R x, 0 ≤ p7 R x)
    (hp7_le1 : ∀ R x, p7 R x ≤ 1)
    (hp7_one : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, ‖x‖ ≤ R → p7 R x = 1)
    (hp7_zero : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, 2 * R ≤ ‖x‖ → p7 R x = 0)
    {C146 : ℝ} (hC146_pos : 0 < C146)
    (hp146 : ∀ (E : Set ℝ), MeasurableSet E → ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
      ENNReal.ofReal ‖∫ s in E, p0 (-s) (F s)‖ ≤
        ENNReal.ofReal C146 * (∫⁻ s in E, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ))
    {q₁ r₁ Chom Cret : ℝ} (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁) (_hChom_pos : 0 < Chom) (_hCret_pos : 0 < Cret)
    (hp68 : ∀ (D : ℝ), 0 < D → ∀ (f : L2R3),
      (∫⁻ t in Icc (-D) D, (p3 r₁ (p0 t f)) ^ q₁) ^ (1 / q₁) ≤ ENNReal.ofReal Chom * ENNReal.ofReal ‖f‖)
    (hp76 : ∀ (D : ℝ), 0 < D → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-D) D) volume →
      (∫⁻ t in Icc (-D) D, (p3 r₁ (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal Cret * (∫⁻ s in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ))
    {a b τ₀ : ℝ} (_hab : a ≤ b) (hτ₀ : τ₀ ∈ Icc a b)
    (vL2 : ℝ → L2R3)
    (F : ℝ → R3 → ℂ) (hF_cont : Continuous (uncurry F))
    (hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤)
    (hweak : ∀ t ∈ Icc a b, ∀ ψ : SchwartzMap R3 ℂ,
      inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)) =
        -Complex.I * ∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x) :
    (∀ t ∈ Icc a b, ENNReal.ofReal ‖vL2 t‖ ≤
      ENNReal.ofReal ‖vL2 τ₀‖ +
        ENNReal.ofReal C146 * (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ∧
    (∫⁻ t in Icc a b, (p3 r₁ (vL2 t)) ^ q₁) ^ (1 / q₁) ≤
      ENNReal.ofReal Chom * ENNReal.ofReal ‖vL2 τ₀‖ +
        ENNReal.ofReal Cret * (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) := by
  have hq₁_pos : 0 < q₁ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  set NF : ℝ≥0∞ := (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  obtain ⟨FnL2, hFnL2_ae, hFnL2_cont, hdiff_tail_eq, htail_tendsto⟩ :=
    duhamel_cutoff_Fn_props p7 hp7_cont hp7_nn hp7_le1 hp7_one hp7_zero F hF_cont hF_fin
  have hFnL2_int : ∀ n : ℕ, IntegrableOn (FnL2 n) (Icc a b) volume := fun n =>
    (hFnL2_cont n).integrableOn_Icc
  let Wn : ℕ → ℝ → L2R3 := fun n t => -Complex.I • p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))
  let W : ℝ → L2R3 := fun t => vL2 t - p0 (t - τ₀) (vL2 τ₀)
  obtain ⟨hWn_norm_bound, hWn_tendsto_W⟩ :=
    duhamel_Wn_tendsto_W p0 hp0_add hp0_adj hp0_int p2 hp2_ae hp2_cont hp2_bdd p7 hp7_cont hp7_nn hp7_le1 hp7_one
      hC146_pos hp146 hτ₀ vL2 F hF_cont hF_fin FnL2 hFnL2_ae hFnL2_cont hdiff_tail_eq htail_tendsto hweak
  have hconc1 : ∀ t ∈ Icc a b, ENNReal.ofReal ‖vL2 t‖ ≤ ENNReal.ofReal ‖vL2 τ₀‖ + ENNReal.ofReal C146 * NF := by
    intro t ht
    have hW_norm : ENNReal.ofReal ‖W t‖ ≤ ENNReal.ofReal C146 * NF := by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ‖Wn n t‖) atTop (𝓝 (ENNReal.ofReal ‖W t‖)) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hWn_tendsto_W t ht).norm
      exact le_of_tendsto' hlim fun n => hWn_norm_bound n t ht
    have hv_eq : vL2 t = p0 (t - τ₀) (vL2 τ₀) + W t := by dsimp only [W]; abel
    have htri : ENNReal.ofReal ‖vL2 t‖ ≤ ENNReal.ofReal ‖p0 (t - τ₀) (vL2 τ₀)‖ + ENNReal.ofReal ‖W t‖ := by
      rw [hv_eq, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    rw [(p0 (t - τ₀)).norm_map] at htri
    exact htri.trans (add_le_add le_rfl hW_norm)
  refine ⟨hconc1, ?_⟩
  have hWn_cont : ∀ n : ℕ, ContinuousOn (Wn n) (Icc a b) := fun n => by
    let f_ind : ℝ → L2R3 := (Icc a b).indicator (fun σ => p0 (-σ) (FnL2 n σ))
    have hf_ind_int : Integrable f_ind volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (hp0_int (hFnL2_int n))
    have hprim_cont : Continuous (fun t : ℝ => ∫ σ in τ₀..t, f_ind σ) :=
      intervalIntegral.continuous_primitive (fun x y => hf_ind_int.intervalIntegrable) τ₀
    have hIn_cont : ContinuousOn (fun t : ℝ => ∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)) (Icc a b) := by
      refine hprim_cont.continuousOn.congr fun t ht => ?_
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      have hmem : σ ∈ Icc a b := Set.uIcc_subset_Icc hτ₀ ht hσ
      exact (Set.indicator_of_mem hmem (fun σ => p0 (-σ) (FnL2 n σ))).symm
    have hp0_In_cont : ContinuousOn (fun t : ℝ => p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ))) (Icc a b) := by
      intro t₀ ht₀
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      set u₀ : L2R3 := ∫ σ in τ₀..t₀, p0 (-σ) (FnL2 n σ)
      have h1 : Tendsto (fun t : ℝ => ‖(∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)) - u₀‖) (𝓝[Icc a b] t₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hIn_cont t₀ ht₀)
      have h2 : Tendsto (fun t : ℝ => ‖p0 t u₀ - p0 t₀ u₀‖) (𝓝[Icc a b] t₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((hp0_cont u₀).continuousOn t₀ ht₀)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using h1.add h2)
      have hsplit : p0 t (∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)) - p0 t₀ u₀ =
          p0 t ((∫ σ in τ₀..t, p0 (-σ) (FnL2 n σ)) - u₀) + (p0 t u₀ - p0 t₀ u₀) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by rw [(p0 t).norm_map])
    exact hp0_In_cont.const_smul (-Complex.I)
  have hWn_asm : ∀ n : ℕ, AEStronglyMeasurable (Wn n) (volume.restrict (Icc a b)) := fun n =>
    (hWn_cont n).aestronglyMeasurable measurableSet_Icc
  have hW_asm : AEStronglyMeasurable W (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hWn_asm
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => hWn_tendsto_W t ht)
  have hWn_meas : ∀ n : ℕ, AEMeasurable (fun t : ℝ => (p3 r₁ (Wn n t)) ^ q₁) (volume.restrict (Icc a b)) := fun n =>
    ((p3_measurable hr₁_pos (hWn_asm n).stronglyMeasurable_mk).pow_const q₁).aemeasurable.congr
      ((hWn_asm n).ae_eq_mk.mono fun t ht => by dsimp only; rw [← ht])
  have hW_meas : AEMeasurable (fun t : ℝ => p3 r₁ (W t)) (volume.restrict (Icc a b)) :=
    (p3_measurable hr₁_pos hW_asm.stronglyMeasurable_mk).aemeasurable.congr
      (hW_asm.ae_eq_mk.mono fun t ht => by dsimp only; rw [← ht])
  have hhom_meas : AEMeasurable (fun t : ℝ => p3 r₁ (p0 (t - τ₀) (vL2 τ₀))) (volume.restrict (Icc a b)) :=
    (p3_measurable hr₁_pos ((hp0_cont (vL2 τ₀)).comp (continuous_id.sub continuous_const)).stronglyMeasurable).aemeasurable
  set D : ℝ := max (b - a) 1
  have hD : 0 < D := by positivity
  have hsub_D : Icc (a - τ₀) (b - τ₀) ⊆ Icc (-D) D :=
    Icc_subset_Icc (by linarith [hτ₀.1, hτ₀.2, le_max_left (b - a) 1]) (by linarith [hτ₀.1, hτ₀.2, le_max_left (b - a) 1])
  have hW_str : (∫⁻ t in Icc a b, (p3 r₁ (W t)) ^ q₁) ^ (1 / q₁) ≤ ENNReal.ofReal Cret * NF := by
    have hpt_lsc : ∀ t ∈ Icc a b, (p3 r₁ (W t)) ^ q₁ ≤ atTop.liminf (fun n : ℕ => (p3 r₁ (Wn n t)) ^ q₁) := fun t ht => by
      have h1 := ENNReal.rpow_le_rpow (p3_lsc hr₁_pos (hWn_tendsto_W t ht)) hq₁_pos.le
      refine h1.trans_eq ?_
      exact Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ q₁)
        (fun _ _ hxy => ENNReal.rpow_le_rpow hxy hq₁_pos.le)
        (fun n => p3 r₁ (Wn n t)) ENNReal.continuous_rpow_const.continuousAt
    have hfatou : ∫⁻ t in Icc a b, (p3 r₁ (W t)) ^ q₁ ≤
        atTop.liminf (fun n : ℕ => ∫⁻ t in Icc a b, (p3 r₁ (Wn n t)) ^ q₁) :=
      (setLIntegral_mono' measurableSet_Icc hpt_lsc).trans (lintegral_liminf_le' hWn_meas)
    have hWn_bound : ∀ n : ℕ, ∫⁻ t in Icc a b, (p3 r₁ (Wn n t)) ^ q₁ ≤ (ENNReal.ofReal Cret * NF) ^ q₁ := fun n =>
      duhamel_Wn_strichartz_bound p0 hp0_add hp0_int p7 hp7_nn hp7_le1 hq₁_pos hr₁_pos hp76 hτ₀ hD hsub_D F FnL2
        hFnL2_ae hFnL2_cont n
    have hq_le : ∫⁻ t in Icc a b, (p3 r₁ (W t)) ^ q₁ ≤ (ENNReal.ofReal Cret * NF) ^ q₁ :=
      hfatou.trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hWn_bound).frequently)
    have hroot := ENNReal.rpow_le_rpow hq_le (by positivity : (0 : ℝ) ≤ 1 / q₁)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq₁_pos.ne', ENNReal.rpow_one] at hroot
  have hhom_str : (∫⁻ t in Icc a b, (p3 r₁ (p0 (t - τ₀) (vL2 τ₀))) ^ q₁) ^ (1 / q₁) ≤
      ENNReal.ofReal Chom * ENNReal.ofReal ‖vL2 τ₀‖ := by
    have hshift : ∫⁻ t in Icc a b, (p3 r₁ (p0 (t - τ₀) (vL2 τ₀))) ^ q₁ =
        ∫⁻ s in Icc (a - τ₀) (b - τ₀), (p3 r₁ (p0 s (vL2 τ₀))) ^ q₁ := by
      have hpre : (fun t : ℝ => t - τ₀) ⁻¹' Icc (a - τ₀) (b - τ₀) = Icc a b := by
        ext t; simp only [Set.mem_preimage, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨sub_le_sub_iff_right τ₀ |>.mp h1, sub_le_sub_iff_right τ₀ |>.mp h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨sub_le_sub_right h1 τ₀, sub_le_sub_right h2 τ₀⟩
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) τ₀
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight τ₀)
        (fun s => (p3 r₁ (p0 s (vL2 τ₀))) ^ q₁) (Icc (a - τ₀) (b - τ₀))
    rw [hshift]
    exact (ENNReal.rpow_le_rpow (lintegral_mono_set hsub_D) (by positivity)).trans (hp68 D hD (vL2 τ₀))
  have hv_le : ∫⁻ t in Icc a b, (p3 r₁ (vL2 t)) ^ q₁ ≤
      ∫⁻ t in Icc a b, (p3 r₁ (p0 (t - τ₀) (vL2 τ₀)) + p3 r₁ (W t)) ^ q₁ := by
    refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
    have hv_eq : vL2 t = p0 (t - τ₀) (vL2 τ₀) + W t := by dsimp only [W]; abel
    rw [hv_eq]
    exact ENNReal.rpow_le_rpow (p3_add_le hr₁ _ _) hq₁_pos.le
  exact (ENNReal.rpow_le_rpow hv_le (by positivity)).trans
    ((ENNReal.lintegral_Lp_add_le hhom_meas hW_meas hq₁).trans (add_le_add hhom_str hW_str))

private lemma laplacian_eq_sum_fderiv {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    Δ f x = ∑ j : Fin 3, fderiv ℝ (fun y : R3 => fderiv ℝ f y (single j (1 : ℝ))) x (single j (1 : ℝ)) := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  set v : R3 := single j (1 : ℝ)
  have hfd_f : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hcomp : HasFDerivAt (fun y : R3 => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x (hfd_f.differentiable (by simp) x).hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma res_contDiff_and_diff_quot_pde {u0 : ℝ → R3 → ℂ} (hu0 : ContDiff ℝ ∞ (uncurry u0)) :
    ContDiff ℝ ∞ (uncurry (Res u0)) ∧
    ∀ (j : Fin 3) (h : ℝ),
      let d : R3 := h • single j (1 : ℝ)
      let v : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (u0 t (x + d) - u0 t x)
      ContDiff ℝ ∞ (uncurry v) ∧
      ∀ (t : ℝ) (x : R3),
        Complex.I * deriv (fun r => v r x) t + Δ (v t) x =
          ((h⁻¹ : ℝ) : ℂ) * ((((‖u0 t (x + d)‖ ^ 4 : ℝ) : ℂ) * u0 t (x + d) -
            ((‖u0 t x‖ ^ 4 : ℝ) : ℂ) * u0 t x) + (Res u0 t (x + d) - Res u0 t x)) := by
  have hdt_eq : ∀ (f : ℝ → R3 → ℂ), ContDiff ℝ ∞ (uncurry f) → ∀ t x,
      deriv (fun r => f r x) t = fderiv ℝ (uncurry f) (t, x) (1, 0) := fun f hf t x => by
    have h1 : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h2 : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) (t, x)) (t, x) :=
      (hf.differentiable (by simp) (t, x)).hasFDerivAt
    exact (h2.comp_hasDerivAt t h1).deriv
  have hfx_eq : ∀ (f : ℝ → R3 → ℂ), ContDiff ℝ ∞ (uncurry f) → ∀ t x v,
      fderiv ℝ (f t) x v = fderiv ℝ (uncurry f) (t, x) (0, v) := fun f hf t x v => by
    have h1 : HasFDerivAt (fun y : R3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) (t, x)) (t, x) :=
      (hf.differentiable (by simp) (t, x)).hasFDerivAt
    have hcomp := h2.comp x h1
    change fderiv ℝ (uncurry f ∘ fun y => (t, y)) x v = _
    rw [hcomp.fderiv]; rfl
  have hlap_eq : ∀ (f : ℝ → R3 → ℂ), ContDiff ℝ ∞ (uncurry f) → ∀ t x,
      Δ (f t) x = ∑ k : Fin 3,
        fderiv ℝ (fun p : ℝ × R3 => fderiv ℝ (uncurry f) p (0, single k (1 : ℝ))) (t, x) (0, single k (1 : ℝ)) := by
    intro f hf t x
    have hft : ContDiff ℝ 2 (f t) := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
    rw [laplacian_eq_sum_fderiv hft x]
    refine Finset.sum_congr rfl fun k _ => ?_
    let g : ℝ × R3 → ℂ := fun p => fderiv ℝ (uncurry f) p (0, single k (1 : ℝ))
    have hg_cd : ContDiff ℝ ∞ g := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hfun : (fun y : R3 => fderiv ℝ (f t) y (single k (1 : ℝ))) = fun y => g (t, y) :=
      funext fun y => hfx_eq f hf t y (single k (1 : ℝ))
    rw [hfun]
    have h1 : HasFDerivAt (fun y : R3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) := (hg_cd.differentiable (by simp) (t, x)).hasFDerivAt
    change fderiv ℝ (g ∘ fun y => (t, y)) x (single k (1 : ℝ)) = _
    rw [(h2.comp x h1).fderiv]; rfl
  have hres_cd : ContDiff ℝ ∞ (uncurry (Res u0)) := by
    have heq : uncurry (Res u0) = fun p : ℝ × R3 =>
        Complex.I * fderiv ℝ (uncurry u0) p (1, 0) +
          (∑ k : Fin 3, fderiv ℝ (fun q : ℝ × R3 => fderiv ℝ (uncurry u0) q (0, single k (1 : ℝ))) p (0, single k (1 : ℝ))) -
          ((((((uncurry u0 p).re ^ 2 + (uncurry u0 p).im ^ 2) ^ 2 : ℝ) : ℂ)) * uncurry u0 p) := by
      ext ⟨t, x⟩
      simp only [uncurry, Res, hdt_eq u0 hu0, hlap_eq u0 hu0]
      congr 2
      have hnsq : ‖u0 t x‖ ^ 4 = ((u0 t x).re ^ 2 + (u0 t x).im ^ 2) ^ 2 := by
        have h2 : ‖u0 t x‖ ^ 2 = (u0 t x).re ^ 2 + (u0 t x).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc ‖u0 t x‖ ^ 4 = (‖u0 t x‖ ^ 2) ^ 2 := by ring
          _ = ((u0 t x).re ^ 2 + (u0 t x).im ^ 2) ^ 2 := by rw [h2]
      rw [hnsq]
    rw [heq]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × R3 => Complex.I * fderiv ℝ (uncurry u0) p (1, 0)) :=
      contDiff_const.mul ((hu0.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × R3 =>
        ∑ k : Fin 3, fderiv ℝ (fun q : ℝ × R3 => fderiv ℝ (uncurry u0) q (0, single k (1 : ℝ))) p (0, single k (1 : ℝ))) :=
      ContDiff.sum fun k _ =>
        (((hu0.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hre : ContDiff ℝ ∞ (fun p : ℝ × R3 => (uncurry u0 p).re) := Complex.reCLM.contDiff.comp hu0
    have him : ContDiff ℝ ∞ (fun p : ℝ × R3 => (uncurry u0 p).im) := Complex.imCLM.contDiff.comp hu0
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × R3 =>
        ((((((uncurry u0 p).re ^ 2 + (uncurry u0 p).im ^ 2) ^ 2 : ℝ) : ℂ)) * uncurry u0 p)) :=
      (Complex.ofRealCLM.contDiff.comp (((hre.pow 2).add (him.pow 2)).pow 2)).mul hu0
    exact (h1.add h2).sub h3
  refine ⟨hres_cd, fun j h => ?_⟩
  set d : R3 := h • single j (1 : ℝ)
  let v : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (u0 t (x + d) - u0 t x)
  have hv_cd : ContDiff ℝ ∞ (uncurry v) :=
    contDiff_const.mul ((hu0.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub hu0)
  refine ⟨hv_cd, fun t x => ?_⟩
  have hdt_v : deriv (fun r => v r x) t = ((h⁻¹ : ℝ) : ℂ) * (deriv (fun r => u0 r (x + d)) t - deriv (fun r => u0 r x) t) := by
    have hd1 : HasDerivAt (fun r => u0 r (x + d)) (deriv (fun r => u0 r (x + d)) t) t :=
      ((hu0.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
    have hd2 : HasDerivAt (fun r => u0 r x) (deriv (fun r => u0 r x) t) t :=
      ((hu0.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
    exact ((hd1.sub hd2).const_mul ((h⁻¹ : ℝ) : ℂ)).deriv
  have hlap_v : Δ (v t) x = ((h⁻¹ : ℝ) : ℂ) * (Δ (u0 t) (x + d) - Δ (u0 t) x) := by
    have hvt_cd : ContDiff ℝ 2 (v t) := (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
    have hut_cd : ContDiff ℝ 2 (u0 t) := (hu0.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
    rw [laplacian_eq_sum_fderiv hvt_cd x, laplacian_eq_sum_fderiv hut_cd (x + d), laplacian_eq_sum_fderiv hut_cd x,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    set e : R3 := single k (1 : ℝ)
    have hfd_shift : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ y : R3,
        fderiv ℝ (fun z : R3 => ((h⁻¹ : ℝ) : ℂ) * (f (z + d) - f z)) y e =
          ((h⁻¹ : ℝ) : ℂ) * (fderiv ℝ f (y + d) e - fderiv ℝ f y e) := fun f hf y => by
      have ha : HasFDerivAt (fun z : R3 => f (z + d)) (fderiv ℝ f (y + d)) y := by
        have h1 := (hf.differentiable (by simp) (y + d)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const d)
        rwa [ContinuousLinearMap.comp_id] at h1
      have hb : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
      have hc : HasFDerivAt (fun z : R3 => ((h⁻¹ : ℝ) : ℂ) * (f (z + d) - f z))
          (((h⁻¹ : ℝ) : ℂ) • (fderiv ℝ f (y + d) - fderiv ℝ f y)) y :=
        (ha.sub hb).const_mul ((h⁻¹ : ℝ) : ℂ)
      rw [hc.fderiv]; simp [smul_eq_mul]
    have hfun : (fun y : R3 => fderiv ℝ (v t) y e) =
        fun y : R3 => ((h⁻¹ : ℝ) : ℂ) * (fderiv ℝ (u0 t) (y + d) e - fderiv ℝ (u0 t) y e) :=
      funext fun y => hfd_shift (u0 t) (hut_cd.of_le (by norm_num)) y
    rw [hfun]
    have hdu_cd : ContDiff ℝ 1 (fun y : R3 => fderiv ℝ (u0 t) y e) :=
      (hut_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hfd_shift (fun y => fderiv ℝ (u0 t) y e) hdu_cd x
  rw [hdt_v, hlap_v]
  dsimp only [Res]
  ring

private lemma ennreal_sum3_rpow_le {p : ℝ} (hp : 0 ≤ p) (a : Fin 3 → ℝ≥0∞) :
    (∑ j : Fin 3, a j) ^ p ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ j : Fin 3, (a j) ^ p := by
  set m : ℝ≥0∞ := max (a 0) (max (a 1) (a 2))
  have hsum_le : ∑ j : Fin 3, a j ≤ ENNReal.ofReal 3 * m := by
    rw [Fin.sum_univ_three]
    have h0 : a 0 ≤ m := le_max_left _ _
    have h1 : a 1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : a 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have h3 : ENNReal.ofReal 3 * m = m + m + m := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ENNReal.ofReal_natCast]; ring
    rw [h3]
    exact add_le_add (add_le_add h0 h1) h2
  have hpow := ENNReal.rpow_le_rpow hsum_le hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hmp : m ^ p ≤ ∑ j : Fin 3, (a j) ^ p := by
    rw [Fin.sum_univ_three]
    dsimp only [m]
    rcases le_total (a 1) (a 2) with h12 | h21
    · rw [max_eq_right h12]
      rcases le_total (a 0) (a 2) with h02 | h20
      · rw [max_eq_right h02]; exact le_add_self
      · rw [max_eq_left h20]; exact le_self_add.trans le_self_add
    · rw [max_eq_left h21]
      rcases le_total (a 0) (a 1) with h01 | h10
      · rw [max_eq_right h01]; exact le_add_self.trans le_self_add
      · rw [max_eq_left h10]; exact le_self_add.trans le_self_add
  exact hmp

private lemma lintegral_sq_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : Lp (α := R3) E 2 (volume : Measure R3)) :
    ∫⁻ y : R3, ENNReal.ofReal (‖(f : R3 → E) y‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h1 : eLpNorm (f : R3 → E) 2 volume =
      (∫⁻ y : R3, ENNReal.ofReal (‖(f : R3 → E) y‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hlt : eLpNorm (f : R3 → E) 2 volume ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  rw [Lp.norm_def, ← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hlt, h1, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

/-- Context bundling the propagator, cutoff, Strichartz, and embedding hypotheses for `global_u0_bounds`. -/
structure H2Part1Ctx where
  p0 : ℝ → L2R3 →ₗᵢ[ℂ] L2R3
  hp0_add : ∀ t s : ℝ, ∀ f : L2R3, p0 t (p0 s f) = p0 (t + s) f
  hp0_adj : ∀ t : ℝ, ∀ f g : L2R3, inner ℂ (p0 t f) g = inner ℂ f (p0 (-t) g)
  hp0_cont : ∀ f : L2R3, Continuous (fun t : ℝ => p0 t f)
  hp0_int : ∀ {F : ℝ → L2R3} {E : Set ℝ}, IntegrableOn F E volume → IntegrableOn (fun s => p0 (-s) (F s)) E volume
  p2 : SchwartzMap R3 ℂ → ℝ → R3 → ℂ
  hp2_ae : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ), (p0 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] p2 ψ τ
  hp2_cont : ∀ ψ : SchwartzMap R3 ℂ, Continuous (uncurry (p2 ψ))
  hp2_bdd : ∀ ψ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 ψ τ x‖ ≤ B
  p7 : ℝ → R3 → ℝ
  hp7_cont : ∀ R : ℝ, Continuous (p7 R)
  hp7_nn : ∀ R x, 0 ≤ p7 R x
  hp7_le1 : ∀ R x, p7 R x ≤ 1
  hp7_one : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, ‖x‖ ≤ R → p7 R x = 1
  hp7_zero : ∀ {R : ℝ}, 0 < R → ∀ {x : R3}, 2 * R ≤ ‖x‖ → p7 R x = 0
  p6 : Fin 3 → ℝ → L2R3 →L[ℂ] L2R3
  hp6_ae : ∀ (j : Fin 3) (h : ℝ) (f : L2R3) (g : R3 → ℂ), (f : R3 → ℂ) =ᵐ[volume] g →
    ((p6 j h f : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => ((h⁻¹ : ℝ) : ℂ) * (g (x + h • single j 1) - g x)
  hp107 : ∀ (f : SchwartzMap R3 ℂ) (j : Fin 3) {h : ℝ}, 0 < h →
    ‖p6 j h (f.toLp 2 volume)‖ ^ 2 ≤ ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2
  hp182 : ∀ z w : ℂ, ‖(‖z‖ ^ 4 : ℂ) * z - (‖w‖ ^ 4 : ℂ) * w‖ ≤ 5 * (‖z‖ ^ 4 + ‖w‖ ^ 4) * ‖z - w‖
  hweak_gen : ∀ {a b τ₀ : ℝ}, a ≤ b → τ₀ ∈ Icc a b →
    ∀ (v : ℝ → R3 → ℂ) (vL2 : ℝ → L2R3) (M2 : ℝ),
      ContDiff ℝ ∞ (uncurry v) →
      (∀ t ∈ Icc a b, (vL2 t : R3 → ℂ) =ᵐ[volume] v t) →
      (∀ t ∈ Icc a b, ‖vL2 t‖ ≤ M2) →
      let F : ℝ → R3 → ℂ := fun t x => Complex.I * deriv (fun r => v r x) t + Δ (v t) x
      Continuous (uncurry F) →
      ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤ →
      ∀ t ∈ Icc a b, ∀ ψ : SchwartzMap R3 ℂ,
        inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)) =
          -Complex.I * ∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x
  C146 : ℝ
  Ch103 : ℝ
  Cr103 : ℝ
  Ch8 : ℝ
  Cr8 : ℝ
  Cemb : ℝ
  hC146_pos : 0 < C146
  hCh103_pos : 0 < Ch103
  hCr103_pos : 0 < Cr103
  hCh8_pos : 0 < Ch8
  hCr8_pos : 0 < Cr8
  hCemb_pos : 0 < Cemb
  hp146 : ∀ (E : Set ℝ), MeasurableSet E → ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
    ENNReal.ofReal ‖∫ s in E, p0 (-s) (F s)‖ ≤
      ENNReal.ofReal C146 * (∫⁻ s in E, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  hp68_103 : ∀ (D : ℝ), 0 < D → ∀ (f : L2R3),
    (∫⁻ t in Icc (-D) D, (p3 (10 / 3 : ℝ) (p0 t f)) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) ≤ ENNReal.ofReal Ch103 * ENNReal.ofReal ‖f‖
  hp76_103 : ∀ (D : ℝ), 0 < D → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-D) D) volume →
    (∫⁻ t in Icc (-D) D, (p3 (10 / 3 : ℝ) (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) ≤
      ENNReal.ofReal Cr103 * (∫⁻ s in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  hp68_8 : ∀ (D : ℝ), 0 < D → ∀ (f : L2R3),
    (∫⁻ t in Icc (-D) D, (p3 (12 / 5 : ℝ) (p0 t f)) ^ (8 : ℝ)) ^ (1 / (8 : ℝ)) ≤ ENNReal.ofReal Ch8 * ENNReal.ofReal ‖f‖
  hp76_8 : ∀ (D : ℝ), 0 < D → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-D) D) volume →
    (∫⁻ t in Icc (-D) D, (p3 (12 / 5 : ℝ) (p0 t (∫ s in (0 : ℝ)..t, p0 (-s) (F s)))) ^ (8 : ℝ)) ^ (1 / (8 : ℝ)) ≤
      ENNReal.ofReal Cr8 * (∫⁻ s in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖(F s : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  hsob : ∀ f : SchwartzMap R3 ℂ, ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6) ≤
    ENNReal.ofReal Cemb * (ENNReal.ofReal (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (single j 1)‖ ^ 2)) ^ (3 : ℝ)
  hpoinc : ∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G →
    (∀ h, ∀ᵐ y, ENNReal.ofReal ‖f (y + h) - f y‖ ≤ ENNReal.ofReal ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) →
    B8s f ≤ ENNReal.ofReal Cemb * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ)

private lemma u0_diff_quot_Nv_lt_top (ctx : H2Part1Ctx)
    {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0))
    (fS : ℝ → SchwartzMap R3 ℂ) (hfS : ∀ t, u0 t = fS t)
    {a b Mw : ℝ} (_hMw_nn : 0 ≤ Mw)
    (hgrad_bd : ∀ t ∈ Icc a b, ∀ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2 ≤ Mw ^ 2)
    (j : Fin 3) {h : ℝ} (hh : 0 < h) :
    (∫⁻ t in Icc a b, ∫⁻ y : R3,
      ENNReal.ofReal (‖((h⁻¹ : ℝ) : ℂ) * (u0 t (y + h • single j 1) - u0 t y)‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) < ⊤ := by
  set d : R3 := h • single j (1 : ℝ)
  let v : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (u0 t (x + d) - u0 t x)
  let vL2 : ℝ → L2R3 := fun t => ctx.p6 j h ((fS t).toLp 2 volume)
  have hv_cont : Continuous (uncurry v) :=
    continuous_const.mul ((hu0_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      hu0_cd.continuous)
  have hvL2_ae : ∀ t : ℝ, (vL2 t : R3 → ℂ) =ᵐ[volume] v t := fun t =>
    ctx.hp6_ae j h ((fS t).toLp 2 volume) (u0 t) (by rw [hfS t]; exact SchwartzMap.coeFn_toLp (fS t) 2 volume)
  have h2_bd : ∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ 2) ≤ ENNReal.ofReal (Mw ^ 2) := fun t ht => by
    have hcongr : ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ 2) =
        ∫⁻ y : R3, ENNReal.ofReal (‖(vL2 t : R3 → ℂ) y‖ ^ 2) :=
      lintegral_congr_ae ((hvL2_ae t).mono fun y hy => by dsimp only; rw [hy])
    rw [hcongr, lintegral_sq_eq_ofReal_norm_sq (vL2 t)]
    exact ENNReal.ofReal_le_ofReal ((ctx.hp107 (fS t) j hh).trans (hgrad_bd t ht j))
  have h6_bd : ∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ 6) ≤
      ENNReal.ofReal (128 * h⁻¹ ^ 6 * ctx.Cemb * (3 * Mw ^ 2) ^ 3) := fun t ht => by
    have hpt : ∀ y : R3, ENNReal.ofReal (‖v t y‖ ^ 6) ≤
        ENNReal.ofReal (64 * h⁻¹ ^ 6) * (ENNReal.ofReal (‖(fS t : R3 → ℂ) (y + d)‖ ^ 6) +
          ENNReal.ofReal (‖(fS t : R3 → ℂ) y‖ ^ 6)) := fun y => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖v t y‖ ≤ h⁻¹ * (‖(fS t : R3 → ℂ) (y + d)‖ + ‖(fS t : R3 → ℂ) y‖) := by
        dsimp only [v]; rw [hfS t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh.le)
      have h2 : (‖(fS t : R3 → ℂ) (y + d)‖ + ‖(fS t : R3 → ℂ) y‖) ^ 6 ≤
          64 * (‖(fS t : R3 → ℂ) (y + d)‖ ^ 6 + ‖(fS t : R3 → ℂ) y‖ ^ 6) := by
        set x₁ := ‖(fS t : R3 → ℂ) (y + d)‖; set x₂ := ‖(fS t : R3 → ℂ) y‖
        have hx₁ : 0 ≤ x₁ := norm_nonneg _; have hx₂ : 0 ≤ x₂ := norm_nonneg _
        rcases le_total x₁ x₂ with h12 | h21
        · calc (x₁ + x₂) ^ 6 ≤ (2 * x₂) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
            _ = 64 * x₂ ^ 6 := by ring
            _ ≤ 64 * (x₁ ^ 6 + x₂ ^ 6) := by nlinarith [pow_nonneg hx₁ 6]
        · calc (x₁ + x₂) ^ 6 ≤ (2 * x₁) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
            _ = 64 * x₁ ^ 6 := by ring
            _ ≤ 64 * (x₁ ^ 6 + x₂ ^ 6) := by nlinarith [pow_nonneg hx₂ 6]
      calc ‖v t y‖ ^ 6 ≤ (h⁻¹ * (‖(fS t : R3 → ℂ) (y + d)‖ + ‖(fS t : R3 → ℂ) y‖)) ^ 6 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 6
        _ = h⁻¹ ^ 6 * (‖(fS t : R3 → ℂ) (y + d)‖ + ‖(fS t : R3 → ℂ) y‖) ^ 6 := by ring
        _ ≤ h⁻¹ ^ 6 * (64 * (‖(fS t : R3 → ℂ) (y + d)‖ ^ 6 + ‖(fS t : R3 → ℂ) y‖ ^ 6)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 64 * h⁻¹ ^ 6 * (‖(fS t : R3 → ℂ) (y + d)‖ ^ 6 + ‖(fS t : R3 → ℂ) y‖ ^ 6) := by ring
    have hm_sh : Measurable (fun y : R3 => ENNReal.ofReal (‖(fS t : R3 → ℂ) (y + d)‖ ^ 6)) :=
      ENNReal.continuous_ofReal.measurable.comp (((fS t).continuous.comp (continuous_id.add continuous_const)).norm.pow 6).measurable
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_sh,
      lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖(fS t : R3 → ℂ) y‖ ^ 6)) d, ← two_mul, ← mul_assoc]
    have h2m : ENNReal.ofReal (64 * h⁻¹ ^ 6) * 2 = ENNReal.ofReal (128 * h⁻¹ ^ 6) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [h2m]
    have hsum_le : ∑ k : Fin 3, ∫ y : R3, ‖fderiv ℝ (fS t : R3 → ℂ) y (single k 1)‖ ^ 2 ≤ 3 * Mw ^ 2 := by
      have := Finset.sum_le_sum (s := Finset.univ) fun k _ => hgrad_bd t ht k
      simpa using this
    have h6f : ∫⁻ y : R3, ENNReal.ofReal (‖(fS t : R3 → ℂ) y‖ ^ 6) ≤ ENNReal.ofReal (ctx.Cemb * (3 * Mw ^ 2) ^ 3) := by
      refine (ctx.hsob (fS t)).trans ?_
      rw [ENNReal.ofReal_mul ctx.hCemb_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show (3 * Mw ^ 2) ^ 3 = (3 * Mw ^ 2) ^ (3 : ℝ) by norm_cast,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsum_le) (by norm_num)
    refine (mul_le_mul_of_nonneg_left h6f (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hCemb_nn : 0 ≤ ctx.Cemb := ctx.hCemb_pos.le
  set Cunif : ℝ := (Mw ^ 2) ^ (2 / 3 : ℝ) * (128 * h⁻¹ ^ 6 * ctx.Cemb * (3 * Mw ^ 2) ^ 3) ^ (1 / 3 : ℝ)
  have h103_t : ∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ (10 / 3 : ℝ)) ≤ ENNReal.ofReal Cunif := fun t ht => by
    have hvm : Measurable (v t) := (hv_cont.comp (continuous_const.prodMk continuous_id)).measurable
    refine (holder_L103_L2_L6 hvm).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (h2_bd t ht) (by norm_num))
      (ENNReal.rpow_le_rpow (h6_bd t ht) (by norm_num))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
  have htot : ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ (10 / 3 : ℝ)) ≤
      ENNReal.ofReal Cunif * volume (Icc a b) := by
    refine (setLIntegral_mono' measurableSet_Icc h103_t).trans ?_
    rw [setLIntegral_const]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lt_of_le_of_lt htot (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top)).ne

private lemma u0_diff_quot_strichartz_step (ctx : H2Part1Ctx)
    {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0))
    (fS : ℝ → SchwartzMap R3 ℂ) (hfS : ∀ t, u0 t = fS t)
    {a b τ₀ Mw : ℝ} (hab : a ≤ b) (hτ₀ : τ₀ ∈ Icc a b) (hMw_nn : 0 ≤ Mw)
    (hgrad_bd : ∀ t ∈ Icc a b, ∀ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2 ≤ Mw ^ 2)
    (hL10 : L10 a b u0 ≤ ENNReal.ofReal ((1 / (40 * ctx.Cr103 + 1)) ^ (5 / 2 : ℝ)))
    (hEres : Eres a b u0 ≤ ENNReal.ofReal 1)
    (j : Fin 3) {h : ℝ} (hh : 0 < h) :
    let d : R3 := h • single j (1 : ℝ)
    let v : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (u0 t (x + d) - u0 t x)
    let α : ℝ := 20 / (40 * ctx.Cr103 + 1)
    let A_L2 : ℝ := 1 + 2 * ctx.C146 * α * ctx.Ch103
    let B_L2 : ℝ := ctx.C146 * (2 * α * ctx.Cr103 + 1)
    let A_8 : ℝ := ctx.Ch8 + 2 * ctx.Cr8 * α * ctx.Ch103
    let B_8 : ℝ := ctx.Cr8 * (2 * α * ctx.Cr103 + 1)
    let initN : ℝ := Real.sqrt (∫ x : R3, ‖fderiv ℝ (fS τ₀ : R3 → ℂ) x (single j 1)‖ ^ 2)
    (∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ 2) ≤ ENNReal.ofReal ((A_L2 * initN + B_L2) ^ 2)) ∧
    ∫⁻ t in Icc a b, (∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
      ENNReal.ofReal ((A_8 * initN + B_8) ^ 8) := by
  have hC146_pos := ctx.hC146_pos
  have hCh103_pos := ctx.hCh103_pos
  have hCr103_pos := ctx.hCr103_pos
  have hCh8_pos := ctx.hCh8_pos
  have hCr8_pos := ctx.hCr8_pos
  set d : R3 := h • single j (1 : ℝ)
  set η : ℝ := (1 / (40 * ctx.Cr103 + 1)) ^ (5 / 2 : ℝ)
  set α : ℝ := 20 / (40 * ctx.Cr103 + 1)
  have hα_pos : 0 < α := by positivity
  have hη_rpow : 20 * η ^ (2 / 5 : ℝ) = α := by
    dsimp only [η, α]
    rw [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have hCr_α : ctx.Cr103 * α ≤ 1 / 2 := by
    dsimp only [α]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  let v : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (u0 t (x + d) - u0 t x)
  let u0L2 : ℝ → L2R3 := fun t => (fS t).toLp 2 volume
  let vL2 : ℝ → L2R3 := fun t => ctx.p6 j h (u0L2 t)
  obtain ⟨hres_cd, hdiff_props⟩ := res_contDiff_and_diff_quot_pde hu0_cd
  obtain ⟨hv_cd, hpde⟩ := hdiff_props j h
  have hvL2_ae : ∀ t : ℝ, (vL2 t : R3 → ℂ) =ᵐ[volume] v t := fun t =>
    ctx.hp6_ae j h (u0L2 t) (u0 t) (by rw [hfS t]; exact SchwartzMap.coeFn_toLp (fS t) 2 volume)
  have hvL2_norm_le : ∀ t ∈ Icc a b, ‖vL2 t‖ ≤ Mw := fun t ht => by
    have hsq := (ctx.hp107 (fS t) j hh).trans (hgrad_bd t ht j)
    nlinarith [norm_nonneg (vL2 t)]
  have hinit_le : ‖vL2 τ₀‖ ≤ Real.sqrt (∫ x : R3, ‖fderiv ℝ (fS τ₀ : R3 → ℂ) x (single j 1)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (vL2 τ₀))]
    exact Real.sqrt_le_sqrt (ctx.hp107 (fS τ₀) j hh)
  set Nv : ℝ≥0∞ := (∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ)
  have hNv_lt_top : Nv < ⊤ := u0_diff_quot_Nv_lt_top ctx hu0_cd fS hfS hMw_nn hgrad_bd j hh
  let F : ℝ → R3 → ℂ := fun t x => Complex.I * deriv (fun r => v r x) t + Δ (v t) x
  let F1 : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (((‖u0 t (x + d)‖ ^ 4 : ℝ) : ℂ) * u0 t (x + d) -
    ((‖u0 t x‖ ^ 4 : ℝ) : ℂ) * u0 t x)
  let F2 : ℝ → R3 → ℂ := fun t x => ((h⁻¹ : ℝ) : ℂ) * (Res u0 t (x + d) - Res u0 t x)
  have hF_eq : ∀ t x, F t x = F1 t x + F2 t x := fun t x => by
    dsimp only [F, F1, F2]; rw [hpde t x]; ring
  have hF1_cont : Continuous (uncurry F1) :=
    continuous_const.mul ((((Complex.continuous_ofReal.comp ((hu0_cd.continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm.pow 4)).mul
      (hu0_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))).sub
      ((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul hu0_cd.continuous))
  have hF2_cont : Continuous (uncurry F2) :=
    continuous_const.mul ((hres_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      hres_cd.continuous)
  have hF_cont : Continuous (uncurry F) := by
    have heq : uncurry F = fun p => uncurry F1 p + uncurry F2 p := by ext ⟨t, x⟩; exact hF_eq t x
    rw [heq]; exact hF1_cont.add hF2_cont
  set NF : ℝ≥0∞ := (∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  have hNF_le : NF ≤ ENNReal.ofReal α * Nv + ENNReal.ofReal 1 := by
    let μI : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
    have hprod_eq : ∀ (g : ℝ × R3 → ℝ≥0∞), Measurable g →
        ∫⁻ t in Icc a b, ∫⁻ x : R3, g (t, x) = ∫⁻ p : ℝ × R3, g p ∂μI := fun g hg =>
      (lintegral_prod g hg.aemeasurable).symm
    have htri : NF ≤ (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖F1 p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI) ^ (7 / 10 : ℝ) +
        (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖F2 p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI) ^ (7 / 10 : ℝ) := by
      have hm1 : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖F1 p.1 p.2‖) μI :=
        (ENNReal.continuous_ofReal.measurable.comp hF1_cont.norm.measurable).aemeasurable
      have hm2 : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖F2 p.1 p.2‖) μI :=
        (ENNReal.continuous_ofReal.measurable.comp hF2_cont.norm.measurable).aemeasurable
      have hmink := ENNReal.lintegral_Lp_add_le hm1 hm2 (by norm_num : (1 : ℝ) ≤ 10 / 7)
      have hrew : ∀ (G : ℝ → R3 → ℂ), (∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖G p.1 p.2‖) ^ (10 / 7 : ℝ) ∂μI) ^ (1 / (10 / 7 : ℝ)) =
          (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI) ^ (7 / 10 : ℝ) := fun G => by
        rw [show (1 / (10 / 7 : ℝ)) = (7 / 10 : ℝ) by norm_num]
        congr 1; exact lintegral_congr fun p => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
      rw [hrew F1, hrew F2, show (1 / (10 / 7 : ℝ)) = (7 / 10 : ℝ) by norm_num] at hmink
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num)).trans hmink
      rw [hprod_eq (fun p => ENNReal.ofReal (‖F p.1 p.2‖ ^ (10 / 7 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hF_cont.norm.measurable.pow_const _))]
      refine lintegral_mono fun p => ?_
      rw [hF_eq p.1 p.2, Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by norm_num))
    have hF1_bd : (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖F1 p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI) ^ (7 / 10 : ℝ) ≤
        ENNReal.ofReal α * Nv := by
      rw [← hprod_eq (fun p => ENNReal.ofReal (‖F1 p.1 p.2‖ ^ (10 / 7 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hF1_cont.norm.measurable.pow_const _))]
      have hnl := nonlin_diff_quot_L107_le (a := a) (b := b) hh j hu0_cd.continuous.measurable ctx.hp182
      refine hnl.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hL := ENNReal.rpow_le_rpow hL10 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hL
      refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num), hη_rpow]
    have hF2_bd : (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖F2 p.1 p.2‖ ^ (10 / 7 : ℝ)) ∂μI) ^ (7 / 10 : ℝ) ≤ ENNReal.ofReal 1 := by
      rw [← hprod_eq (fun p => ENNReal.ofReal (‖F2 p.1 p.2‖ ^ (10 / 7 : ℝ)))
        (ENNReal.continuous_ofReal.measurable.comp (hF2_cont.norm.measurable.pow_const _))]
      have hdq := diff_quot_L107_le (a := a) (b := b) hh j (hres_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      have hsum_le1 : (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3,
          ENNReal.ofReal (‖fderiv ℝ (Res u0 t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ≤ ENNReal.ofReal 1 := by
        have h1 := ENNReal.rpow_le_rpow hEres (by norm_num : (0 : ℝ) ≤ 5 / 28)
        dsimp only [Eres] at h1
        rw [← ENNReal.rpow_mul, show (28 / 5 : ℝ) * (5 / 28 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_one, ENNReal.one_rpow] at h1
        simpa only [ENNReal.ofReal_one] using h1
      have hj_le1 : ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (Res u0 t) y (single j 1)‖ ^ (10 / 7 : ℝ)) ≤
          ENNReal.ofReal 1 :=
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans hsum_le1
      have hpow := ENNReal.rpow_le_rpow (hdq.trans hj_le1) (by norm_num : (0 : ℝ) ≤ 7 / 10)
      simpa only [ENNReal.ofReal_one, ENNReal.one_rpow] using hpow
    exact htri.trans (add_le_add hF1_bd hF2_bd)
  have hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖F s x‖ ^ (10 / 7 : ℝ)) < ⊤ := by
    have hNF_lt : NF < ⊤ := lt_of_le_of_lt hNF_le (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNv_lt_top, ENNReal.ofReal_lt_top⟩)
    have h1 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 7) hNF_lt.ne
    dsimp only [NF] at h1
    rwa [← ENNReal.rpow_mul, show (7 / 10 : ℝ) * (10 / 7 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h1
  have hweak := ctx.hweak_gen hab hτ₀ v vL2 Mw hv_cd (fun t _ => hvL2_ae t) hvL2_norm_le hF_cont hF_fin
  obtain ⟨hL2_raw, h103_raw⟩ := duhamel_strichartz_from_weak ctx.p0 ctx.hp0_add ctx.hp0_adj ctx.hp0_cont ctx.hp0_int
    ctx.p2 ctx.hp2_ae ctx.hp2_cont ctx.hp2_bdd ctx.p7 ctx.hp7_cont ctx.hp7_nn ctx.hp7_le1 ctx.hp7_one ctx.hp7_zero
    hC146_pos ctx.hp146 (by norm_num) (by norm_num) hCh103_pos hCr103_pos ctx.hp68_103 ctx.hp76_103
    hab hτ₀ vL2 F hF_cont hF_fin hweak
  have hNv_eq : (∫⁻ t in Icc a b, (p3 (10 / 3 : ℝ) (vL2 t)) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) = Nv := by
    rw [show (1 / (10 / 3 : ℝ)) = (3 / 10 : ℝ) by norm_num]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [p3_congr_ae (hvL2_ae t), ← ENNReal.rpow_mul, show (1 / (10 / 3 : ℝ)) * (10 / 3 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one]
  rw [hNv_eq] at h103_raw
  have hNv_bd : Nv ≤ ENNReal.ofReal (2 * ctx.Ch103 * ‖vL2 τ₀‖ + 2 * ctx.Cr103) := by
    have hstep : Nv ≤ ENNReal.ofReal (ctx.Ch103 * ‖vL2 τ₀‖ + ctx.Cr103) + ENNReal.ofReal (1 / 2) * Nv := by
      refine h103_raw.trans ?_
      have h1 : ENNReal.ofReal ctx.Cr103 * NF ≤ ENNReal.ofReal (1 / 2) * Nv + ENNReal.ofReal ctx.Cr103 := by
        refine (mul_le_mul_of_nonneg_left hNF_le (by positivity)).trans ?_
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hCr103_pos.le, ENNReal.ofReal_one, mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCr_α) (by positivity)) le_rfl
      refine (add_le_add le_rfl h1).trans_eq ?_
      rw [← ENNReal.ofReal_mul hCh103_pos.le, ENNReal.ofReal_add (by positivity) hCr103_pos.le]
      abel
    have hne : ENNReal.ofReal (ctx.Ch103 * ‖vL2 τ₀‖ + ctx.Cr103) + ENNReal.ofReal (1 / 2) * Nv ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNv_lt_top⟩).ne
    have hto := ENNReal.toReal_mono hne hstep
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNv_lt_top).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)] at hto
    rw [← ENNReal.ofReal_toReal hNv_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hNF_bd : NF ≤ ENNReal.ofReal (2 * α * ctx.Ch103 * ‖vL2 τ₀‖ + (2 * α * ctx.Cr103 + 1)) := by
    refine hNF_le.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hNv_bd (by positivity)) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul hα_pos.le, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    congr 1; ring
  obtain ⟨_, h8_raw⟩ := duhamel_strichartz_from_weak ctx.p0 ctx.hp0_add ctx.hp0_adj ctx.hp0_cont ctx.hp0_int
    ctx.p2 ctx.hp2_ae ctx.hp2_cont ctx.hp2_bdd ctx.p7 ctx.hp7_cont ctx.hp7_nn ctx.hp7_le1 ctx.hp7_one ctx.hp7_zero
    hC146_pos ctx.hp146 (by norm_num) (by norm_num) hCh8_pos hCr8_pos ctx.hp68_8 ctx.hp76_8
    hab hτ₀ vL2 F hF_cont hF_fin hweak
  set initN : ℝ := Real.sqrt (∫ x : R3, ‖fderiv ℝ (fS τ₀ : R3 → ℂ) x (single j 1)‖ ^ 2)
  have hinitN_nn : 0 ≤ initN := Real.sqrt_nonneg _
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht_le : ENNReal.ofReal ‖vL2 t‖ ≤
        ENNReal.ofReal ((1 + 2 * ctx.C146 * α * ctx.Ch103) * initN + ctx.C146 * (2 * α * ctx.Cr103 + 1)) := by
      refine (hL2_raw t ht).trans ?_
      refine (add_le_add (ENNReal.ofReal_le_ofReal hinit_le) (mul_le_mul_of_nonneg_left hNF_bd (by positivity))).trans ?_
      rw [← ENNReal.ofReal_mul hC146_pos.le, ← ENNReal.ofReal_add hinitN_nn (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * ctx.C146 * α * ctx.Ch103 * ‖vL2 τ₀‖ ≤ 2 * ctx.C146 * α * ctx.Ch103 * initN :=
        mul_le_mul_of_nonneg_left hinit_le (by positivity)
      linarith
    have hcongr : ∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ 2) =
        ∫⁻ y : R3, ENNReal.ofReal (‖(vL2 t : R3 → ℂ) y‖ ^ 2) :=
      lintegral_congr_ae ((hvL2_ae t).mono fun y hy => by dsimp only; rw [hy])
    rw [hcongr, lintegral_sq_eq_ofReal_norm_sq (vL2 t)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ht_le) 2)
  · have h8_eq : (∫⁻ t in Icc a b, (p3 (12 / 5 : ℝ) (vL2 t)) ^ (8 : ℝ)) =
        ∫⁻ t in Icc a b, (∫⁻ y : R3, ENNReal.ofReal (‖v t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [p3_congr_ae (hvL2_ae t), ← ENNReal.rpow_mul, show (1 / (12 / 5 : ℝ)) * (8 : ℝ) = 10 / 3 by norm_num]
    have h8_le : (∫⁻ t in Icc a b, (p3 (12 / 5 : ℝ) (vL2 t)) ^ (8 : ℝ)) ^ (1 / (8 : ℝ)) ≤
        ENNReal.ofReal ((ctx.Ch8 + 2 * ctx.Cr8 * α * ctx.Ch103) * initN + ctx.Cr8 * (2 * α * ctx.Cr103 + 1)) := by
      refine h8_raw.trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hinit_le) (by positivity))
        (mul_le_mul_of_nonneg_left hNF_bd (by positivity))).trans ?_
      rw [← ENNReal.ofReal_mul hCh8_pos.le, ← ENNReal.ofReal_mul hCr8_pos.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * ctx.Cr8 * α * ctx.Ch103 * ‖vL2 τ₀‖ ≤ 2 * ctx.Cr8 * α * ctx.Ch103 * initN :=
        mul_le_mul_of_nonneg_left hinit_le (by positivity)
      linarith
    have hpow := ENNReal.rpow_le_rpow h8_le (by norm_num : (0 : ℝ) ≤ 8)
    rw [← ENNReal.rpow_mul, show (1 / (8 : ℝ)) * (8 : ℝ) = 1 by norm_num, ENNReal.rpow_one, h8_eq,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast] at hpow
    exact hpow

private lemma u0_B8s_from_grad_12_5 (ctx : H2Part1Ctx) {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0)) (t : ℝ) :
    B8s (u0 t) ≤ ENNReal.ofReal (ctx.Cemb * ((3 : ℝ) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ) * (3 : ℝ) ^ (10 / 3 : ℝ)) *
      ∑ j : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := by
  have hCemb_pos := ctx.hCemb_pos
  have hut : ContDiff ℝ 1 (u0 t) := (hu0_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
  let Gt : R3 → ℝ≥0∞ := fun y => ∑ j : Fin 3, ENNReal.ofReal ‖fderiv ℝ (u0 t) y (single j 1)‖
  have hGt_m : Measurable Gt := Finset.measurable_sum _ fun j _ =>
    ENNReal.continuous_ofReal.measurable.comp
      (((hut.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.measurable)
  have hpt := ctx.hpoinc (u0 t) Gt hut.continuous.measurable hGt_m fun h =>
    Eventually.of_forall fun y => mvt_grad_lintegral hut h y
  refine hpt.trans ?_
  have h1 : ∫⁻ y : R3, (Gt y) ^ (12 / 5 : ℝ) ≤ ENNReal.ofReal ((3 : ℝ) ^ (12 / 5 : ℝ)) *
      ∑ j : Fin 3, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ)) := by
    have hm_j : ∀ j : Fin 3, Measurable (fun y : R3 => ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) := fun j =>
      ENNReal.continuous_ofReal.measurable.comp
        ((((hut.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.measurable).pow_const _)
    rw [← lintegral_finsetSum _ fun j _ => hm_j j, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    refine (ennreal_sum3_rpow_le (by norm_num : (0 : ℝ) ≤ 12 / 5) _).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 10 / 3)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h2
  have h3 := ennreal_sum3_rpow_le (by norm_num : (0 : ℝ) ≤ 10 / 3)
    (fun j : Fin 3 => ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ)))
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCemb_pos.le, ← ENNReal.ofReal_mul (by positivity)]

private lemma u0_diff_quot_tendsto {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0))
    (j : Fin 3) (t : ℝ) (y : R3) :
    Tendsto (fun n : ℕ =>
      let hn : ℝ := 1 / ((n : ℝ) + 1)
      ((hn⁻¹ : ℝ) : ℂ) * (u0 t (y + hn • single j 1) - u0 t y)) atTop
      (𝓝 (fderiv ℝ (u0 t) y (single j 1))) := by
  have hut : ContDiff ℝ 1 (u0 t) := (hu0_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
  have hline : HasDerivAt (fun r : ℝ => y + r • single j (1 : ℝ)) (single j (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (single j (1 : ℝ)) |>.const_add y
  have hfd : HasFDerivAt (u0 t) (fderiv ℝ (u0 t) y) (y + (0 : ℝ) • single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact (hut.differentiable (by norm_num) y).hasFDerivAt
  have hder : HasDerivAt (fun r : ℝ => u0 t (y + r • single j (1 : ℝ))) (fderiv ℝ (u0 t) y (single j 1)) 0 :=
    hfd.comp_hasDerivAt 0 hline
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hder
  have hhn_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
  have hcomp := hsl.comp hhn_lim
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_def, zero_add, zero_smul, add_zero, Complex.real_smul]

private lemma u0_grad_12_5_fatou {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0))
    {a b : ℝ} {B : ℝ≥0∞} (j : Fin 3)
    (hstep : ∀ n : ℕ,
      let hn : ℝ := 1 / ((n : ℝ) + 1)
      ∫⁻ t in Icc a b, (∫⁻ y : R3,
        ENNReal.ofReal (‖((hn⁻¹ : ℝ) : ℂ) * (u0 t (y + hn • single j 1) - u0 t y)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤ B) :
    ∫⁻ t in Icc a b, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤ B := by
  let F_n : ℕ → ℝ → R3 → ℂ := fun n t y =>
    (((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (u0 t (y + (1 / ((n : ℝ) + 1)) • single j 1) - u0 t y)
  have hFn_cont : ∀ n : ℕ, Continuous (uncurry (F_n n)) := fun n =>
    continuous_const.mul ((hu0_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      hu0_cd.continuous)
  have hm_t : ∀ n : ℕ, Measurable (fun t : ℝ =>
      (∫⁻ y : R3, ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) := fun n =>
    ((ENNReal.continuous_ofReal.measurable.comp ((hFn_cont n).norm.measurable.pow_const _)).lintegral_prod_right').pow_const _
  have hpt_t : ∀ t : ℝ, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
      atTop.liminf (fun n : ℕ => (∫⁻ y : R3, ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) := fun t => by
    have hm_y : ∀ n : ℕ, Measurable (fun y : R3 => ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) := fun n =>
      ENNReal.continuous_ofReal.measurable.comp
        (((hFn_cont n).comp (continuous_const.prodMk continuous_id)).norm.measurable.pow_const _)
    have hpt_y : ∀ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ)) ≤
        atTop.liminf (fun n : ℕ => ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) := fun y => by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ)))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num)))).tendsto _).comp
          (u0_diff_quot_tendsto hu0_cd j t y)
      rw [hlim.liminf_eq]
    have hinner : ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ)) ≤
        atTop.liminf (fun n : ℕ => ∫⁻ y : R3, ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) :=
      (lintegral_mono hpt_y).trans (lintegral_liminf_le hm_y)
    have hpow := ENNReal.rpow_le_rpow hinner (by norm_num : (0 : ℝ) ≤ 10 / 3)
    refine hpow.trans_eq ?_
    exact Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (10 / 3 : ℝ))
      (fun _ _ hxy => ENNReal.rpow_le_rpow hxy (by norm_num))
      (fun n => ∫⁻ y : R3, ENNReal.ofReal (‖F_n n t y‖ ^ (12 / 5 : ℝ))) ENNReal.continuous_rpow_const.continuousAt
  exact (setLIntegral_mono' measurableSet_Icc fun t _ => hpt_t t).trans
    ((lintegral_liminf_le hm_t).trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently))

private lemma u0_grad_bd_from_w {u0 : ℝ → R3 → ℂ} (fS : ℝ → SchwartzMap R3 ℂ) (hfS : ∀ t, u0 t = fS t)
    (w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ)) (hw : ∀ t, ∀ᵐ y, fderiv ℝ (u0 t) y = w t y) (a b : ℝ) :
    ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ t ∈ Icc a b, ∀ j : Fin 3,
      ∫ y : R3, ‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2 ≤ Mw ^ 2 := by
  obtain ⟨Mw0, hMw0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) w.continuous.continuousOn
  refine ⟨max Mw0 0, le_max_right _ _, fun t ht j => ?_⟩
  have hint : Integrable (fun y : R3 => ‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2) volume :=
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (fS t))).memLp 2 volume).norm.integrable_sq
  have hle_enn : ENNReal.ofReal (∫ y : R3, ‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2) ≤ ENNReal.ofReal ((max Mw0 0) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    have hae : ∀ᵐ y : R3, ENNReal.ofReal (‖fderiv ℝ (fS t : R3 → ℂ) y (single j 1)‖ ^ 2) ≤
        ENNReal.ofReal (‖(w t : R3 → R3 →L[ℝ] ℂ) y‖ ^ 2) := (hw t).mono fun y hy => by
      rw [← hfS t, hy]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      have h1 := ((w t : R3 → R3 →L[ℝ] ℂ) y).le_opNorm (single j (1 : ℝ))
      simpa [PiLp.norm_single] using h1
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_sq_eq_ofReal_norm_sq (w t)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hMw0 t ht).trans (le_max_left _ _)) 2)
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle_enn

private lemma u0_grad_sq_fatou {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0))
    (fS : ℝ → SchwartzMap R3 ℂ) (hfS : ∀ t, u0 t = fS t)
    {t M : ℝ} (hM : 0 ≤ M) (j : Fin 3)
    (hstep : ∀ n : ℕ,
      let hn : ℝ := 1 / ((n : ℝ) + 1)
      ∫⁻ y : R3, ENNReal.ofReal (‖((hn⁻¹ : ℝ) : ℂ) * (u0 t (y + hn • single j 1) - u0 t y)‖ ^ 2) ≤ ENNReal.ofReal M) :
    ∫ y : R3, ‖fderiv ℝ (u0 t) y (single j 1)‖ ^ 2 ≤ M := by
  have hint : Integrable (fun y : R3 => ‖fderiv ℝ (u0 t) y (single j 1)‖ ^ 2) volume := by
    rw [hfS t]
    exact ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (fS t))).memLp 2 volume).norm.integrable_sq
  rw [← ENNReal.ofReal_le_ofReal_iff hM,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  have hm_n : ∀ n : ℕ, Measurable (fun y : R3 =>
      ENNReal.ofReal (‖(((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (u0 t (y + (1 / ((n : ℝ) + 1)) • single j 1) - u0 t y)‖ ^ 2)) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.mul ((hu0_cd.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
        (hu0_cd.continuous.comp (continuous_const.prodMk continuous_id)))).norm.pow 2).measurable
  have hpt : ∀ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ 2) ≤
      atTop.liminf (fun n : ℕ =>
        ENNReal.ofReal (‖(((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (u0 t (y + (1 / ((n : ℝ) + 1)) • single j 1) - u0 t y)‖ ^ 2)) := fun y => by
    have hlim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (‖(((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (u0 t (y + (1 / ((n : ℝ) + 1)) • single j 1) - u0 t y)‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ 2))) :=
      ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).tendsto _).comp (u0_diff_quot_tendsto hu0_cd j t y)
    rw [hlim.liminf_eq]
  exact (lintegral_mono hpt).trans ((lintegral_liminf_le hm_n).trans
    (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently))

private lemma u0_grad_12_5_measurable {u0 : ℝ → R3 → ℂ} (hu0_cd : ContDiff ℝ ∞ (uncurry u0)) (j : Fin 3) :
    Measurable (fun t : ℝ =>
      (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) := by
  have hfd_cont : Continuous (fun p : ℝ × R3 => fderiv ℝ (u0 p.1) p.2 (single j 1)) := by
    have heq : (fun p : ℝ × R3 => fderiv ℝ (u0 p.1) p.2 (single j 1)) =
        fun p : ℝ × R3 => fderiv ℝ (uncurry u0) p (0, single j 1) := by
      ext ⟨t, y⟩
      have h1 : HasFDerivAt (fun z : R3 => (t, z)) (ContinuousLinearMap.inr ℝ ℝ R3) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have h2 : HasFDerivAt (uncurry u0) (fderiv ℝ (uncurry u0) (t, y)) (t, y) :=
        (hu0_cd.differentiable (by simp) (t, y)).hasFDerivAt
      change fderiv ℝ (uncurry u0 ∘ fun z => (t, z)) y (single j 1) = _
      rw [(h2.comp y h1).fderiv]; rfl
    rw [heq]
    exact (hu0_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((ENNReal.continuous_ofReal.measurable.comp (hfd_cont.norm.measurable.pow_const _)).lintegral_prod_right').pow_const _

private lemma real_pow8_add_sqrt_le {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    (A * Real.sqrt (2 * K) + B) ^ 8 ≤ 2 ^ 12 * A ^ 8 * K ^ 4 + 2 ^ 8 * B ^ 8 := by
  set x₁ : ℝ := A * Real.sqrt (2 * K)
  have hx₁ : 0 ≤ x₁ := mul_nonneg hA (Real.sqrt_nonneg _)
  have hx₁_8 : x₁ ^ 8 = 16 * A ^ 8 * K ^ 4 := by
    have hsq2 : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by linarith)
    calc x₁ ^ 8 = A ^ 8 * (Real.sqrt (2 * K) ^ 2) ^ 4 := by dsimp only [x₁]; ring
      _ = A ^ 8 * (2 * K) ^ 4 := by rw [hsq2]
      _ = 16 * A ^ 8 * K ^ 4 := by ring
  have hsplit : (x₁ + B) ^ 8 ≤ 2 ^ 8 * (x₁ ^ 8 + B ^ 8) := by
    rcases le_total x₁ B with h12 | h21
    · calc (x₁ + B) ^ 8 ≤ (2 * B) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
        _ = 2 ^ 8 * B ^ 8 := by ring
        _ ≤ 2 ^ 8 * (x₁ ^ 8 + B ^ 8) := by nlinarith [pow_nonneg hx₁ 8]
    · calc (x₁ + B) ^ 8 ≤ (2 * x₁) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
        _ = 2 ^ 8 * x₁ ^ 8 := by ring
        _ ≤ 2 ^ 8 * (x₁ ^ 8 + B ^ 8) := by nlinarith [pow_nonneg hB 8]
  rw [hx₁_8] at hsplit
  linarith

private lemma u0_short_step_bounds (ctx : H2Part1Ctx) :
    ∃ η > (0 : ℝ), ∃ K1 K2 K3 K4 : ℝ, 0 < K1 ∧ 0 < K2 ∧ 0 < K3 ∧ 0 < K4 ∧
      ∀ (u0 : ℝ → R3 → ℂ),
        ContDiff ℝ ∞ (uncurry u0) →
        (∀ t, ∃ f : SchwartzMap R3 ℂ, u0 t = f) →
        (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u0 t) y = w t y) →
        ∀ {a b τ₀ : ℝ}, a ≤ b → τ₀ ∈ Icc a b →
          L10 a b u0 ≤ ENNReal.ofReal η → Eres a b u0 ≤ ENNReal.ofReal 1 →
          (∀ t ∈ Icc a b, kin (u0 t) ≤ K1 * kin (u0 τ₀) + K2) ∧
          B8 a b u0 ≤ ENNReal.ofReal (K3 * (kin (u0 τ₀)) ^ 4 + K4) := by
  have hC146_pos := ctx.hC146_pos
  have hCh103_pos := ctx.hCh103_pos
  have hCr103_pos := ctx.hCr103_pos
  have hCh8_pos := ctx.hCh8_pos
  have hCr8_pos := ctx.hCr8_pos
  have hCemb_pos := ctx.hCemb_pos
  let η : ℝ := (1 / (40 * ctx.Cr103 + 1)) ^ (5 / 2 : ℝ)
  let α : ℝ := 20 / (40 * ctx.Cr103 + 1)
  let A_L2 : ℝ := 1 + 2 * ctx.C146 * α * ctx.Ch103
  let B_L2 : ℝ := ctx.C146 * (2 * α * ctx.Cr103 + 1)
  let A_8 : ℝ := ctx.Ch8 + 2 * ctx.Cr8 * α * ctx.Ch103
  let B_8 : ℝ := ctx.Cr8 * (2 * α * ctx.Cr103 + 1)
  let C3 : ℝ := ctx.Cemb * ((3 : ℝ) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ) * (3 : ℝ) ^ (10 / 3 : ℝ)
  have hA8_pos : 0 < A_8 := by positivity
  have hB8_pos : 0 < B_8 := by positivity
  have hC3_pos : 0 < C3 := by positivity
  refine ⟨η, by positivity, 6 * A_L2 ^ 2, 3 * B_L2 ^ 2, C3 * 3 * (2 ^ 12 * A_8 ^ 8), C3 * 3 * (2 ^ 8 * B_8 ^ 8),
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro u0 hu0_cd hu0_s ⟨w, hw⟩ a b τ₀ hab hτ₀ hL10 hEres
  choose fS hfS using hu0_s
  obtain ⟨Mw, hMw_nn, hgrad_bd⟩ := u0_grad_bd_from_w fS hfS w hw a b
  have hkin_nn : 0 ≤ kin (u0 τ₀) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hinit_le_kin : ∀ j : Fin 3,
      Real.sqrt (∫ x : R3, ‖fderiv ℝ (fS τ₀ : R3 → ℂ) x (single j 1)‖ ^ 2) ≤ Real.sqrt (2 * kin (u0 τ₀)) := fun j => by
    refine Real.sqrt_le_sqrt ?_
    have h1 := Finset.single_le_sum
      (f := fun k : Fin 3 => ∫ x : R3, ‖fderiv ℝ (fS τ₀ : R3 → ℂ) x (single k 1)‖ ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    dsimp only [kin]; rw [hfS τ₀]; linarith
  have hstep_n : ∀ (j : Fin 3) (n : ℕ),
      let hn : ℝ := 1 / ((n : ℝ) + 1)
      let vn : ℝ → R3 → ℂ := fun t x => ((hn⁻¹ : ℝ) : ℂ) * (u0 t (x + hn • single j 1) - u0 t x)
      (∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖vn t y‖ ^ 2) ≤
        ENNReal.ofReal ((A_L2 * Real.sqrt (2 * kin (u0 τ₀)) + B_L2) ^ 2)) ∧
      ∫⁻ t in Icc a b, (∫⁻ y : R3, ENNReal.ofReal (‖vn t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
        ENNReal.ofReal ((A_8 * Real.sqrt (2 * kin (u0 τ₀)) + B_8) ^ 8) := fun j n => by
    have hhn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨h1, h2⟩ := u0_diff_quot_strichartz_step ctx hu0_cd fS hfS hab hτ₀ hMw_nn hgrad_bd hL10 hEres j hhn
    refine ⟨fun t ht => (h1 t ht).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left (hinit_le_kin j) (by positivity)) le_rfl) 2)),
      h2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left (hinit_le_kin j) (by positivity)) le_rfl) 8))⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      u0_grad_sq_fatou hu0_cd fS hfS (sq_nonneg _) j (fun n => (hstep_n j n).1 t ht)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    have hsq : (A_L2 * Real.sqrt (2 * kin (u0 τ₀)) + B_L2) ^ 2 ≤ 4 * A_L2 ^ 2 * kin (u0 τ₀) + 2 * B_L2 ^ 2 := by
      have hsq2 : Real.sqrt (2 * kin (u0 τ₀)) ^ 2 = 2 * kin (u0 τ₀) := Real.sq_sqrt (by linarith)
      nlinarith [sq_nonneg (A_L2 * Real.sqrt (2 * kin (u0 τ₀)) - B_L2), hsq2]
    have hkin_t : kin (u0 t) = (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (u0 t) y (single j 1)‖ ^ 2 := rfl
    nlinarith
  · refine (setLIntegral_mono' measurableSet_Icc fun t _ => u0_B8s_from_grad_12_5 ctx hu0_cd t).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => u0_grad_12_5_measurable hu0_cd j]
    have hsum8 : ∑ j : Fin 3, ∫⁻ t in Icc a b,
        (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single j 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
        ENNReal.ofReal (3 * (A_8 * Real.sqrt (2 * kin (u0 τ₀)) + B_8) ^ 8) := by
      refine (Finset.sum_le_sum fun j _ => u0_grad_12_5_fatou hu0_cd j (fun n => (hstep_n j n).2)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine (mul_le_mul_of_nonneg_left hsum8 (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul hC3_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow8 := real_pow8_add_sqrt_le hA8_pos.le hB8_pos.le hkin_nn
    nlinarith

private lemma kin_le_energy_schwartz (f : SchwartzMap R3 ℂ) :
    kin (f : R3 → ℂ) ≤ NLSCritical.energy (f : R3 → ℂ) := by
  unfold kin NLSCritical.energy
  have hint_j : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (f : R3 → ℂ) y (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq
  have hsum_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (single j 1)‖ ^ 2) volume :=
    (integrable_finsetSum _ fun j _ => hint_j j).const_mul _
  have h6_int : Integrable (fun y : R3 => (1 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖ ^ 6) volume := by
    obtain ⟨Bf, hBf⟩ := f.decay' 0 0
    have hBf_nn : 0 ≤ Bf := le_trans (norm_nonneg _) (by simpa [norm_iteratedFDeriv_zero] using hBf 0)
    refine (((f.memLp 2 volume).norm.integrable_sq.const_mul (Bf ^ 4)).const_mul (1 / 6 : ℝ)).mono'
      ((f.continuous.norm.pow 6).const_mul _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hy : ‖(f : R3 → ℂ) y‖ ≤ Bf := by
      have := hBf y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
    have hy4 : ‖(f : R3 → ℂ) y‖ ^ 4 ≤ Bf ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hy 4
    have : ‖(f : R3 → ℂ) y‖ ^ 6 = ‖(f : R3 → ℂ) y‖ ^ 4 * ‖(f : R3 → ℂ) y‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖(f : R3 → ℂ) y‖]
  rw [← integral_finsetSum _ fun j _ => hint_j j, ← integral_const_mul]
  refine integral_mono hsum_int (hsum_int.add h6_int) fun y => ?_
  linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖ ^ 6 by positivity]

private lemma chop_Icc_mem {N : ℕ} {a b : ℝ} {r : Fin (N + 1) → ℝ}
    (hr0 : r 0 = a) (hrN : r ⟨N, Nat.lt_succ_self N⟩ = b)
    (hmono : ∀ k : Fin N, r k.castSucc ≤ r k.succ) (i : Fin (N + 1)) :
    r i ∈ Icc a b := by
  have h1 : ∀ (m : ℕ) (hm : m ≤ N), a ≤ r ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m; induction m with
    | zero => intro _; rw [← hr0]; rfl
    | succ k ih => intro hk; exact (ih (Nat.le_of_succ_le hk)).trans (hmono ⟨k, hk⟩)
  have h2 : ∀ (m : ℕ) (hm : m ≤ N), r ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ ≤ b := by
    intro m; induction m with
    | zero =>
      intro _
      have h : (⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by ext; simp
      rw [h, hrN]
    | succ k ih =>
      intro hk
      have ha : N - (k + 1) < N := Nat.sub_lt (by omega) (Nat.succ_pos k)
      have hb : N - (k + 1) + 1 = N - k := by omega
      have hm := hmono ⟨N - (k + 1), ha⟩
      have heq : (⟨N - (k + 1), ha⟩ : Fin N).succ = ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ := by ext; exact hb
      rw [heq] at hm
      exact hm.trans (ih (Nat.le_of_succ_le hk))
  refine ⟨h1 i.1 (Nat.lt_succ_iff.mp i.2), ?_⟩
  have h3 := h2 (N - i.1) (Nat.sub_le N i.1)
  have heq : (⟨N - (N - i.1), Nat.lt_succ_of_le (Nat.sub_le N (N - i.1))⟩ : Fin (N + 1)) = i := by
    ext; exact Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)
  rwa [heq] at h3

lemma global_u0_bounds (ctx : H2Part1Ctx)
    {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (_hL₀ : 0 < L₀) :
    ∃ M₆ > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ u0 : ℝ → R3 → ℂ,
        (ContDiff ℝ ∞ (uncurry u0) ∧ (∀ t, ∃ f : SchwartzMap R3 ℂ, u0 t = f) ∧
          (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u0 t) y = w t y)) →
        ∀ t₀ ∈ Icc (-l) l,
          NLSCritical.energy (u0 t₀) ≤ 2 * E₀ →
          L10 (-l) l u0 ≤ ENNReal.ofReal (2 * L₀) →
          Eres (-l) l u0 ≤ ENNReal.ofReal 1 →
          (∀ t ∈ Icc (-l) l, kin (u0 t) ≤ M₆) ∧ B8 (-l) l u0 ≤ ENNReal.ofReal M₆ := by
  obtain ⟨η, hη, K1, K2, K3, K4, hK1, hK2, hK3, hK4, hshort⟩ := u0_short_step_bounds ctx
  set n : ℕ := Nat.floor (2 * L₀ / η)
  set N : ℕ := n + 1
  let seq : ℕ → ℝ := Nat.rec (2 * E₀) (fun _ prev => max prev (K1 * prev + K2))
  have hseq_pos : ∀ k : ℕ, 0 < seq k := by
    intro k; induction k with
    | zero => show 0 < 2 * E₀; positivity
    | succ m ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  have hseq_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → seq k₁ ≤ seq k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_max_left _ _)
  set Bstep : ℝ := K3 * (seq N) ^ 4 + K4
  have hBstep_pos : 0 < Bstep := add_pos (mul_pos hK3 (pow_pos (hseq_pos N) 4)) hK4
  set M₆ : ℝ := max (seq N) (2 * (N : ℝ) * Bstep)
  have hM₆_pos : 0 < M₆ := lt_of_lt_of_le (hseq_pos N) (le_max_left _ _)
  refine ⟨M₆, hM₆_pos, ?_⟩
  intro l _hl u0 ⟨hu0_cd, hu0_s, hu0_w⟩ t₀ ht₀ hE_t₀ hL10_tot hEres_tot
  have hkin_t₀ : kin (u0 t₀) ≤ seq 0 := by
    obtain ⟨f₀, hf₀⟩ := hu0_s t₀
    have := kin_le_energy_schwartz f₀
    rw [← hf₀] at this
    exact this.trans hE_t₀
  have hEres_sub : ∀ a b : ℝ, -l ≤ a → b ≤ l → Eres a b u0 ≤ ENNReal.ofReal 1 := fun a b ha hb => by
    refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ =>
      lintegral_mono_set (Icc_subset_Icc ha hb)) (by norm_num)).trans hEres_tot
  let G : ℝ → ℝ≥0∞ := fun t => ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)
  have hG_meas : Measurable G :=
    (ENNReal.continuous_ofReal.measurable.comp (hu0_cd.continuous.norm.pow 10).measurable).lintegral_prod_right'
  have hL10_N : ∫⁻ t in Icc (-l) l, G t ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) := by
    refine hL10_tot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hfl : 2 * L₀ / η < ((n + 1 : ℕ) : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
    exact (le_of_lt ((div_lt_iff₀ hη).mp hfl))
  -- Forward pass on [t₀, l]
  have hG_fwd : ∫⁻ t in Icc t₀ l, G t ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) :=
    (lintegral_mono_set (Icc_subset_Icc_left ht₀.1)).trans hL10_N
  obtain ⟨rf, hrf0, hrfN, hrf_mono, hrf_int⟩ := chop_Icc_lintegral hG_meas hη n t₀ l ht₀.2 hG_fwd
  have hrf_mem : ∀ i : Fin (N + 1), rf i ∈ Icc t₀ l := chop_Icc_mem hrf0 hrfN hrf_mono
  have hfwd_ind : ∀ (k : ℕ) (hk : k ≤ N),
      (∀ t ∈ Icc t₀ (rf ⟨k, Nat.lt_succ_of_le hk⟩), kin (u0 t) ≤ seq k) ∧
      B8 t₀ (rf ⟨k, Nat.lt_succ_of_le hk⟩) u0 ≤ ENNReal.ofReal ((k : ℝ) * Bstep) := by
    intro k; induction k with
    | zero =>
      intro _
      have hr0 : rf ⟨0, Nat.zero_lt_succ N⟩ = t₀ := hrf0
      rw [hr0]
      refine ⟨fun t ht => by have heq : t = t₀ := le_antisymm ht.2 ht.1; rwa [heq], ?_⟩
      simp [B8]
    | succ m ih =>
      intro hm
      obtain ⟨hkin_prev, hB8_prev⟩ := ih (Nat.le_of_succ_le hm)
      set a := rf ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      set b := rf ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hab : a ≤ b := hrf_mono ⟨m, hm⟩
      have ha_mem := hrf_mem ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      have hb_mem := hrf_mem ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hkin_a : kin (u0 a) ≤ seq m := hkin_prev a ⟨ha_mem.1, le_rfl⟩
      have hkin_a_nn : 0 ≤ kin (u0 a) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      obtain ⟨hkin_ab, hB8_ab⟩ := hshort u0 hu0_cd hu0_s hu0_w hab ⟨le_rfl, hab⟩ (hrf_int ⟨m, hm⟩)
        (hEres_sub a b (ht₀.1.trans ha_mem.1) hb_mem.2)
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases le_total t a with hta | hat
        · exact (hkin_prev t ⟨ht.1, hta⟩).trans (le_max_left _ _)
        · exact ((hkin_ab t ⟨hat, ht.2⟩).trans (by nlinarith)).trans (le_max_right _ _)
      · rw [show B8 t₀ b u0 = B8 t₀ a u0 + B8 a b u0 from lintegral_Icc_split ha_mem.1 hab]
        have hB8_ab' : B8 a b u0 ≤ ENNReal.ofReal Bstep := by
          refine hB8_ab.trans (ENNReal.ofReal_le_ofReal ?_)
          have hpow : (kin (u0 a)) ^ 4 ≤ (seq N) ^ 4 :=
            pow_le_pow_left₀ hkin_a_nn (hkin_a.trans (hseq_mono m N (Nat.le_of_succ_le hm))) 4
          dsimp only [Bstep]; nlinarith
        refine (add_le_add hB8_prev hB8_ab').trans ?_
        rw [← ENNReal.ofReal_add (by positivity) hBstep_pos.le]
        exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; exact le_rfl)
  -- Backward pass on [-l, t₀]
  have hG_bwd : ∫⁻ t in Icc (-l) t₀, G t ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) :=
    (lintegral_mono_set (Icc_subset_Icc_right ht₀.2)).trans hL10_N
  obtain ⟨qb, hqb0, hqbN, hqb_mono, hqb_int⟩ := chop_Icc_lintegral hG_meas hη n (-l) t₀ ht₀.1 hG_bwd
  have hqb_mem : ∀ i : Fin (N + 1), qb i ∈ Icc (-l) t₀ := chop_Icc_mem hqb0 hqbN hqb_mono
  have hbwd_ind : ∀ (k : ℕ) (hk : k ≤ N),
      (∀ t ∈ Icc (qb ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩) t₀, kin (u0 t) ≤ seq k) ∧
      B8 (qb ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩) t₀ u0 ≤ ENNReal.ofReal ((k : ℝ) * Bstep) := by
    intro k; induction k with
    | zero =>
      intro _
      have hq0 : qb ⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ = t₀ := hqbN
      rw [hq0]
      refine ⟨fun t ht => by have heq : t = t₀ := le_antisymm ht.2 ht.1; rwa [heq], ?_⟩
      simp [B8]
    | succ m ih =>
      intro hm
      obtain ⟨hkin_prev, hB8_prev⟩ := ih (Nat.le_of_succ_le hm)
      have hidx : N - (m + 1) < N := Nat.sub_lt (by omega) (Nat.succ_pos m)
      have hidx_eq : N - (m + 1) + 1 = N - m := by omega
      set a := qb ⟨N - (m + 1), Nat.lt_succ_of_le (Nat.sub_le N (m + 1))⟩
      set b := qb ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩
      have hab : a ≤ b := by
        have hm' := hqb_mono ⟨N - (m + 1), hidx⟩
        have heq : (⟨N - (m + 1), hidx⟩ : Fin N).succ = ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ := by ext; exact hidx_eq
        rwa [heq] at hm'
      have ha_mem := hqb_mem ⟨N - (m + 1), Nat.lt_succ_of_le (Nat.sub_le N (m + 1))⟩
      have hb_mem := hqb_mem ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩
      have hG_ab : L10 a b u0 ≤ ENNReal.ofReal η := by
        have hi' := hqb_int ⟨N - (m + 1), hidx⟩
        have heq : (⟨N - (m + 1), hidx⟩ : Fin N).succ = ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ := by ext; exact hidx_eq
        rwa [heq] at hi'
      have hkin_b : kin (u0 b) ≤ seq m := hkin_prev b ⟨le_rfl, hb_mem.2⟩
      have hkin_b_nn : 0 ≤ kin (u0 b) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      obtain ⟨hkin_ab, hB8_ab⟩ := hshort u0 hu0_cd hu0_s hu0_w hab ⟨hab, le_rfl⟩ hG_ab
        (hEres_sub a b ha_mem.1 (hb_mem.2.trans ht₀.2))
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases le_total t b with htb | hbt
        · exact ((hkin_ab t ⟨ht.1, htb⟩).trans (by nlinarith)).trans (le_max_right _ _)
        · exact (hkin_prev t ⟨hbt, ht.2⟩).trans (le_max_left _ _)
      · rw [show B8 a t₀ u0 = B8 a b u0 + B8 b t₀ u0 from lintegral_Icc_split hab hb_mem.2]
        have hB8_ab' : B8 a b u0 ≤ ENNReal.ofReal Bstep := by
          refine hB8_ab.trans (ENNReal.ofReal_le_ofReal ?_)
          have hpow : (kin (u0 b)) ^ 4 ≤ (seq N) ^ 4 :=
            pow_le_pow_left₀ hkin_b_nn (hkin_b.trans (hseq_mono m N (Nat.le_of_succ_le hm))) 4
          dsimp only [Bstep]; nlinarith
        refine (add_le_add hB8_ab' hB8_prev).trans ?_
        rw [← ENNReal.ofReal_add hBstep_pos.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; exact le_rfl)
  obtain ⟨hkin_fwd, hB8_fwd⟩ := hfwd_ind N le_rfl
  rw [hrfN] at hkin_fwd hB8_fwd
  obtain ⟨hkin_bwd, hB8_bwd⟩ := hbwd_ind N le_rfl
  have hq0_eq : qb ⟨N - N, Nat.lt_succ_of_le (Nat.sub_le N N)⟩ = -l := by
    have : (⟨N - N, Nat.lt_succ_of_le (Nat.sub_le N N)⟩ : Fin (N + 1)) = 0 := by ext; simp
    rw [this, hqb0]
  rw [hq0_eq] at hkin_bwd hB8_bwd
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases le_total t t₀ with htt | htt
    · exact (hkin_bwd t ⟨ht.1, htt⟩).trans (le_max_left _ _)
    · exact (hkin_fwd t ⟨htt, ht.2⟩).trans (le_max_left _ _)
  · rw [show B8 (-l) l u0 = B8 (-l) t₀ u0 + B8 t₀ l u0 from lintegral_Icc_split ht₀.1 ht₀.2]
    refine (add_le_add hB8_bwd hB8_fwd).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((by ring_nf; exact le_rfl : (N : ℝ) * Bstep + (N : ℝ) * Bstep ≤ 2 * (N : ℝ) * Bstep).trans
      (le_max_right _ _))

end NLSCriticalH2Part1


namespace NLSCriticalH2Glue

open MeasureTheory Filter Set Real Complex FourierTransform EuclideanSpace Function
open scoped Topology ENNReal NNReal ContDiff Laplacian RealInnerProductSpace InnerProductSpace
open NLSCriticalH1Proof (p0 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p17 p18 p19 p20 p21 p24 p25 p26 p28 p29 p30 p31 p32 p34 p40 p41 p42 p43 p45 p46 p47 p49 p54 p55 p58 p59 p65 p68 p70 p72 p74 p76 p78 p85 p89 p93 p94 p96 p107 p109 p112 p113 p114 p116 p124 p125 p134 p146 p168 p182 p188)

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

private lemma generic_weak_duhamel_deriv (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R)
    (v : ℝ → R3 → ℂ) (hv_cd : ContDiff ℝ ∞ (uncurry v)) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => ∫ x : R3, (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) * v σ x)
      (∫ x : R3, (p7 R x : ℂ) *
        (starRingEnd ℂ (p19 ψ (τ - t) x) * v τ x +
          starRingEnd ℂ (p2 ψ (τ - t) x) * deriv (fun r => v r x) τ)) τ := by
  have hv_fd_cont : Continuous (fun p : ℝ × R3 => fderiv ℝ (uncurry v) p (1, 0)) :=
    (hv_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv_hasDeriv : ∀ (σ : ℝ) (x : R3),
      HasDerivAt (fun r : ℝ => v r x) (fderiv ℝ (uncurry v) (σ, x) (1, 0)) σ := fun σ x => by
    simpa [Function.comp_def] using (hv_cd.differentiable (by simp) (σ, x)).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ x))
  let K : Set (ℝ × R3) := Icc (τ - 1) (τ + 1) ×ˢ Metric.closedBall (0 : R3) (2 * R)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨Bv, hBv⟩ := hK_comp.exists_bound_of_continuousOn hv_cd.continuous.continuousOn
  obtain ⟨Bvt, hBvt⟩ := hK_comp.exists_bound_of_continuousOn hv_fd_cont.continuousOn
  have hφ_cont : Continuous (fun p : ℝ × R3 => p2 ψ (p.1 - t) p.2) :=
    (p31 ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hφt_cont : Continuous (fun p : ℝ × R3 => p19 ψ (p.1 - t) p.2) :=
    (p78 ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  obtain ⟨Bφ, hBφ⟩ := hK_comp.exists_bound_of_continuousOn hφ_cont.continuousOn
  obtain ⟨Bφt, hBφt⟩ := hK_comp.exists_bound_of_continuousOn hφt_cont.continuousOn
  set M0 : ℝ := max Bφt 0 * max Bv 0 + max Bφ 0 * max Bvt 0
  have hdom_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => M0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hball_sub : ∀ {σ : ℝ}, σ ∈ Metric.ball τ 1 → σ ∈ Icc (τ - 1) (τ + 1) := fun hσ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
    exact ⟨by linarith, by linarith⟩
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := τ)
    (s := Metric.ball τ 1) (Metric.ball_mem_nhds τ one_pos)
    (F := fun σ x => (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) * v σ x)
    (F' := fun σ x => (p7 R x : ℂ) *
      (starRingEnd ℂ (p19 ψ (σ - t) x) * v σ x +
        starRingEnd ℂ (p2 ψ (σ - t) x) * fderiv ℝ (uncurry v) (σ, x) (1, 0)))
    (bound := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => M0))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds τ one_pos) fun σ _ =>
      (((Complex.continuous_ofReal.comp (p18 R).continuous).mul
        (Complex.continuous_conj.comp (p26 ψ (σ - t)))).mul
        (hv_cd.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((((Complex.continuous_ofReal.comp (p18 R).continuous).mul
      (Complex.continuous_conj.comp (p26 ψ (τ - t)))).mul
      (hv_cd.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      ((((p45 hR).comp_left Complex.ofReal_zero).mul_right).mul_right))
    (((Complex.continuous_ofReal.comp (p18 R).continuous).mul
      (((Complex.continuous_conj.comp (p109 ψ (τ - t))).mul
        (hv_cd.continuous.comp (continuous_const.prodMk continuous_id))).add
        ((Complex.continuous_conj.comp (p26 ψ (τ - t))).mul
          (hv_fd_cont.comp (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
    (Eventually.of_forall fun x σ hσ => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hx]
        have hpK : (σ, x) ∈ K := ⟨hball_sub hσ, hx⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p42 R x)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (p43 R x)).trans ((norm_add_le _ _).trans ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact add_le_add
          (mul_le_mul ((hBφt (σ, x) hpK).trans (le_max_left _ _)) ((hBv (σ, x) hpK).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
          (mul_le_mul ((hBφ (σ, x) hpK).trans (le_max_left _ _)) ((hBvt (σ, x) hpK).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
      · rw [Set.indicator_of_notMem hx]
        have hgt : 2 * R ≤ ‖x‖ := by
          have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          linarith
        rw [p34 hR hgt, Complex.ofReal_zero, zero_mul, norm_zero])
    hdom_int
    (Eventually.of_forall fun x σ _ => by
      have hφ_der : HasDerivAt (fun r : ℝ => starRingEnd ℂ (p2 ψ (r - t) x))
          (starRingEnd ℂ (p19 ψ (σ - t) x)) σ := by
        have hsub : HasDerivAt (fun r : ℝ => r - t) 1 σ := (hasDerivAt_id σ).sub_const t
        have h1 : HasDerivAt (fun r : ℝ => p2 ψ (r - t) x) (p19 ψ (σ - t) x) σ := by
          simpa [Function.comp_def] using (p124 ψ (σ - t) x).scomp σ hsub
        simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt σ h1
      have hprod := (hφ_der.mul (hv_hasDeriv σ x)).const_mul (p7 R x : ℂ)
      exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [Pi.mul_apply, mul_assoc]))
  have heq : (∫ x : R3, (p7 R x : ℂ) *
      (starRingEnd ℂ (p19 ψ (τ - t) x) * v τ x +
        starRingEnd ℂ (p2 ψ (τ - t) x) * fderiv ℝ (uncurry v) (τ, x) (1, 0))) =
      ∫ x : R3, (p7 R x : ℂ) *
        (starRingEnd ℂ (p19 ψ (τ - t) x) * v τ x +
          starRingEnd ℂ (p2 ψ (τ - t) x) * deriv (fun r => v r x) τ) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [(hv_hasDeriv τ x).deriv])
  rw [← heq]
  exact hdiff_int.2

private lemma generic_weak_duhamel_ibp (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R)
    (v : ℝ → R3 → ℂ) (hv_cd : ContDiff ℝ ∞ (uncurry v))
    (hF_cont : Continuous (uncurry (fun σ x => Complex.I * deriv (fun r => v r x) σ + Δ (v σ) x))) (τ : ℝ) :
    (∫ x : R3, (p7 R x : ℂ) *
      (starRingEnd ℂ (p19 ψ (τ - t) x) * v τ x +
        starRingEnd ℂ (p2 ψ (τ - t) x) * deriv (fun r => v r x) τ)) =
      Complex.I * (∑ j : Fin 3, ∫ x : R3,
        ((p47 R j x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) +
          2 * (p29 R j x : ℂ) * starRingEnd ℂ (p5 ψ j (τ - t) x)) * v τ x) -
      Complex.I * (∫ x : R3, (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) *
        (Complex.I * deriv (fun r => v r x) τ + Δ (v τ) x)) := by
  let F : ℝ → R3 → ℂ := fun σ x => Complex.I * deriv (fun r => v r x) σ + Δ (v σ) x
  have hv_cd2 : ContDiff ℝ 2 (v τ) := (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.prodMk contDiff_id)
  have hv_cont : Continuous (v τ) := hv_cd2.continuous
  let g : R3 → ℂ := fun x => (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x)
  have hg_cd2 : ContDiff ℝ 2 g :=
    (Complex.ofRealCLM.contDiff.comp (p18 R)).mul (Complex.conjCLE.contDiff.comp (p54 ψ (τ - t)))
  have hg_supp : HasCompactSupport g := ((p45 hR).comp_left Complex.ofReal_zero).mul_right
  have hdt_v : ∀ x : R3, deriv (fun r => v r x) τ = Complex.I * Δ (v τ) x - Complex.I * F τ x := fun x => by
    dsimp only [F]
    have hmul : -Complex.I * (Complex.I * deriv (fun r => v r x) τ + Δ (v τ) x) =
        deriv (fun r => v r x) τ - Complex.I * Δ (v τ) x := by
      rw [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; ring
    linear_combination -hmul
  have hdt_φ : ∀ x : R3, starRingEnd ℂ (p19 ψ (τ - t) x) =
      -Complex.I * ∑ j : Fin 3, starRingEnd ℂ (p28 ψ j (τ - t) x) := fun x => by
    rw [p96, map_mul, Complex.conj_I, map_sum]
  have hpt_rewrite : ∀ x : R3,
      (p7 R x : ℂ) *
        (starRingEnd ℂ (p19 ψ (τ - t) x) * v τ x +
          starRingEnd ℂ (p2 ψ (τ - t) x) * deriv (fun r => v r x) τ) =
      Complex.I * (∑ j : Fin 3,
        (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
            b • single j (1 : ℝ))) 0) 0 -
          (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x)) -
      Complex.I * ((p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) * F τ x) := fun x => by
    rw [hdt_v x, hdt_φ x, p89 hv_cd2 x]
    have hsum_eq : (p7 R x : ℂ) * (-Complex.I * ∑ j : Fin 3, starRingEnd ℂ (p28 ψ j (τ - t) x)) * v τ x +
        (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) *
          (Complex.I * ∑ j : Fin 3, deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
            b • single j (1 : ℝ))) 0) 0) =
        Complex.I * ∑ j : Fin 3, (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
            b • single j (1 : ℝ))) 0) 0 -
          (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x) := by
      simp only [g, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linear_combination hsum_eq
  have hD2_c : ∀ j : Fin 3, Continuous (fun x => p28 ψ j (τ - t) x) := fun j => by
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
    refine continuous_of_dominated (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
    · intro x
      have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (p10 (τ - t))).mul Fψ.continuous)).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall fun ξ => by
        simp only [Circle.smul_def, smul_eq_mul, norm_mul, p12, p11, one_mul, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (by positivity), mul_assoc]
        have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
          nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
    · exact Eventually.of_forall fun ξ =>
        (continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul continuous_const
  have hd2_eq : ∀ (f0 : R3 → ℂ), ContDiff ℝ 2 f0 → ∀ (j : Fin 3) (x : R3),
      deriv (fun a : ℝ => deriv (fun b : ℝ => f0 ((x + a • single j (1 : ℝ)) +
        b • single j (1 : ℝ))) 0) 0 =
      fderiv ℝ (fun y => fderiv ℝ f0 y (single j (1 : ℝ))) x (single j (1 : ℝ)) := fun f0 hf0 j x => by
    set e : R3 := single j (1 : ℝ)
    have hd1 : ∀ y : R3, deriv (fun b : ℝ => f0 (y + b • e)) 0 = fderiv ℝ f0 y e := fun y => by
      have hline : HasDerivAt (fun b : ℝ => y + b • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add y
      have hfd : HasFDerivAt f0 (fderiv ℝ f0 y) (y + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact (hf0.differentiable (by norm_num) y).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    simp_rw [hd1]
    have hline : HasDerivAt (fun a : ℝ => x + a • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
    have hcd1 := p17 hf0 e
    have hfd : HasFDerivAt (fun y => fderiv ℝ f0 y e) (fderiv ℝ (fun y => fderiv ℝ f0 y e) x) (x + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact (hcd1.differentiable (by simp) x).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  have hint_A : ∀ j : Fin 3, Integrable (fun x : R3 =>
      g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
        b • single j (1 : ℝ))) 0) 0) volume := fun j => by
    simp_rw [hd2_eq (v τ) hv_cd2 j]
    exact (hg_cd2.continuous.mul (((p17 hv_cd2 _).continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_B : ∀ j : Fin 3, Integrable (fun x : R3 =>
      (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x) volume := fun j =>
    (((Complex.continuous_ofReal.comp (p18 R).continuous).mul
      (Complex.continuous_conj.comp (hD2_c j))).mul hv_cont).integrable_of_hasCompactSupport
        ((((p45 hR).comp_left Complex.ofReal_zero).mul_right).mul_right)
  have hint_N : Integrable (fun x : R3 =>
      (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) * F τ x) volume :=
    (hg_cd2.continuous.mul (hF_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      hg_supp.mul_right
  have hint_sum : Integrable (fun x : R3 => ∑ j : Fin 3,
      (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
        b • single j (1 : ℝ))) 0) 0 -
      (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x)) volume :=
    integrable_finsetSum _ fun j _ => (hint_A j).sub (hint_B j)
  rw [integral_congr_ae (Eventually.of_forall hpt_rewrite),
    integral_sub (hint_sum.const_mul Complex.I) (hint_N.const_mul Complex.I),
    integral_const_mul, integral_const_mul]
  have hsum_int : ∫ x : R3, ∑ j : Fin 3,
      (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
        b • single j (1 : ℝ))) 0) 0 -
      (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x) =
      ∑ j : Fin 3, ∫ x : R3,
        (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => v τ ((x + a • single j (1 : ℝ)) +
          b • single j (1 : ℝ))) 0) 0 -
        (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) * v τ x) :=
    integral_finsetSum Finset.univ fun j _ => (hint_A j).sub (hint_B j)
  rw [hsum_int]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (hint_A j) (hint_B j), p168 hg_cd2 hg_supp hv_cd2 j]
  set e : R3 := single j (1 : ℝ)
  have hχ_d1 : ∀ y : R3, HasDerivAt (fun b : ℝ => (p7 R (y + b • e) : ℂ)) ((p29 R j y : ℝ) : ℂ) 0 := fun y => by
    have hline : HasDerivAt (fun b : ℝ => y + b • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add y
    have hfd : HasFDerivAt (p7 R) (fderiv ℝ (p7 R) y) (y + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact ((p18 R).differentiable (by norm_num) y).hasFDerivAt
    have hreal := hfd.comp_hasDerivAt 0 hline
    have hd : fderiv ℝ (p7 R) y e = p29 R j y := (p85 R j y).symm
    rw [hd] at hreal
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
  have hg_d1 : ∀ y : R3, deriv (fun b : ℝ => g (y + b • e)) 0 =
      (p29 R j y : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) y) +
      (p7 R y : ℂ) * starRingEnd ℂ (p5 ψ j (τ - t) y) := fun y => by
    have hφ_d1 : HasDerivAt (fun b : ℝ => starRingEnd ℂ (p2 ψ (τ - t) (y + b • e)))
        (starRingEnd ℂ (p5 ψ j (τ - t) y)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (p49 ψ j (τ - t) y)
    have hd := ((hχ_d1 y).mul hφ_d1).deriv
    change deriv (fun b : ℝ => g (y + b • e)) 0 = _ at hd
    simpa only [zero_smul, add_zero] using hd
  have hg_d2 : ∀ x : R3,
      deriv (fun a : ℝ => deriv (fun b : ℝ => g ((x + a • e) + b • e)) 0) 0 =
      (p47 R j x : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) x) +
      2 * (p29 R j x : ℂ) * starRingEnd ℂ (p5 ψ j (τ - t) x) +
      (p7 R x : ℂ) * starRingEnd ℂ (p28 ψ j (τ - t) x) := fun x => by
    simp_rw [hg_d1]
    have hχ_d2 : HasDerivAt (fun a : ℝ => (p29 R j (x + a • e) : ℂ)) (p47 R j x : ℂ) 0 := by
      have hline : HasDerivAt (fun a : ℝ => x + a • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
      have hfd : HasFDerivAt (p29 R j) (fderiv ℝ (p29 R j) x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact ((p72 R j).differentiable (by simp) x).hasFDerivAt
      have hreal := hfd.comp_hasDerivAt 0 hline
      have hd : fderiv ℝ (p29 R j) x e = p47 R j x := (p125 R j x).symm
      rw [hd] at hreal
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
    have hφ_d1 : HasDerivAt (fun a : ℝ => starRingEnd ℂ (p2 ψ (τ - t) (x + a • e)))
        (starRingEnd ℂ (p5 ψ j (τ - t) x)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (p49 ψ j (τ - t) x)
    have hφ_d2 : HasDerivAt (fun a : ℝ => starRingEnd ℂ (p5 ψ j (τ - t) (x + a • e)))
        (starRingEnd ℂ (p28 ψ j (τ - t) x)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (p93 ψ j (τ - t) x)
    have hd := ((hχ_d2.mul hφ_d1).add ((hχ_d1 x).mul hφ_d2)).deriv
    change deriv (fun a : ℝ =>
      (p29 R j (x + a • e) : ℂ) * starRingEnd ℂ (p2 ψ (τ - t) (x + a • e)) +
      (p7 R (x + a • e) : ℂ) * starRingEnd ℂ (p5 ψ j (τ - t) (x + a • e))) 0 = _ at hd
    rw [hd]; simp only [zero_smul, add_zero]; ring
  have hint_g2v : Integrable (fun x : R3 =>
      deriv (fun a : ℝ => deriv (fun b : ℝ => g ((x + a • e) + b • e)) 0) 0 * v τ x) volume := by
    dsimp only [e]
    simp_rw [hd2_eq g hg_cd2 j]
    exact ((((p17 hg_cd2 _).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hv_cont).integrable_of_hasCompactSupport ((p21 (p21 hg_supp _) _).mul_right)
  rw [← integral_sub hint_g2v (hint_B j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [hg_d2 x]; ring

private lemma generic_weak_duhamel_err_tendsto {a b τ₀ t : ℝ} (hτ₀ : τ₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (ψ : SchwartzMap R3 ℂ) (v : ℝ → R3 → ℂ) (vL2 : ℝ → L2R3) (M2 : ℝ)
    (hvL2_ae : ∀ σ ∈ Icc a b, (vL2 σ : R3 → ℂ) =ᵐ[volume] v σ)
    (hvL2_bd : ∀ σ ∈ Icc a b, ‖vL2 σ‖ ≤ M2) :
    Tendsto (fun n : ℕ => ∫ σ in τ₀..t, ∑ j : Fin 3, ∫ x : R3,
      ((p47 ((n : ℝ) + 1) j x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) +
        2 * (p29 ((n : ℝ) + 1) j x : ℂ) * starRingEnd ℂ (p5 ψ j (σ - t) x)) * v σ x)
      atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM_bd⟩ := p94
  choose MD1 hMD1_nn hMD1 using fun j : Fin 3 => p134 ψ j
  set M2' : ℝ := max M2 0
  set CE : ℝ := ∑ j : Fin 3, (M * ‖ψ.toLp 2 volume‖ + 2 * M * Real.sqrt (MD1 j)) * M2'
  have hCE_nn : 0 ≤ CE := Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (mul_nonneg hM_pos.le (norm_nonneg _))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))) (le_max_right _ _)
  have hbound : ∀ (n : ℕ) (σ : ℝ), σ ∈ Icc a b →
      ‖∑ j : Fin 3, ∫ x : R3,
        ((p47 ((n : ℝ) + 1) j x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) +
          2 * (p29 ((n : ℝ) + 1) j x : ℂ) * starRingEnd ℂ (p5 ψ j (σ - t) x)) * v σ x‖ ≤
        CE / ((n : ℝ) + 1) := by
    intro n σ hσ
    set R : ℝ := (n : ℝ) + 1
    have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR_pos : 0 < R := by linarith
    have hv_mem : MemLp (v σ) 2 volume := (Lp.memLp (vL2 σ)).ae_eq (hvL2_ae σ hσ)
    have hv_sq : ∫ x : R3, ‖v σ x‖ ^ 2 = ‖vL2 σ‖ ^ 2 := by
      have h1 : ENNReal.ofReal (∫ x : R3, ‖v σ x‖ ^ 2) = ENNReal.ofReal (‖vL2 σ‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hv_mem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
        have hcongr : ∫⁻ x : R3, ENNReal.ofReal (‖v σ x‖ ^ 2) =
            ∫⁻ x : R3, ENNReal.ofReal (‖(vL2 σ : R3 → ℂ) x‖ ^ 2) :=
          lintegral_congr_ae ((hvL2_ae σ hσ).mono fun x hx => by dsimp only; rw [hx])
        rw [hcongr]
        have hlp : eLpNorm (vL2 σ : R3 → ℂ) 2 volume =
            (∫⁻ x : R3, ENNReal.ofReal (‖(vL2 σ : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat, one_div]
          congr 1; refine lintegral_congr fun x => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        have hlt : eLpNorm (vL2 σ : R3 → ℂ) 2 volume ≠ ⊤ := (Lp.memLp (vL2 σ)).eLpNorm_lt_top.ne
        rw [Lp.norm_def, ← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hlt, hlp, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1
    have hcs_gen : ∀ (g : R3 → ℂ) (Bg : ℝ), 0 ≤ Bg →
        AEStronglyMeasurable g volume →
        Integrable (fun x : R3 => ‖g x‖ ^ 2) volume →
        ∫ x : R3, ‖g x‖ ^ 2 = Bg ^ 2 →
        Integrable (fun x : R3 => ‖g x‖ * ‖v σ x‖) volume ∧
        ∫ x : R3, ‖g x‖ * ‖v σ x‖ ≤ Bg * M2' := fun g Bg hBg hg_asm hg_int hg_sq => by
      have hg_mem : MemLp g 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm hg_asm]; exact hg_int
      refine ⟨hg_mem.norm.integrable_mul hv_mem.norm, ?_⟩
      have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
      have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
        (by rw [ENNReal.ofReal_ofNat]; exact hg_mem.norm)
        (by rw [ENNReal.ofReal_ofNat]; exact hv_mem.norm)
      simp only [Real.rpow_two] at h
      rw [hg_sq, hv_sq, ← Real.rpow_natCast Bg 2, ← Real.rpow_natCast ‖vL2 σ‖ 2,
        ← Real.rpow_mul hBg, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left ((hvL2_bd σ hσ).trans (le_max_left _ _)) hBg)
    have hcs_p2 := hcs_gen (p2 ψ (σ - t)) ‖ψ.toLp 2 volume‖ (norm_nonneg _)
      (p26 ψ (σ - t)).aestronglyMeasurable (p65 ψ (σ - t)).1 (p65 ψ (σ - t)).2
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hcs_p5 := hcs_gen (p5 ψ j (σ - t)) (Real.sqrt (MD1 j)) (Real.sqrt_nonneg _)
      (p70 ψ j (σ - t)).aestronglyMeasurable (hMD1 j (σ - t)).1
      (by rw [(hMD1 j (σ - t)).2, Real.sq_sqrt (hMD1_nn j)])
    have hdom_int : Integrable (fun x : R3 =>
        (M / R) * (‖p2 ψ (σ - t) x‖ * ‖v σ x‖) + (2 * M / R) * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖)) volume :=
      (hcs_p2.1.const_mul _).add (hcs_p5.1.const_mul _)
    have hpt : ∀ x : R3,
        ‖((p47 R j x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) +
          2 * (p29 R j x : ℂ) * starRingEnd ℂ (p5 ψ j (σ - t) x)) * v σ x‖ ≤
        (M / R) * (‖p2 ψ (σ - t) x‖ * ‖v σ x‖) + (2 * M / R) * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖) := fun x => by
      have hbd := hM_bd R hR_pos j x
      have hp47_le : |p47 R j x| ≤ M / R := by
        refine hbd.2.2.trans ?_
        exact div_le_div_of_nonneg_left hM_pos.le hR_pos (by nlinarith)
      have hp29_le : |p29 R j x| ≤ M / R := hbd.2.1
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
      rw [add_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      have h1 : |p47 R j x| * ‖p2 ψ (σ - t) x‖ * ‖v σ x‖ ≤ (M / R) * (‖p2 ψ (σ - t) x‖ * ‖v σ x‖) := by
        have := mul_le_mul_of_nonneg_right hp47_le (mul_nonneg (norm_nonneg (p2 ψ (σ - t) x)) (norm_nonneg (v σ x)))
        linarith
      have h2 : 2 * |p29 R j x| * ‖p5 ψ j (σ - t) x‖ * ‖v σ x‖ ≤ (2 * M / R) * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖) := by
        have hmul := mul_le_mul_of_nonneg_right hp29_le (mul_nonneg (norm_nonneg (p5 ψ j (σ - t) x)) (norm_nonneg (v σ x)))
        calc 2 * |p29 R j x| * ‖p5 ψ j (σ - t) x‖ * ‖v σ x‖
            = 2 * (|p29 R j x| * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖)) := by ring
          _ ≤ 2 * (M / R * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖)) := by linarith
          _ = (2 * M / R) * (‖p5 ψ j (σ - t) x‖ * ‖v σ x‖) := by ring
      linarith
    have hint_le := (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom_int (Eventually.of_forall hpt))
    rw [integral_add (hcs_p2.1.const_mul _) (hcs_p5.1.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    refine hint_le.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hcs_p2.2 (div_nonneg hM_pos.le hR_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hcs_p5.2 (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hR_pos.le)
    have hsimp : (M / R) * (‖ψ.toLp 2 volume‖ * M2') + (2 * M / R) * (Real.sqrt (MD1 j) * M2') =
        (M * ‖ψ.toLp 2 volume‖ + 2 * M * Real.sqrt (MD1 j)) * M2' / R := by ring
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => CE / ((n : ℝ) + 1) * |t - τ₀|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => CE / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.mul_const |t - τ₀|
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  have hmem : σ ∈ Icc a b := Set.uIcc_subset_Icc hτ₀ ht (Set.uIoc_subset_uIcc hσ)
  exact hbound n σ hmem

lemma generic_weak_duhamel {a b τ₀ : ℝ} (_hab : a ≤ b) (hτ₀ : τ₀ ∈ Icc a b)
    (v : ℝ → R3 → ℂ) (vL2 : ℝ → L2R3) (M2 : ℝ)
    (hv_cd : ContDiff ℝ ∞ (uncurry v))
    (hvL2_ae : ∀ t ∈ Icc a b, (vL2 t : R3 → ℂ) =ᵐ[volume] v t)
    (hvL2_bd : ∀ t ∈ Icc a b, ‖vL2 t‖ ≤ M2)
    (hF_cont : Continuous (uncurry (fun t x => Complex.I * deriv (fun r => v r x) t + Δ (v t) x)))
    (hF_fin : ∫⁻ s in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖Complex.I * deriv (fun r => v r x) s + Δ (v s) x‖ ^ (10 / 7 : ℝ)) < ⊤)
    (t : ℝ) (ht : t ∈ Icc a b) (ψ : SchwartzMap R3 ℂ) :
    inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)) =
      -Complex.I * ∫ σ in τ₀..t, ∫ x : R3,
        starRingEnd ℂ (p2 ψ (σ - t) x) * (Complex.I * deriv (fun r => v r x) σ + Δ (v σ) x) := by
  let F : ℝ → R3 → ℂ := fun σ x => Complex.I * deriv (fun r => v r x) σ + Δ (v σ) x
  let G : ℝ → ℝ → ℂ := fun R σ => ∫ x : R3, (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) * v σ x
  let E : ℝ → ℝ → ℂ := fun R σ => ∑ j : Fin 3, ∫ x : R3,
    ((p47 R j x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) +
      2 * (p29 R j x : ℂ) * starRingEnd ℂ (p5 ψ j (σ - t) x)) * v σ x
  let N : ℝ → ℝ → ℂ := fun R σ => ∫ x : R3, (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x
  have hFTC : ∀ n : ℕ, G ((n : ℝ) + 1) t - G ((n : ℝ) + 1) τ₀ =
      Complex.I * (∫ σ in τ₀..t, E ((n : ℝ) + 1) σ) - Complex.I * (∫ σ in τ₀..t, N ((n : ℝ) + 1) σ) := fun n => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hE_cont : ContinuousOn (E R) (Icc a b) := continuousOn_finsetSum Finset.univ fun j _ =>
      p46 hR (H := fun σ x => ((p47 R j x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) +
        2 * (p29 R j x : ℂ) * starRingEnd ℂ (p5 ψ j (σ - t) x)) * v σ x)
        (((((Complex.continuous_ofReal.comp ((p113 R j).comp continuous_snd)).mul
          (Complex.continuous_conj.comp ((p31 ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp ((p112 R j).comp continuous_snd))).mul
            (Complex.continuous_conj.comp ((p58 ψ j).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))))).mul
          hv_cd.continuous).continuousOn)
        (fun _ _ x hx => by
          have h0 := p55 hR j (Or.inr hx)
          change ((p47 R j x : ℂ) * _ + 2 * (p29 R j x : ℂ) * _) * _ = 0
          have h1 : p29 R j x = 0 := h0.1
          have h2 : p47 R j x = 0 := h0.2
          rw [h1, h2]; simp)
    have hN_cont : ContinuousOn (N R) (Icc a b) :=
      p46 hR (H := fun σ x => (p7 R x : ℂ) * starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x)
        ((((Complex.continuous_ofReal.comp ((p18 R).continuous.comp continuous_snd)).mul
          (Complex.continuous_conj.comp ((p31 ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))).mul
          hF_cont).continuousOn)
        (fun _ _ x hx => by rw [p34 hR hx.le]; simp)
    have hE_int : IntervalIntegrable (E R) volume τ₀ t :=
      (hE_cont.mono (Set.uIcc_subset_Icc hτ₀ ht)).intervalIntegrable
    have hN_int : IntervalIntegrable (N R) volume τ₀ t :=
      (hN_cont.mono (Set.uIcc_subset_Icc hτ₀ ht)).intervalIntegrable
    have hder : ∀ σ ∈ uIcc τ₀ t, HasDerivAt (G R) (Complex.I * E R σ - Complex.I * N R σ) σ := fun σ _ => by
      have hd := generic_weak_duhamel_deriv ψ t hR v hv_cd σ
      rwa [generic_weak_duhamel_ibp ψ t hR v hv_cd hF_cont σ] at hd
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hE_int.const_mul Complex.I).sub (hN_int.const_mul Complex.I))
    rw [← h1, intervalIntegral.integral_sub (hE_int.const_mul Complex.I) (hN_int.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hG_lim : ∀ σ ∈ Icc a b,
      Tendsto (fun n : ℕ => G ((n : ℝ) + 1) σ) atTop (𝓝 (inner ℂ (p0 (σ - t) (ψ.toLp 2 volume)) (vL2 σ))) := fun σ hσ => by
    have hinner : inner ℂ (p0 (σ - t) (ψ.toLp 2 volume)) (vL2 σ) =
        ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * v σ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [p25 ψ (σ - t), hvL2_ae σ hσ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hinner]
    have hdom : Integrable (fun x : R3 => ‖p2 ψ (σ - t) x‖ * ‖v σ x‖) volume :=
      ((Lp.memLp (p0 (σ - t) (ψ.toLp 2 volume))).ae_eq (p25 ψ (σ - t))).norm.integrable_mul
        ((Lp.memLp (vL2 σ)).ae_eq (hvL2_ae σ hσ)).norm
    refine tendsto_integral_of_dominated_convergence (fun x => ‖p2 ψ (σ - t) x‖ * ‖v σ x‖)
      (fun n => (((Complex.continuous_ofReal.comp (p18 ((n : ℝ) + 1)).continuous).mul
        (Complex.continuous_conj.comp (p26 ψ (σ - t)))).mul
        (hv_cd.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      hdom
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p42 _ _), Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (p43 _ _)) (norm_nonneg _))
      (Eventually.of_forall fun x => by
        obtain ⟨K, hK⟩ := exists_nat_ge ‖x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)
        have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
          have : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        dsimp only
        rw [p40 (by positivity) hle, Complex.ofReal_one, one_mul])
  have hLHS_lim : Tendsto (fun n : ℕ => G ((n : ℝ) + 1) t - G ((n : ℝ) + 1) τ₀) atTop
      (𝓝 (inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)))) := by
    have h1 := (hG_lim t ht).sub (hG_lim τ₀ hτ₀)
    have heq : inner ℂ (p0 (t - t) (ψ.toLp 2 volume)) (vL2 t) -
        inner ℂ (p0 (τ₀ - t) (ψ.toLp 2 volume)) (vL2 τ₀) =
        inner ℂ (ψ.toLp 2 volume) (vL2 t - p0 (t - τ₀) (vL2 τ₀)) := by
      rw [sub_self, p188, p74, show -(τ₀ - t) = t - τ₀ by ring, inner_sub_right]
    rwa [heq] at h1
  have hp2_bdd : ∀ φ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 φ τ x‖ ≤ B := fun φ => by
    refine ⟨∫ ξ : R3, ‖((𝓕 φ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖, integral_nonneg fun _ => norm_nonneg _, fun τ x => ?_⟩
    unfold p2
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (𝓕 φ).integrable.norm (Eventually.of_forall fun ξ => ?_))
    simp [Circle.smul_def, p12, p11]
  have hN_lim : Tendsto (fun n : ℕ => ∫ σ in τ₀..t, N ((n : ℝ) + 1) σ) atTop
      (𝓝 (∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x)) := by
    have h := NLSCriticalH2Part1.duhamel_cutoff_inner_tendsto p0 p2 p25 p31 hp2_bdd
      p7 (fun R => (p18 R).continuous) p42 p43 (fun hR x hx => p40 hR hx) hτ₀ ht F hF_cont hF_fin ψ
    refine h.congr fun n => intervalIntegral.integral_congr fun σ _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only [N]; ring)
  have hE_lim : Tendsto (fun n : ℕ => ∫ σ in τ₀..t, E ((n : ℝ) + 1) σ) atTop (𝓝 0) :=
    generic_weak_duhamel_err_tendsto hτ₀ ht ψ v vL2 M2 hvL2_ae hvL2_bd
  have hRHS_lim : Tendsto (fun n : ℕ => G ((n : ℝ) + 1) t - G ((n : ℝ) + 1) τ₀) atTop
      (𝓝 (-Complex.I * ∫ σ in τ₀..t, ∫ x : R3, starRingEnd ℂ (p2 ψ (σ - t) x) * F σ x)) := by
    simp_rw [hFTC]
    have h1 := (hE_lim.const_mul Complex.I).sub (hN_lim.const_mul Complex.I)
    simpa [mul_zero, zero_sub, neg_mul] using h1
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

private lemma hp0_fourier_bridge (t : ℝ) (h : R3 → ℂ) (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ((p0 t ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hh2.toLp h)) : L2R3) : R3 → ℂ) =ᵐ[volume]
      fun y => ∫ ξ : R3, fourierChar (inner ℝ ξ y) • (NLSCriticalH2Part2.phase t ξ * h ξ) := by
  have h1 : p0 t ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hh2.toLp h)) =
      (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t (hh2.toLp h)) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm (p9 t (Lp.fourierTransformₗᵢ R3 ℂ ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hh2.toLp h)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hg1 : Integrable (fun ξ : R3 => p4 t ξ * h ξ) volume :=
    hh1.norm.mono' ((p10 t).aestronglyMeasurable.mul hh1.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, p11, one_mul])
  have hg2 : MemLp (fun ξ : R3 => p4 t ξ * h ξ) 2 volume :=
    hh2.mono ((p10 t).aestronglyMeasurable.mul hh2.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, p11, one_mul])
  have heq : p9 t (hh2.toLp h) = hg2.toLp (fun ξ => p4 t ξ * h ξ) := by
    apply Lp.ext
    filter_upwards [p24 t (hh2.toLp h), hh2.coeFn_toLp, hg2.coeFn_toLp] with ξ ha hb hc
    rw [ha, hb, hc]
  rw [h1, heq]
  refine (p32 hg1 hg2).trans (Eventually.of_forall fun y => ?_)
  rw [Real.fourierInv_eq]
  rfl

private lemma hp116_bridge {t : ℝ} (ht : t ≠ 0) (ψ : SchwartzMap R3 ℂ) :
    ∀ᵐ x : R3, ‖NLSCriticalH2Part2.Ufree t ψ x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖(ψ : R3 → ℂ) y‖ := by
  have h1 := p116 ht ψ.integrable (ψ.memLp 2 volume)
  have htoLp : (ψ.memLp 2 volume).toLp (ψ : R3 → ℂ) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(ψ.memLp 2 volume).coeFn_toLp, SchwartzMap.coeFn_toLp ψ 2 volume] with x hx hy
    rw [hx, hy]
  rw [NLSCriticalH1Proof.p39 t (ψ.memLp 2 volume), htoLp] at h1
  filter_upwards [h1, p25 ψ t] with x hx h25
  have heq : NLSCriticalH2Part2.Ufree t ψ x = p2 ψ t x := (p114 ψ t x).symm
  rw [heq, ← h25]
  exact hx

private lemma hp_L2_bridge (t : ℝ) (ψ : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => ‖NLSCriticalH2Part2.Ufree t ψ x‖ ^ 2) volume ∧
    ∫ x : R3, ‖NLSCriticalH2Part2.Ufree t ψ x‖ ^ 2 = ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2 := by
  have heq : (fun x : R3 => ‖NLSCriticalH2Part2.Ufree t ψ x‖ ^ 2) = fun x : R3 => ‖p2 ψ t x‖ ^ 2 :=
    funext fun x => by rw [show NLSCriticalH2Part2.Ufree t ψ x = p2 ψ t x from (p114 ψ t x).symm]
  rw [heq]
  obtain ⟨hint, hval⟩ := p65 ψ t
  refine ⟨hint, hval.trans ?_⟩
  have h1 : ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (ψ.memLp 2 volume).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    have hcongr : ∫⁻ x : R3, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) =
        ∫⁻ x : R3, ENNReal.ofReal (‖(ψ : R3 → ℂ) x‖ ^ 2) :=
      lintegral_congr_ae ((SchwartzMap.coeFn_toLp ψ 2 volume).mono fun x hx => by dsimp only; rw [hx])
    rw [← hcongr]
    have hlp : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume =
        (∫⁻ x : R3, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, one_div]
      congr 1; refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    have hlt : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume ≠ ⊤ := (Lp.memLp (ψ.toLp 2 volume)).eLpNorm_lt_top.ne
    rw [Lp.norm_def, ← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hlt, hlp, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp h1

private lemma p3_10_7_pow (v : L2R3) :
    (p3 ((10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1)) v) ^ ((10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1)) =
      ∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ (10 / 7 : ℝ)) := by
  have hq : (10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1) = 10 / 7 := by norm_num
  rw [hq]
  change ((∫⁻ x : R3, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ (10 / 7 : ℝ))) ^ (1 / (10 / 7 : ℝ))) ^ (10 / 7 : ℝ) = _
  rw [← ENNReal.rpow_mul, show (1 / (10 / 7 : ℝ)) * (10 / 7 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

theorem solve_H2 : OMA.R_NLSCritical_NLS_apriori_R2_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨Cemb, hCemb_pos, hsob, hpoinc⟩ E₀ L₀ hE₀ hL₀
  obtain ⟨C146, hC146_pos, h146_raw⟩ := p146 (q := 10 / 3) (r := 10 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ch103, hCh103_pos, h68_103⟩ := p68 (q := 10 / 3) (r := 10 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cr103, hCr103_pos, h76_103_raw⟩ := p76 (q₁ := 10 / 3) (r₁ := 10 / 3) (q₂ := 10 / 3) (r₂ := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ch8, hCh8_pos, h68_8⟩ := p68 (q := 8) (r := 12 / 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cr8, hCr8_pos, h76_8_raw⟩ := p76 (q₁ := 8) (r₁ := 12 / 5) (q₂ := 10 / 3) (r₂ := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cstr20, hCstr20_pos, h68_20⟩ := p68 (q := 20 / 3) (r := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hp2_bdd : ∀ φ : SchwartzMap R3 ℂ, ∃ B ≥ (0 : ℝ), ∀ τ x, ‖p2 φ τ x‖ ≤ B := fun φ => by
    refine ⟨∫ ξ : R3, ‖((𝓕 φ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖, integral_nonneg fun _ => norm_nonneg _, fun τ x => ?_⟩
    unfold p2
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (𝓕 φ).integrable.norm (Eventually.of_forall fun ξ => ?_))
    simp [Circle.smul_def, p12, p11]
  let ctx : NLSCriticalH2Part1.H2Part1Ctx :=
    { p0 := p0
      hp0_add := p59
      hp0_adj := p74
      hp0_cont := p30
      hp0_int := p20
      p2 := p2
      hp2_ae := p25
      hp2_cont := p31
      hp2_bdd := hp2_bdd
      p7 := p7
      hp7_cont := fun R => (p18 R).continuous
      hp7_nn := p42
      hp7_le1 := p43
      hp7_one := fun hR x hx => p40 hR hx
      hp7_zero := fun hR x hx => p34 hR hx
      p6 := p6
      hp6_ae := fun j h f g hfg => p41 j h hfg
      hp107 := fun f j h hh => p107 f j hh
      hp182 := p182
      hweak_gen := fun hab hτ₀ v vL2 M2 hv_cd hvL2_ae hvL2_bd hF_cont hF_fin t ht ψ =>
        generic_weak_duhamel hab hτ₀ v vL2 M2 hv_cd hvL2_ae hvL2_bd hF_cont hF_fin t ht ψ
      C146 := C146
      Ch103 := Ch103
      Cr103 := Cr103
      Ch8 := Ch8
      Cr8 := Cr8
      Cemb := Cemb
      hC146_pos := hC146_pos
      hCh103_pos := hCh103_pos
      hCr103_pos := hCr103_pos
      hCh8_pos := hCh8_pos
      hCr8_pos := hCr8_pos
      hCemb_pos := hCemb_pos
      hp146 := fun E hE F hF => by
        have h := h146_raw E hE F hF
        simp_rw [p3_10_7_pow] at h
        rwa [show (1 : ℝ) / ((10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1)) = 7 / 10 by norm_num] at h
      hp68_103 := h68_103
      hp76_103 := fun D hD F hF => by
        have h := h76_103_raw D hD F hF
        simp_rw [p3_10_7_pow] at h
        rwa [show (1 : ℝ) / ((10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1)) = 7 / 10 by norm_num] at h
      hp68_8 := h68_8
      hp76_8 := fun D hD F hF => by
        have h := h76_8_raw D hD F hF
        simp_rw [p3_10_7_pow] at h
        rwa [show (1 : ℝ) / ((10 / 3 : ℝ) / ((10 / 3 : ℝ) - 1)) = 7 / 10 by norm_num] at h
      hsob := hsob
      hpoinc := hpoinc }
  obtain ⟨M₆, hM₆_pos, hglob⟩ := NLSCriticalH2Part1.global_u0_bounds ctx hE₀ hL₀
  have hp68_20_3 : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (f : L2R3),
      (∫⁻ t in Icc (-T) T,
        ((∫⁻ x : R3, ENNReal.ofReal (‖(p0 t f : R3 → ℂ) x‖ ^ (5 / 2 : ℝ))) ^ (2 / 5 : ℝ)) ^ (20 / 3 : ℝ)) ^ (3 / 20 : ℝ) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
    refine ⟨Cstr20, hCstr20_pos, fun T hT f => ?_⟩
    have h := h68_20 T hT f
    simpa only [NLSCriticalH1Proof.p3, NLSCriticalH1Proof.p15,
      show (1 : ℝ) / (5 / 2 : ℝ) = 2 / 5 by norm_num,
      show (1 : ℝ) / (20 / 3 : ℝ) = 3 / 20 by norm_num] using h
  obtain ⟨C_u, hCu_pos, hfree⟩ :=
    NLSCriticalH2Part2.free_wave_B8_interp p0 hp0_fourier_bridge hp68_20_3 hp116_bridge hp_L2_bridge E₀ hE₀
  refine ⟨M₆, hM₆_pos, C_u, hCu_pos, hglob, hfree, ?_⟩
  intro l hl s t₁ t₂ ht₁ ht₂
  exact (OMA.Energy3D.energy_conservation hl s ht₁).trans (OMA.Energy3D.energy_conservation hl s ht₂).symm

end NLSCriticalH2Glue

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R2_H2_R1_H3_R1_H2_R1.H2 :=
  NLSCriticalH2Glue.solve_H2
