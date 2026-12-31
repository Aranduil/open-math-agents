import OMAStatements.S_mo_44528_c2

namespace OMA.S_mo_44528_c2_Proof

open OMA.S_mo_44528_c2

private lemma covX_eq_covY_add_covZ (H s t : ℝ) :
    covX H s t = covY H s t + covZ H s t := by
  unfold covX covY covZ
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst, min_eq_left hst]
    ring
  · rw [max_eq_left hts, min_eq_right hts]
    ring

private lemma kernelZ_eq_indicator (H t : ℝ) :
    kernelZ H t = (Set.Ioc 0 (t ^ (2 * H) / 2)).indicator (fun _ => (1 : ℝ)) := by
  funext v
  simp [kernelZ, Set.indicator, Set.mem_Ioc]

private lemma kernelZ_mul_eq_indicator {H s t : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (fun v => kernelZ H s v * kernelZ H t v) =
      (Set.Ioc 0 (min s t ^ (2 * H) / 2)).indicator (fun _ => (1 : ℝ)) := by
  have h2H : 0 ≤ 2 * H := by linarith
  have hmin : min (s ^ (2 * H) / 2) (t ^ (2 * H) / 2) = min s t ^ (2 * H) / 2 := by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, min_eq_left]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hs hst h2H) (by norm_num)
    · rw [min_eq_right hts, min_eq_right]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht hts h2H) (by norm_num)
  funext v
  by_cases hv : v ∈ Set.Ioc 0 (min s t ^ (2 * H) / 2)
  · rw [Set.indicator_of_mem hv]
    have hv' : 0 < v ∧ v ≤ min (s ^ (2 * H) / 2) (t ^ (2 * H) / 2) := by
      rw [hmin]
      exact hv
    have hv1 : 0 < v ∧ v ≤ s ^ (2 * H) / 2 := ⟨hv'.1, le_trans hv'.2 (min_le_left _ _)⟩
    have hv2 : 0 < v ∧ v ≤ t ^ (2 * H) / 2 := ⟨hv'.1, le_trans hv'.2 (min_le_right _ _)⟩
    simp [kernelZ, hv1, hv2]
  · rw [Set.indicator_of_notMem hv]
    by_cases h1 : 0 < v ∧ v ≤ s ^ (2 * H) / 2
    · by_cases h2 : 0 < v ∧ v ≤ t ^ (2 * H) / 2
      · exfalso
        apply hv
        refine ⟨h1.1, ?_⟩
        rw [← hmin]
        exact le_min h1.2 h2.2
      · unfold kernelZ
        rw [if_pos h1, if_neg h2, mul_zero]
    · unfold kernelZ
      rw [if_neg h1, zero_mul]

private lemma memLp_kernelZ (H t : ℝ) :
    MeasureTheory.MemLp (kernelZ H t) 2 MeasureTheory.volume := by
  rw [kernelZ_eq_indicator]
  exact MeasureTheory.memLp_indicator_const 2 measurableSet_Ioc (1 : ℝ)
    (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

private lemma integrable_kernelZ_mul {H s t : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun v => kernelZ H s v * kernelZ H t v) MeasureTheory.volume := by
  rw [kernelZ_mul_eq_indicator hH hs ht]
  exact (MeasureTheory.integrableOn_const
    (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioc

private lemma integral_kernelZ_mul {H s t : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ v, kernelZ H s v * kernelZ H t v) = covZ H s t := by
  rw [kernelZ_mul_eq_indicator hH hs ht, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  have hnn : 0 ≤ min s t ^ (2 * H) / 2 :=
    div_nonneg (Real.rpow_nonneg (le_min hs ht) _) (by norm_num)
  rw [smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hnn, covZ]

private lemma isPosSemidef_of_kernel {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (K : ℝ → ℝ → ℝ) (φ : ℝ → α → ℝ)
    (hint : ∀ s t, 0 ≤ s → 0 ≤ t → MeasureTheory.Integrable (fun x => φ s x * φ t x) μ)
    (hrep : ∀ s t, 0 ≤ s → 0 ≤ t → (∫ x, φ s x * φ t x ∂μ) = K s t) :
    IsPosSemidef K := by
  intro n t c ht
  have hterm : ∀ i j : Fin n,
      c i * c j * K (t i) (t j) = ∫ x, c i * c j * (φ (t i) x * φ (t j) x) ∂μ := by
    intro i j
    rw [← hrep (t i) (t j) (ht i) (ht j), ← MeasureTheory.integral_const_mul]
  simp_rw [hterm]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, (∫ x, c i * c j * (φ (t i) x * φ (t j) x) ∂μ) =
        ∫ x, ∑ j : Fin n, c i * c j * (φ (t i) x * φ (t j) x) ∂μ := by
    intro i
    rw [← MeasureTheory.integral_finsetSum]
    intro j _
    exact (hint (t i) (t j) (ht i) (ht j)).const_mul (c i * c j)
  simp_rw [hinner]
  rw [← MeasureTheory.integral_finsetSum]
  · refine MeasureTheory.integral_nonneg (fun x => ?_)
    have hsq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (φ (t i) x * φ (t j) x) =
        (∑ i : Fin n, c i * φ (t i) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hsq]
    exact sq_nonneg _
  · intro i _
    exact MeasureTheory.integrable_finsetSum _ (fun j _ =>
      (hint (t i) (t j) (ht i) (ht j)).const_mul (c i * c j))

private lemma isPosSemidef_covZ {H : ℝ} (hH : 0 < H) : IsPosSemidef (covZ H) :=
  isPosSemidef_of_kernel (covZ H) (kernelZ H)
    (fun _ _ hs ht => integrable_kernelZ_mul hH hs ht)
    (fun _ _ hs ht => integral_kernelZ_mul hH hs ht)

private noncomputable def levyIntegrand (H w : ℝ) : ℝ :=
  (1 - Real.exp (-w)) * w ^ (-(1 + 2 * H))

private lemma measurable_levyIntegrand (H : ℝ) : Measurable (levyIntegrand H) :=
  (measurable_const.sub (Real.measurable_exp.comp measurable_neg)).mul
    (measurable_id.pow_const _)

private lemma levyIntegrand_nonneg {H w : ℝ} (hw : 0 < w) : 0 ≤ levyIntegrand H w := by
  refine mul_nonneg ?_ (Real.rpow_nonneg hw.le _)
  have hexp : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma integrableOn_levyIntegrand {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    MeasureTheory.IntegrableOn (levyIntegrand H) (Set.Ioi 0) MeasureTheory.volume := by
  have hIoc : MeasureTheory.IntegrableOn (levyIntegrand H) (Set.Ioc 0 1) MeasureTheory.volume := by
    have hdom : MeasureTheory.IntegrableOn (fun w : ℝ => w ^ (-(2 * H)))
        (Set.Ioc 0 1) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -(2 * H)))
    refine hdom.mono' (measurable_levyIntegrand H).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with w hw
    have hw0 : 0 < w := hw.1
    have hnn : 0 ≤ levyIntegrand H w := levyIntegrand_nonneg hw0
    rw [Real.norm_of_nonneg hnn]
    have h1 : 1 - Real.exp (-w) ≤ w := by
      have := Real.add_one_le_exp (-w)
      linarith
    calc
      (1 - Real.exp (-w)) * w ^ (-(1 + 2 * H))
          ≤ w * w ^ (-(1 + 2 * H)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hw0.le _)
      _ = w ^ (1 : ℝ) * w ^ (-(1 + 2 * H)) := by rw [Real.rpow_one]
      _ = w ^ (1 + -(1 + 2 * H)) := (Real.rpow_add hw0 _ _).symm
      _ = w ^ (-(2 * H)) := by ring_nf
  have hIoi : MeasureTheory.IntegrableOn (levyIntegrand H) (Set.Ioi 1) MeasureTheory.volume := by
    have hdom : MeasureTheory.IntegrableOn (fun w : ℝ => w ^ (-(1 + 2 * H)))
        (Set.Ioi 1) MeasureTheory.volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * H) < -1) zero_lt_one
    refine hdom.mono' (measurable_levyIntegrand H).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := lt_trans zero_lt_one hw
    have hnn : 0 ≤ levyIntegrand H w := levyIntegrand_nonneg hw0
    rw [Real.norm_of_nonneg hnn]
    have h1 : 1 - Real.exp (-w) ≤ 1 := by
      have := Real.exp_pos (-w)
      linarith
    calc
      (1 - Real.exp (-w)) * w ^ (-(1 + 2 * H))
          ≤ 1 * w ^ (-(1 + 2 * H)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hw0.le _)
      _ = w ^ (-(1 + 2 * H)) := one_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

private lemma levyNorm_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) : 0 < levyNorm H := by
  have hint : MeasureTheory.IntegrableOn (levyIntegrand H) (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_levyIntegrand hH0 hH1
  let c : ℝ := (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + 2 * H))
  have hcpos : 0 < c := by
    refine mul_pos ?_ (Real.rpow_pos_of_pos (by norm_num) _)
    have hexp : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hw =>
    lt_trans zero_lt_one hw.1
  have hbound : ∀ w ∈ Set.Ioc (1 : ℝ) 2, c ≤ levyIntegrand H w := by
    intro w hw
    have hw1 : 1 < w := hw.1
    have hw2 : w ≤ 2 := hw.2
    have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-w) := by
      have hexp : Real.exp (-w) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h2 : (2 : ℝ) ^ (-(1 + 2 * H)) ≤ w ^ (-(1 + 2 * H)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hw2 (by linarith)
    have h1nn : 0 ≤ 1 - Real.exp (-1) := by
      have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (le_trans h1nn h1)
  have hconst_int : (∫ _ in Set.Ioc (1 : ℝ) 2, c) = c := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1)]
    norm_num
  have hle1 : (∫ _ in Set.Ioc (1 : ℝ) 2, c) ≤ ∫ w in Set.Ioc (1 : ℝ) 2, levyIntegrand H w := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint.mono_set hsub) measurableSet_Ioc hbound
  have hle2 : (∫ w in Set.Ioc (1 : ℝ) 2, levyIntegrand H w) ≤
      ∫ w in Set.Ioi (0 : ℝ), levyIntegrand H w := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
    exact levyIntegrand_nonneg hw
  change 0 < ∫ w in Set.Ioi (0 : ℝ), levyIntegrand H w
  linarith

private lemma integrableOn_scaled_levy {H a : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => (1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H)))
      (Set.Ioi 0) MeasureTheory.volume := by
  rcases ha.eq_or_lt with rfl | hapos
  · have hzero : (fun u : ℝ => (1 - Real.exp (-u * 0)) * u ^ (-(1 + 2 * H))) = 0 := by
      funext u
      simp
    rw [hzero]
    exact MeasureTheory.integrableOn_zero
  · have hbase : MeasureTheory.Integrable ((Set.Ioi (0 : ℝ)).indicator (levyIntegrand H))
        MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_levyIntegrand hH0 hH1)
    have hcomp : MeasureTheory.Integrable
        (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (levyIntegrand H) (a * u))
        MeasureTheory.volume :=
      (MeasureTheory.integrable_comp_mul_left_iff _ hapos.ne').mpr hbase
    have heq_ind : (Set.Ioi (0 : ℝ)).indicator (fun u => levyIntegrand H (a * u)) =
        fun u => (Set.Ioi (0 : ℝ)).indicator (levyIntegrand H) (a * u) := by
      funext u
      by_cases hu : 0 < u
      · have hau : 0 < a * u := mul_pos hapos hu
        simp [Set.indicator, Set.mem_Ioi, hu, hau]
      · have hau : ¬ 0 < a * u := fun h => hu ((mul_pos_iff_of_pos_left hapos).mp h)
        simp [Set.indicator, Set.mem_Ioi, hu, hau]
    have hcomp_on : MeasureTheory.IntegrableOn (fun u : ℝ => levyIntegrand H (a * u))
        (Set.Ioi 0) MeasureTheory.volume := by
      rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi, heq_ind]
      exact hcomp
    have hscaled : MeasureTheory.IntegrableOn
        (fun u : ℝ => a ^ (1 + 2 * H) * levyIntegrand H (a * u))
        (Set.Ioi 0) MeasureTheory.volume :=
      hcomp_on.const_mul (a ^ (1 + 2 * H))
    refine hscaled.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    simp only [levyIntegrand]
    rw [Real.mul_rpow hapos.le hu0.le]
    have hmul : a ^ (1 + 2 * H) * a ^ (-(1 + 2 * H)) = 1 := by
      rw [← Real.rpow_add hapos]
      simp
    have hexp : -(a * u) = -u * a := by ring
    rw [hexp]
    calc
      a ^ (1 + 2 * H) * ((1 - Real.exp (-u * a)) * (a ^ (-(1 + 2 * H)) * u ^ (-(1 + 2 * H))))
          = (a ^ (1 + 2 * H) * a ^ (-(1 + 2 * H))) *
              ((1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H))) := by ring
      _ = (1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H)) := by rw [hmul, one_mul]

private lemma integral_scaled_levy {H a : ℝ} (hH0 : 0 < H) (ha : 0 ≤ a) :
    (∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H))) =
      a ^ (2 * H) * levyNorm H := by
  rcases ha.eq_or_lt with rfl | hapos
  · have h2H : (2 * H : ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow h2H]
  · have hcongr : (∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H))) =
        ∫ u in Set.Ioi (0 : ℝ), a ^ (1 + 2 * H) * levyIntegrand H (a * u) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu0 : 0 < u := hu
      simp only [levyIntegrand]
      rw [Real.mul_rpow hapos.le hu0.le]
      have hmul : a ^ (1 + 2 * H) * a ^ (-(1 + 2 * H)) = 1 := by
        rw [← Real.rpow_add hapos]
        simp
      have hexp : -(a * u) = -u * a := by ring
      rw [hexp]
      calc
        (1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H))
            = (a ^ (1 + 2 * H) * a ^ (-(1 + 2 * H))) *
                ((1 - Real.exp (-u * a)) * u ^ (-(1 + 2 * H))) := by rw [hmul, one_mul]
        _ = a ^ (1 + 2 * H) *
              ((1 - Real.exp (-u * a)) * (a ^ (-(1 + 2 * H)) * u ^ (-(1 + 2 * H)))) := by ring
    rw [hcongr, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (levyIntegrand H) (0 : ℝ) hapos]
    rw [mul_zero, smul_eq_mul]
    have hpow : a ^ (1 + 2 * H) * a⁻¹ = a ^ (2 * H) := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add hapos]
      ring_nf
    change a ^ (1 + 2 * H) * (a⁻¹ * levyNorm H) = a ^ (2 * H) * levyNorm H
    rw [← mul_assoc, hpow]

private noncomputable def upperY (u r : ℝ) : ℝ :=
  Real.exp (2 * u * r) - Real.exp (u * r)

private lemma upperY_nonneg {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) : 0 ≤ upperY u r := by
  unfold upperY
  have hle : u * r ≤ 2 * u * r := by nlinarith
  linarith [Real.exp_le_exp.mpr hle]

private lemma upperY_mono {u r₁ r₂ : ℝ} (hu : 0 < u) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    upperY u r₁ ≤ upperY u r₂ := by
  have hfact : ∀ r : ℝ, upperY u r = Real.exp (u * r) * (Real.exp (u * r) - 1) := by
    intro r
    unfold upperY
    have h2 : 2 * u * r = u * r + u * r := by ring
    rw [h2, Real.exp_add]
    ring
  rw [hfact r₁, hfact r₂]
  have hur : u * r₁ ≤ u * r₂ := mul_le_mul_of_nonneg_left hle hu.le
  have h1 : Real.exp (u * r₁) ≤ Real.exp (u * r₂) := Real.exp_le_exp.mpr hur
  have h2 : Real.exp (u * r₁) - 1 ≤ Real.exp (u * r₂) - 1 := by linarith
  have hnn1 : 0 ≤ Real.exp (u * r₁) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (u * r₁) := Real.one_le_exp (mul_nonneg hu.le hr₁)
    linarith
  exact mul_le_mul h1 h2 hnn1 (Real.exp_pos _).le

private lemma kernelY_nonneg {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (p : ℝ × ℝ) :
    0 ≤ kernelY H t p := by
  unfold kernelY
  split_ifs with h
  · have hL : 0 < 2 * levyNorm H := by linarith [levyNorm_pos hH0 hH1]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg h.1.le _)
  · exact le_rfl

private lemma measurable_kernelY (H t : ℝ) : Measurable (kernelY H t) := by
  have hset : MeasurableSet
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ Real.exp (2 * p.1 * t) - Real.exp (p.1 * t)} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Real.exp (2 * p.1 * t) - Real.exp (p.1 * t)} := by
      refine measurableSet_le measurable_snd ?_
      exact (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).mul measurable_const)).sub
        (Real.measurable_exp.comp (measurable_fst.mul measurable_const))
    exact h1.inter (h2.inter h3)
  have hthen : Measurable (fun p : ℝ × ℝ =>
      (2 * levyNorm H) ^ (-(1 : ℝ) / 2) * Real.exp (-p.1 * t) * p.1 ^ (-(1 + 2 * H) / 2)) := by
    refine (measurable_const.mul ?_).mul (measurable_fst.pow_const _)
    exact Real.measurable_exp.comp (measurable_fst.neg.mul measurable_const)
  exact Measurable.ite hset hthen measurable_const

private lemma kernelY_mul_eq {H s t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u v : ℝ) :
    kernelY H s (u, v) * kernelY H t (u, v) =
      if 0 < u ∧ 0 < v ∧ v ≤ upperY u (min s t) then
        (2 * levyNorm H)⁻¹ * Real.exp (-u * (s + t)) * u ^ (-(1 + 2 * H))
      else
        0 := by
  have hL : 0 < 2 * levyNorm H := by linarith [levyNorm_pos hH0 hH1]
  have hcond : (0 < u ∧ 0 < v ∧ v ≤ upperY u s) ∧ (0 < u ∧ 0 < v ∧ v ≤ upperY u t) ↔
      0 < u ∧ 0 < v ∧ v ≤ upperY u (min s t) := by
    constructor
    · rintro ⟨⟨hu, hv, hvs⟩, ⟨_, _, hvt⟩⟩
      refine ⟨hu, hv, ?_⟩
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst]; exact hvs
      · rw [min_eq_right hts]; exact hvt
    · rintro ⟨hu, hv, hvm⟩
      refine ⟨⟨hu, hv, le_trans hvm (upperY_mono hu (le_min hs ht) (min_le_left s t))⟩,
        ⟨hu, hv, le_trans hvm (upperY_mono hu (le_min hs ht) (min_le_right s t))⟩⟩
  by_cases h : 0 < u ∧ 0 < v ∧ v ≤ upperY u (min s t)
  · have hboth := hcond.mpr h
    have hscond : 0 < u ∧ 0 < v ∧ v ≤ Real.exp (2 * u * s) - Real.exp (u * s) := hboth.1
    have htcond : 0 < u ∧ 0 < v ∧ v ≤ Real.exp (2 * u * t) - Real.exp (u * t) := hboth.2
    rw [if_pos h]
    unfold kernelY
    rw [if_pos hscond, if_pos htcond]
    have hC : (2 * levyNorm H) ^ (-(1 : ℝ) / 2) * (2 * levyNorm H) ^ (-(1 : ℝ) / 2) =
        (2 * levyNorm H)⁻¹ := by
      rw [← Real.rpow_add hL]
      have hhalf : -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 := by ring
      rw [hhalf, Real.rpow_neg_one]
    have hE : Real.exp (-u * s) * Real.exp (-u * t) = Real.exp (-u * (s + t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hU : u ^ (-(1 + 2 * H) / 2) * u ^ (-(1 + 2 * H) / 2) = u ^ (-(1 + 2 * H)) := by
      rw [← Real.rpow_add h.1]
      congr 1
      ring
    calc
      ((2 * levyNorm H) ^ (-(1 : ℝ) / 2) * Real.exp (-u * s) * u ^ (-(1 + 2 * H) / 2)) *
          ((2 * levyNorm H) ^ (-(1 : ℝ) / 2) * Real.exp (-u * t) * u ^ (-(1 + 2 * H) / 2))
          = ((2 * levyNorm H) ^ (-(1 : ℝ) / 2) * (2 * levyNorm H) ^ (-(1 : ℝ) / 2)) *
              (Real.exp (-u * s) * Real.exp (-u * t)) *
              (u ^ (-(1 + 2 * H) / 2) * u ^ (-(1 + 2 * H) / 2)) := by ring
      _ = (2 * levyNorm H)⁻¹ * Real.exp (-u * (s + t)) * u ^ (-(1 + 2 * H)) := by
        rw [hC, hE, hU]
  · rw [if_neg h]
    have hnboth : ¬ ((0 < u ∧ 0 < v ∧ v ≤ upperY u s) ∧ (0 < u ∧ 0 < v ∧ v ≤ upperY u t)) :=
      fun hb => h (hcond.mp hb)
    by_cases hscond : 0 < u ∧ 0 < v ∧ v ≤ upperY u s
    · have htcond : ¬ (0 < u ∧ 0 < v ∧ v ≤ upperY u t) := fun ht' => hnboth ⟨hscond, ht'⟩
      simp only [kernelY, upperY] at hscond htcond ⊢
      rw [if_pos hscond, if_neg htcond, mul_zero]
    · simp only [kernelY, upperY] at hscond ⊢
      rw [if_neg hscond, zero_mul]

private lemma exp_min_identity (u s t : ℝ) :
    Real.exp (-u * (s + t)) * upperY u (min s t) =
      (1 - Real.exp (-u * max s t)) - (1 - Real.exp (-u * |t - s|)) := by
  unfold upperY
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    have h1 : -u * (s + t) + 2 * u * s = -u * (t - s) := by ring
    have h2 : -u * (s + t) + u * s = -u * t := by ring
    rw [h1, h2]
    ring
  · rw [min_eq_right hts, max_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]
    have h1 : -u * (s + t) + 2 * u * t = -u * -(t - s) := by ring
    have h2 : -u * (s + t) + u * t = -u * s := by ring
    rw [h1, h2]
    ring

private lemma covY_nonneg {H s t : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ covY H s t := by
  unfold covY
  have hle : |t - s| ≤ max s t := by
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith
    · rw [max_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]
      linarith
  have hrpow : |t - s| ^ (2 * H) ≤ max s t ^ (2 * H) :=
    Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)
  linarith

private lemma lintegral_kernelY_mul {H s t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫⁻ p, ENNReal.ofReal (kernelY H s p * kernelY H t p) ∂MeasureTheory.volume) =
      ENNReal.ofReal (covY H s t) := by
  have hLpos : 0 < levyNorm H := levyNorm_pos hH0 hH1
  have hFmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (kernelY H s p * kernelY H t p)) :=
    ((measurable_kernelY H s).mul (measurable_kernelY H t)).ennreal_ofReal
  change (∫⁻ p, ENNReal.ofReal (kernelY H s p * kernelY H t p)
    ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = ENNReal.ofReal (covY H s t)
  rw [MeasureTheory.lintegral_prod _ hFmeas.aemeasurable]
  let h : ℝ → ℝ := fun u =>
    (2 * levyNorm H)⁻¹ *
      ((1 - Real.exp (-u * max s t)) * u ^ (-(1 + 2 * H)) -
        (1 - Real.exp (-u * |t - s|)) * u ^ (-(1 + 2 * H)))
  have hinner : ∀ u : ℝ,
      (∫⁻ v, ENNReal.ofReal (kernelY H s (u, v) * kernelY H t (u, v)) ∂MeasureTheory.volume) =
        (Set.Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (h u)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · have hu0 : 0 < u := hu
      rw [Set.indicator_of_mem hu]
      let c : ℝ := (2 * levyNorm H)⁻¹ * Real.exp (-u * (s + t)) * u ^ (-(1 + 2 * H))
      have hc_nn : 0 ≤ c := by
        refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Real.rpow_nonneg hu0.le _)
        exact inv_nonneg.mpr (by linarith)
      have hfun : (fun v : ℝ => ENNReal.ofReal (kernelY H s (u, v) * kernelY H t (u, v))) =
          (Set.Ioc 0 (upperY u (min s t))).indicator (fun _ => ENNReal.ofReal c) := by
        funext v
        rw [kernelY_mul_eq hH0 hH1 hs ht u v]
        by_cases hv : v ∈ Set.Ioc 0 (upperY u (min s t))
        · rw [Set.indicator_of_mem hv, if_pos ⟨hu0, hv.1, hv.2⟩]
        · rw [Set.indicator_of_notMem hv, if_neg (fun h' => hv ⟨h'.2.1, h'.2.2⟩),
            ENNReal.ofReal_zero]
      rw [hfun, MeasureTheory.lintegral_indicator_const measurableSet_Ioc,
        Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hc_nn]
      congr 1
      have h_alg : c * upperY u (min s t) = h u := by
        simp only [c, h]
        have hident := exp_min_identity u s t
        calc
          (2 * levyNorm H)⁻¹ * Real.exp (-u * (s + t)) * u ^ (-(1 + 2 * H)) * upperY u (min s t)
              = (2 * levyNorm H)⁻¹ *
                  (Real.exp (-u * (s + t)) * upperY u (min s t)) * u ^ (-(1 + 2 * H)) := by ring
          _ = (2 * levyNorm H)⁻¹ *
                ((1 - Real.exp (-u * max s t)) - (1 - Real.exp (-u * |t - s|))) *
                u ^ (-(1 + 2 * H)) := by rw [hident]
          _ = (2 * levyNorm H)⁻¹ *
                ((1 - Real.exp (-u * max s t)) * u ^ (-(1 + 2 * H)) -
                  (1 - Real.exp (-u * |t - s|)) * u ^ (-(1 + 2 * H))) := by ring
      exact h_alg
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun v : ℝ => ENNReal.ofReal (kernelY H s (u, v) * kernelY H t (u, v))) =
          fun _ => 0 := by
        funext v
        rw [kernelY_mul_eq hH0 hH1 hs ht u v, if_neg (fun h' => hu h'.1), ENNReal.ofReal_zero]
      rw [hzero, MeasureTheory.lintegral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioi]
  have hmax_nn : 0 ≤ max s t := le_max_of_le_left hs
  have hint1 := integrableOn_scaled_levy hH0 hH1 hmax_nn
  have hint2 := integrableOn_scaled_levy hH0 hH1 (abs_nonneg (t - s))
  have hint_h : MeasureTheory.IntegrableOn h (Set.Ioi 0) MeasureTheory.volume :=
    (hint1.sub hint2).const_mul (2 * levyNorm H)⁻¹
  have hnonneg_h : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] h := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hident := exp_min_identity u s t
    have heq : h u = (2 * levyNorm H)⁻¹ *
        (Real.exp (-u * (s + t)) * upperY u (min s t)) * u ^ (-(1 + 2 * H)) := by
      simp only [h]
      rw [hident]
      ring
    rw [heq]
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (by linarith))
        (mul_nonneg (Real.exp_pos _).le (upperY_nonneg hu0 (le_min hs ht))))
      (Real.rpow_nonneg hu0.le _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_h hnonneg_h]
  congr 1
  simp only [h]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint1 hint2,
    integral_scaled_levy hH0 hmax_nn,
    integral_scaled_levy hH0 (abs_nonneg (t - s))]
  have hLne : levyNorm H ≠ 0 := hLpos.ne'
  unfold covY
  field_simp [hLne]

private lemma integrable_kernelY_mul {H s t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun p => kernelY H s p * kernelY H t p) MeasureTheory.volume := by
  refine ⟨((measurable_kernelY H s).mul (measurable_kernelY H t)).aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
  have heq : (fun p : ℝ × ℝ => ‖kernelY H s p * kernelY H t p‖ₑ) =
      (fun p : ℝ × ℝ => ENNReal.ofReal (kernelY H s p * kernelY H t p)) := by
    funext p
    exact Real.enorm_eq_ofReal (mul_nonneg (kernelY_nonneg hH0 hH1 p) (kernelY_nonneg hH0 hH1 p))
  rw [heq, lintegral_kernelY_mul hH0 hH1 hs ht]
  exact ENNReal.ofReal_lt_top

private lemma integral_kernelY_mul {H s t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ p, kernelY H s p * kernelY H t p) = covY H s t := by
  have hint := integrable_kernelY_mul hH0 hH1 hs ht
  have hnn : 0 ≤ᵐ[MeasureTheory.volume] (fun p => kernelY H s p * kernelY H t p) :=
    Filter.Eventually.of_forall (fun p =>
      mul_nonneg (kernelY_nonneg hH0 hH1 p) (kernelY_nonneg hH0 hH1 p))
  have hof : ENNReal.ofReal (∫ p, kernelY H s p * kernelY H t p) =
      ENNReal.ofReal (covY H s t) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact lintegral_kernelY_mul hH0 hH1 hs ht
  have hint_nn : 0 ≤ ∫ p, kernelY H s p * kernelY H t p :=
    MeasureTheory.integral_nonneg (fun p =>
      mul_nonneg (kernelY_nonneg hH0 hH1 p) (kernelY_nonneg hH0 hH1 p))
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn (covY_nonneg hH0 hs ht)).mp hof

private lemma memLp_kernelY {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht : 0 ≤ t) :
    MeasureTheory.MemLp (kernelY H t) 2 MeasureTheory.volume := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq (measurable_kernelY H t).aestronglyMeasurable]
  simpa [sq] using integrable_kernelY_mul hH0 hH1 ht ht

private lemma covY_half (s t : ℝ) :
    covY (1 / 2) s t = min s t / 2 ∧ covY (1 / 2) s t = covZ (1 / 2) s t := by
  have h2 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h1 : covY (1 / 2) s t = min s t / 2 := by
    unfold covY
    rw [h2, Real.rpow_one, Real.rpow_one]
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst, min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]
      ring
    · rw [max_eq_left hts, min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]
      ring
  have h3 : covZ (1 / 2) s t = min s t / 2 := by
    unfold covZ
    rw [h2, Real.rpow_one]
  exact ⟨h1, h1.trans h3.symm⟩

private lemma isPosSemidef_covY_of_le_half {H : ℝ} (hH0 : 0 < H) (hHle : H ≤ 1 / 2) :
    IsPosSemidef (covY H) := by
  rcases hHle.lt_or_eq with hHlt | rfl
  · exact isPosSemidef_of_kernel (covY H) (kernelY H)
      (fun _ _ hs ht => integrable_kernelY_mul hH0 hHlt hs ht)
      (fun _ _ hs ht => integral_kernelY_mul hH0 hHlt hs ht)
  · intro n t c ht
    have hpsd := isPosSemidef_covZ (by norm_num : (0 : ℝ) < 1 / 2) n t c ht
    have heq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * covY (1 / 2) (t i) (t j) =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * covZ (1 / 2) (t i) (t j) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [(covY_half (t i) (t j)).2]
    rw [heq]
    exact hpsd

private lemma le_half_of_isPosSemidef_covY {H : ℝ} (hpsd : IsPosSemidef (covY H)) :
    H ≤ 1 / 2 := by
  by_contra hnot
  have hgt : 1 / 2 < H := lt_of_not_ge hnot
  let α : ℝ := 2 * H
  have hα : 1 < α := by dsimp [α]; linarith
  have hα1 : 0 < α - 1 := by linarith
  let ε : ℝ := (1 / 2 : ℝ) ^ ((α - 1)⁻¹)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hε1 : ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hα1)
  have h1mε0 : 0 < 1 - ε := by linarith
  have h1mε1 : 1 - ε < 1 := by linarith
  let t : Fin 2 → ℝ := ![1 - ε, 1]
  let c : Fin 2 → ℝ := ![1, -1]
  have ht : ∀ i : Fin 2, 0 ≤ t i := by
    intro i
    fin_cases i
    · simp [t]; linarith
    · simp [t]
  have hQ := hpsd 2 t c ht
  have hQeval : ∑ i : Fin 2, ∑ j : Fin 2, c i * c j * covY H (t i) (t j) =
      ((1 - ε) ^ α - 1 + 2 * ε ^ α) / 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, t, c, covY]
    have hαne : (2 * H : ℝ) ≠ 0 := by linarith
    have hmax1 : max (1 - ε) 1 = 1 := max_eq_right (by linarith)
    have hmax2 : max 1 (1 - ε) = 1 := max_eq_left (by linarith)
    have habs1 : |1 - (1 - ε)| = ε := by
      have : 1 - (1 - ε) = ε := by ring
      rw [this, abs_of_pos hε0]
    have habs2 : |(1 - ε) - 1| = ε := by
      have : (1 - ε) - 1 = -ε := by ring
      rw [this, abs_neg, abs_of_pos hε0]
    rw [max_self, max_self, sub_self, sub_self, abs_zero, Real.zero_rpow hαne,
      hmax1, hmax2, habs1, habs2, Real.one_rpow]
    dsimp [α]
    ring
  rw [hQeval] at hQ
  have hlt : (1 - ε) ^ α < 1 - ε := by
    have := Real.rpow_lt_rpow_of_exponent_gt h1mε0 h1mε1 hα
    rwa [Real.rpow_one] at this
  have h2ε : 2 * ε ^ α = ε := by
    have hsplit : α = 1 + (α - 1) := by ring
    have hpow : ε ^ (α - 1) = 1 / 2 := by
      dsimp [ε]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), inv_mul_cancel₀ hα1.ne', Real.rpow_one]
    rw [hsplit, Real.rpow_add hε0, Real.rpow_one, hpow]
    ring
  linarith

private lemma isPosSemidef_covX_of_le_half {H : ℝ} (hH0 : 0 < H) (hHle : H ≤ 1 / 2) :
    IsPosSemidef (covX H) := by
  intro n t c ht
  have hY := isPosSemidef_covY_of_le_half hH0 hHle n t c ht
  have hZ := isPosSemidef_covZ hH0 n t c ht
  have hsum : ∑ i : Fin n, ∑ j : Fin n, c i * c j * covX H (t i) (t j) =
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * covY H (t i) (t j)) +
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * covZ H (t i) (t j)) := by
    simp_rw [covX_eq_covY_add_covZ, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  linarith

end OMA.S_mo_44528_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_44528_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H s t hH0 _ hs ht
    exact ⟨OMA.S_mo_44528_c2_Proof.covX_eq_covY_add_covZ H s t,
      OMA.S_mo_44528_c2_Proof.memLp_kernelZ H t,
      OMA.S_mo_44528_c2_Proof.integrable_kernelZ_mul hH0 hs ht,
      OMA.S_mo_44528_c2_Proof.integral_kernelZ_mul hH0 hs ht⟩
  · intro H hH0 _
    exact OMA.S_mo_44528_c2_Proof.isPosSemidef_covZ hH0
  · intro H hH0 hH1
    refine ⟨OMA.S_mo_44528_c2_Proof.levyNorm_pos hH0 hH1,
      OMA.S_mo_44528_c2_Proof.integrableOn_levyIntegrand hH0 hH1, ?_⟩
    intro s t hs ht
    exact ⟨OMA.S_mo_44528_c2_Proof.memLp_kernelY hH0 hH1 ht,
      OMA.S_mo_44528_c2_Proof.integrable_kernelY_mul hH0 hH1 hs ht,
      OMA.S_mo_44528_c2_Proof.integral_kernelY_mul hH0 hH1 hs ht⟩
  · intro s t _ _
    exact OMA.S_mo_44528_c2_Proof.covY_half s t
  · intro H hH0 _
    exact ⟨OMA.S_mo_44528_c2_Proof.le_half_of_isPosSemidef_covY,
      OMA.S_mo_44528_c2_Proof.isPosSemidef_covY_of_le_half hH0⟩
  · intro H hH0 hHle
    exact OMA.S_mo_44528_c2_Proof.isPosSemidef_covX_of_le_half hH0 hHle
