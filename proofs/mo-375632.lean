import OMAStatements.S_mo_375632

open Filter Set MeasureTheory
open scoped Topology

namespace OMA.EtaCutoff
open OMA.S_mo_375632

lemma imbalance_eq (n : ℕ) : imbalance n = -4 := by
  unfold imbalance
  push_cast
  ring

lemma gaussian_integrable : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
  simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)

lemma erfc_zero : erfc 0 = 1 := by
  have h : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  unfold erfc
  rw [show (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 by
    simpa using integral_gaussian_Ioi 1]
  field_simp

lemma erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  unfold erfc
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.exp_nonneg _)

lemma erfc_hasDerivAt (x : ℝ) :
    HasDerivAt erfc (-(2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq (y : ℝ) : erfc y = (2 / Real.sqrt Real.pi) *
      ((∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(t ^ 2))) -
        ∫ t : ℝ in (0 : ℝ)..y, Real.exp (-(t ^ 2))) := by
    unfold erfc
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' gaussian_integrable.integrableOn
      gaussian_integrable.integrableOn, sub_sub_cancel]
  rw [show erfc = _ from funext heq]
  simpa only [neg_mul, mul_neg] using
    (h.const_sub (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(t ^ 2)))).const_mul (2 / Real.sqrt Real.pi)

lemma erfc_le (x : ℝ) :
    erfc x ≤ (2 / Real.sqrt Real.pi * Real.exp 1) * Real.exp (-x) := by
  have h : (∫ t : ℝ in Ioi x, Real.exp (-(t ^ 2))) ≤
      ∫ t : ℝ in Ioi x, Real.exp 1 * Real.exp (-t) := by
    apply setIntegral_mono_on gaussian_integrable.integrableOn
      ((integrableOn_exp_neg_Ioi x).const_mul _) measurableSet_Ioi
    intro t _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1 / 2)])
  unfold erfc
  calc
    _ ≤ (2 / Real.sqrt Real.pi) * (∫ t : ℝ in Ioi x, Real.exp 1 * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc]

lemma summable_erfc {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => erfc ((n + 1 : ℝ) * Real.sqrt β)) := by
  have hq : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have h := (summable_geometric_of_lt_one (Real.exp_nonneg (-Real.sqrt β))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hq))).mul_left
      (2 / Real.sqrt Real.pi * Real.exp 1 * Real.exp (-Real.sqrt β))
  refine h.of_nonneg_of_le (fun _ => erfc_nonneg _) fun n => (erfc_le _).trans_eq ?_
  rw [← Real.exp_nat_mul, show -((n + 1 : ℝ) * Real.sqrt β) =
    -Real.sqrt β + (n : ℝ) * -Real.sqrt β by ring, Real.exp_add]
  ring

lemma erfc_scaled_limit (c : ℝ) :
    Tendsto (fun β : ℝ => erfc (c * Real.sqrt β)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun β : ℝ => c * Real.sqrt β) := by fun_prop
  have hc0 : ContinuousAt (fun β : ℝ => c * Real.sqrt β) 0 := hc.continuousAt
  have hd := (erfc_hasDerivAt (c * Real.sqrt 0)).continuousAt.tendsto.comp hc0.tendsto
  simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, erfc_zero] using
    hd.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

lemma cutoff_limit : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
  apply tendsto_atBot.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (-b / 4)
  have hlim : Tendsto
      (fun β : ℝ => ∑ n ∈ Finset.range N, (-4 : ℝ) * erfc ((n + 1 : ℝ) * Real.sqrt β))
      (𝓝[>] 0) (𝓝 ((N : ℝ) * -4)) := by
    simpa using (tendsto_finsetSum (s := Finset.range N)
      (fun n _ => tendsto_const_nhds.mul (erfc_scaled_limit (n + 1))) :
      Tendsto (fun β : ℝ => ∑ n ∈ Finset.range N, (-4 : ℝ) * erfc ((n + 1 : ℝ) * Real.sqrt β))
        (𝓝[>] 0) (𝓝 (∑ _n ∈ Finset.range N, (-4 : ℝ) * 1)))
  have hb : (N : ℝ) * (-4) < b := by linarith
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), (tendsto_order.1 hlim).2 _ hb] with β hβ hsum
  have hle := (summable_erfc hβ).sum_le_tsum (Finset.range N) (fun n _ => erfc_nonneg _)
  have hbound : cutoff β ≤ ∑ n ∈ Finset.range N, (-4 : ℝ) * erfc ((n + 1 : ℝ) * Real.sqrt β) := by
    unfold cutoff
    simp only [imbalance_eq, Int.cast_neg, Int.cast_ofNat, tsum_mul_left, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left hle (by norm_num)
  exact hbound.trans hsum.le

lemma cutoff_not_analytic :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] cutoff := by
  rintro ⟨f, hf, heq⟩
  exact not_tendsto_nhds_of_tendsto_atBot cutoff_limit (f 0)
    (hf.continuousAt.continuousWithinAt.tendsto.congr' heq)

lemma single_limit : Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [one_mul] using erfc_scaled_limit 1

lemma single_not_analytic :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β) := by
  rintro ⟨f, hf, heq⟩
  have hv : f 0 = 1 :=
    tendsto_nhds_unique hf.continuousAt.continuousWithinAt.tendsto (single_limit.congr' heq.symm)
  have hs : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
        (s := Ioi (0 : ℝ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact pow_pos (show 0 < x from hx) 2
  have he : erfc =ᶠ[𝓝[>] (0 : ℝ)] fun x => f (x ^ 2) := by
    filter_upwards [hs.eventually heq, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x h hx
    change f (x ^ 2) = erfc (Real.sqrt (x ^ 2)) at h
    rwa [Real.sqrt_sq (show 0 ≤ x from le_of_lt hx), eq_comm] at h
  have hd := hf.differentiableAt.hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_pow 2 (0 : ℝ))
    (by norm_num : (0 : ℝ) = 0 ^ 2)
  have hd' : HasDerivWithinAt erfc 0 (Ioi (0 : ℝ)) 0 := by
    have hc := hd.hasDerivWithinAt.congr_of_eventuallyEq he (by simpa [erfc_zero] using hv.symm)
    simpa using hc
  have h := (erfc_hasDerivAt 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [hd'.derivWithin (uniqueDiffWithinAt_Ioi 0)] at h
  have hneg : -(2 / Real.sqrt Real.pi) * Real.exp (-((0 : ℝ) ^ 2)) < 0 := by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.exp_pos _)
  exact hneg.ne h.symm

end OMA.EtaCutoff

open OMA.S_mo_375632 OMA.EtaCutoff

theorem OMA.solution : type_of% @OMA.S_mo_375632.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, cutoff_limit, cutoff_not_analytic⟩, single_limit, single_not_analytic⟩
  · intro s hs
    unfold continuedEta
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < s.re), ← tsum_mul_left]
    congr 1
    funext n
    simp only [imbalance_eq, Int.cast_neg, Int.cast_ofNat, div_eq_mul_inv, one_mul]
  · exact analyticAt_const.mul (analyticOn_riemannZeta 0 (by simp))
  · norm_num [continuedEta, riemannZeta_zero]
  · intro β hβ
    simpa only [imbalance_eq, Int.cast_neg, Int.cast_ofNat] using (summable_erfc hβ).mul_left (-4 : ℝ)

