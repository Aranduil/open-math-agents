import OMAStatements.S_mo_208743_c2

open MeasureTheory Set Filter Topology
open scoped Matrix
open OMA.S_mo_208743_c2

namespace OMA.P_mo_208743_c2

/-! ### Helpers -/

private lemma integrable_exp_neg_sq :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  convert h using 1 with x
  ring_nf

private lemma integrable_exp_neg_c_sq_add (c : ℝ) (hc : 0 < c) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(c * x ^ 2) + s * x)) volume := by
  have hbase : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    have h := integrable_exp_neg_mul_sq hc
    convert h using 1 with u
    ring_nf
  have hshift := (hbase.comp_sub_right (s / (2 * c))).const_mul (Real.exp (s ^ 2 / (4 * c)))
  refine hshift.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  field_simp [hc.ne']
  ring

private lemma abs_sinh_le_exp (x R : ℝ) (hx : |x| ≤ R) :
    |Real.sinh x| ≤ Real.exp R := by
  rw [Real.sinh_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 : |Real.exp x - Real.exp (-x)| ≤ Real.exp x + Real.exp (-x) := by
    calc |Real.exp x - Real.exp (-x)|
        ≤ |Real.exp x| + |Real.exp (-x)| := abs_sub _ _
      _ = Real.exp x + Real.exp (-x) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h2 : Real.exp x ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have h3 : Real.exp (-x) ≤ Real.exp R := Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)
  linarith

private lemma abs_cosh_le_exp (x R : ℝ) (hx : |x| ≤ R) :
    |Real.cosh x| ≤ Real.exp R := by
  rw [Real.cosh_eq, abs_of_pos (by positivity)]
  have h2 : Real.exp x ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have h3 : Real.exp (-x) ≤ Real.exp R := Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)
  linarith

private lemma exp_neg_sq_mul_exp (a b : ℝ) :
    Real.exp a * Real.exp b = Real.exp (a + b) := (Real.exp_add a b).symm

/-! ### Part 1: Half-Gaussian integral and `I 1` -/

private lemma half_gaussian :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2))) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa using h

private lemma I_one : I 1 = Real.sqrt Real.pi / 2 := by
  unfold I simplex
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmeas : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hset : e ⁻¹' Ici (0 : ℝ) = {r : Fin 1 → ℝ | (∀ i, 0 ≤ r i) ∧ Antitone r} := by
    ext r
    simp only [mem_preimage, e, MeasurableEquiv.funUnique_apply, mem_Ici, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i j _ => ?_⟩
      · fin_cases i; exact h
      · fin_cases i; fin_cases j; exact le_rfl
    · rintro ⟨h, _⟩; exact h 0
  have hfun : ∀ r : Fin 1 → ℝ,
      Real.exp (-(∑ i : Fin 1, (r i) ^ 2)) *
        ∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j), Real.sinh (r i - r j) =
      Real.exp (-((e r) ^ 2)) := by
    intro r
    have hfilt : (Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j)) = ∅ := by
      ext j; fin_cases j; simp
    change Real.exp (-(∑ i : Fin 1, (r i) ^ 2)) *
        ∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j), Real.sinh (r i - r j) =
      Real.exp (-((r 0) ^ 2))
    rw [Fin.sum_univ_one, Fin.prod_univ_one, hfilt, Finset.prod_empty, mul_one]
  simp_rw [hfun]
  rw [← hset, hmeas.setIntegral_preimage_emb e.measurableEmbedding
    (fun x : ℝ => Real.exp (-(x ^ 2))) (Ici (0 : ℝ)), integral_Ici_eq_integral_Ioi]
  exact half_gaussian

/-! ### Part 2: Exact `singleInt` formula -/

private lemma singleInt_eq (a : ℝ) :
    singleInt a =
      Real.sqrt Real.pi / 2 * Real.exp (a ^ 2 / 4) * (1 + erf (a / 2)) := by
  unfold singleInt erf
  have hsq : ∀ x : ℝ, Real.exp (a * x - x ^ 2) =
      Real.exp (a ^ 2 / 4) * Real.exp (-((x - a / 2) ^ 2)) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hsq]
  rw [integral_const_mul]
  have hshift :
      (∫ x in Ioi (0 : ℝ), Real.exp (-((x - a / 2) ^ 2))) =
        ∫ u in Ioi (-(a / 2)), Real.exp (-(u ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => (Ioi (-(a / 2))).indicator (fun t => Real.exp (-(t ^ 2))) u) (a / 2)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hiff : 0 < x ↔ -(a / 2) < x - a / 2 := by constructor <;> intro h <;> linarith
    by_cases hx : 0 < x
    · dsimp only
      rw [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Ioi.mpr (hiff.mp hx))]
    · dsimp only
      rw [indicator_of_notMem (by simpa [mem_Ioi] using hx),
          indicator_of_notMem (show x - a / 2 ∉ Ioi (-(a / 2)) from fun h => hx (hiff.mpr h))]
  rw [hshift]
  have hsplit :
      (∫ u in Ioi (-(a / 2)), Real.exp (-(u ^ 2))) =
        (∫ u in (-(a / 2))..(0 : ℝ), Real.exp (-(u ^ 2))) +
        ∫ u in Ioi (0 : ℝ), Real.exp (-(u ^ 2)) := by
    by_cases ha : -(a / 2) ≤ 0
    · rw [intervalIntegral.integral_of_le ha]
      have hu : Ioi (-(a / 2)) = Ioc (-(a / 2)) 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi ha).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn]
    · push Not at ha
      rw [intervalIntegral.integral_of_ge ha.le]
      have hu : Ioi (0 : ℝ) = Ioc 0 (-(a / 2)) ∪ Ioi (-(a / 2)) := (Ioc_union_Ioi_eq_Ioi ha.le).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn]
      ring
  have heven :
      (∫ u in (-(a / 2))..(0 : ℝ), Real.exp (-(u ^ 2))) =
        ∫ t in (0 : ℝ)..(a / 2), Real.exp (-(t ^ 2)) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.exp (-(t ^ 2)))
      (a := (0 : ℝ)) (b := a / 2)
    simpa [neg_sq] using this.symm
  rw [hsplit, heven, half_gaussian]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

/-! ### Part 3: Exact `I 2` evaluation via rotation + ODE + FTC -/

private noncomputable def F2 (a : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ),
    Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v)

private lemma erf_zero : erf 0 = 0 := by
  simp [erf]

private lemma erf_eq_tail (v : ℝ) :
    1 - erf v = (2 / Real.sqrt Real.pi) * ∫ u in Ioi v, Real.exp (-(u ^ 2)) := by
  unfold erf
  have hsplit :
      (∫ u in Ioi (0 : ℝ), Real.exp (-(u ^ 2))) =
        (∫ u in (0 : ℝ)..v, Real.exp (-(u ^ 2))) +
        ∫ u in Ioi v, Real.exp (-(u ^ 2)) := by
    by_cases hv : 0 ≤ v
    · rw [intervalIntegral.integral_of_le hv]
      have hu : Ioi (0 : ℝ) = Ioc 0 v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi hv).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn]
    · push Not at hv
      rw [intervalIntegral.integral_of_ge hv.le]
      have hu : Ioi v = Ioc v 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hv.le).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn]
      ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [half_gaussian] at hsplit
  have hmul := congrArg (fun x => (2 / Real.sqrt Real.pi) * x) hsplit
  field_simp [hpi] at hmul ⊢
  linarith

private lemma one_sub_erf_nonneg (v : ℝ) : 0 ≤ 1 - erf v := by
  rw [erf_eq_tail]
  exact mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (setIntegral_nonneg measurableSet_Ioi fun u _ => (Real.exp_pos _).le)

private lemma one_sub_erf_le_one (v : ℝ) (hv : 0 ≤ v) : 1 - erf v ≤ 1 := by
  unfold erf
  have h : 0 ≤ ∫ t in (0 : ℝ)..v, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_nonneg hv fun t _ => (Real.exp_pos _).le
  have h2 : 0 ≤ (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..v, Real.exp (-(t ^ 2)) :=
    mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) h
  linarith

private lemma hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  unfold erf
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hd : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)))
      (Real.exp (-(x ^ 2))) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont.continuousAt
  exact hd.const_mul (2 / Real.sqrt Real.pi)

private lemma continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt

private lemma integrable_F2_bound (R : ℝ) :
    IntegrableOn (fun v : ℝ => (1 + v) * Real.exp (-(v ^ 2) + R * v)) (Ioi (0 : ℝ)) := by
  have hsub : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2 * v ^ 2) + (R + 1) * v)) (Ioi (0 : ℝ)) :=
    (integrable_exp_neg_c_sq_add (1 / 2) (by norm_num) (R + 1)).integrableOn
  have hmaj : IntegrableOn (fun v : ℝ =>
      Real.exp ((R + 1) ^ 2 / 2) * Real.exp (-(1 / 2 * v ^ 2))) (Ioi (0 : ℝ)) := by
    have := (integrable_exp_neg_c_sq_add (1 / 2) (by norm_num) 0).const_mul
      (Real.exp ((R + 1) ^ 2 / 2))
    simpa using this.integrableOn
  refine hmaj.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 ≤ v := le_of_lt hv
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  calc (1 + v) * Real.exp (-(v ^ 2) + R * v)
      ≤ Real.exp v * Real.exp (-(v ^ 2) + R * v) := by
        gcongr; linarith [Real.add_one_le_exp v]
    _ = Real.exp (-(v ^ 2) + (R + 1) * v) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((R + 1) ^ 2 / 2 + -(1 / 2 * v ^ 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (v - (R + 1))]
    _ = Real.exp ((R + 1) ^ 2 / 2) * Real.exp (-(1 / 2 * v ^ 2)) := Real.exp_add _ _

private lemma integrable_F2_integrand (a : ℝ) :
    IntegrableOn (fun v : ℝ => Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v))
      (Ioi (0 : ℝ)) := by
  refine (integrable_F2_bound |a|).mono' ?_ ?_
  · have hc : Continuous (fun v : ℝ =>
        Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v)) := by
      have := continuous_erf; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 ≤ v := le_of_lt hv
    have he0 : 0 ≤ 1 - erf v := one_sub_erf_nonneg v
    have he1 : 1 - erf v ≤ 1 := one_sub_erf_le_one v hv0
    have hsh : |Real.sinh (a * v)| ≤ Real.exp (|a| * v) :=
      abs_sinh_le_exp (a * v) (|a| * v) (by rw [abs_mul, abs_of_nonneg hv0])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg he0]
    calc Real.exp (-(v ^ 2)) * |Real.sinh (a * v)| * (1 - erf v)
        ≤ Real.exp (-(v ^ 2)) * Real.exp (|a| * v) * 1 := by gcongr
      _ = 1 * Real.exp (-(v ^ 2) + |a| * v) := by rw [← Real.exp_add]; ring
      _ ≤ (1 + v) * Real.exp (-(v ^ 2) + |a| * v) := by gcongr; linarith

private lemma hasDerivAt_F2 (a : ℝ) :
    HasDerivAt F2
      (∫ v in Ioi (0 : ℝ),
        v * Real.exp (-(v ^ 2)) * Real.cosh (a * v) * (1 - erf v)) a := by
  let R : ℝ := |a| + 1
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun a v => Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v))
    (F' := fun a v => v * Real.exp (-(v ^ 2)) * Real.cosh (a * v) * (1 - erf v))
    (x₀ := a) (s := Metric.ball a 1)
    (bound := fun v => (1 + v) * Real.exp (-(v ^ 2) + R * v))
    (Metric.ball_mem_nhds a zero_lt_one)
    (Filter.Eventually.of_forall fun b => (integrable_F2_integrand b).aestronglyMeasurable)
    (integrable_F2_integrand a)
    (by
      have hc : Continuous (fun v : ℝ =>
          v * Real.exp (-(v ^ 2)) * Real.cosh (a * v) * (1 - erf v)) := by
        have := continuous_erf; fun_prop
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv b hb
      have hv0 : 0 ≤ v := le_of_lt hv
      have hbR : |b| ≤ R := by
        have hdist : |b - a| < 1 := by simpa [Real.dist_eq] using hb
        have := abs_add_le (b - a) a
        rw [sub_add_cancel] at this
        linarith
      have hch : |Real.cosh (b * v)| ≤ Real.exp (R * v) :=
        abs_cosh_le_exp (b * v) (R * v) (by
          rw [abs_mul, abs_of_nonneg hv0]
          exact mul_le_mul_of_nonneg_right hbR hv0)
      have he0 : 0 ≤ 1 - erf v := one_sub_erf_nonneg v
      have he1 : 1 - erf v ≤ 1 := one_sub_erf_le_one v hv0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hv0,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg he0]
      calc v * Real.exp (-(v ^ 2)) * |Real.cosh (b * v)| * (1 - erf v)
          ≤ v * Real.exp (-(v ^ 2)) * Real.exp (R * v) * 1 := by gcongr
        _ = v * Real.exp (-(v ^ 2) + R * v) := by
            rw [mul_one, mul_assoc, ← Real.exp_add]
        _ ≤ (1 + v) * Real.exp (-(v ^ 2) + R * v) := by gcongr; linarith)
    (integrable_F2_bound R)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ b _
      have h0 : HasDerivAt (fun x : ℝ => x * v) v b := by
        simpa using (hasDerivAt_id b).mul_const v
      have h1 : HasDerivAt (Real.sinh ∘ fun x : ℝ => x * v) (Real.cosh (b * v) * v) b :=
        (Real.hasDerivAt_sinh (b * v)).comp b h0
      exact ((h1.const_mul (Real.exp (-(v ^ 2)))).mul_const (1 - erf v)).congr_deriv (by ring))
  exact h.2

private lemma integral_exp_neg_two_sq_cosh (a : ℝ) :
    (∫ v in Ioi (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) =
      Real.sqrt (Real.pi / 2) / 2 * Real.exp (a ^ 2 / 8) := by
  have hrew : (fun v : ℝ => Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) =
      fun v => (1 / 2 : ℝ) * (Real.exp (-(2 * v ^ 2) + a * v) +
        Real.exp (-(2 * v ^ 2) + (-a) * v)) := by
    ext v
    rw [Real.cosh_eq, neg_mul]
    have h1 := exp_neg_sq_mul_exp (-(2 * v ^ 2)) (a * v)
    have h2 := exp_neg_sq_mul_exp (-(2 * v ^ 2)) (-(a * v))
    linarith [mul_add (Real.exp (-(2 * v ^ 2))) (Real.exp (a * v)) (Real.exp (-(a * v)))]
  have hint_pm : ∀ s : ℝ, Integrable (fun v : ℝ => Real.exp (-(2 * v ^ 2) + s * v)) volume :=
    fun s => integrable_exp_neg_c_sq_add 2 (by norm_num) s
  have hint : Integrable (fun v : ℝ => Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) volume := by
    rw [hrew]; exact ((hint_pm a).add (hint_pm (-a))).const_mul _
  have heven :
      (∫ v in Ioi (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) =
        (1 / 2) * ∫ v : ℝ, Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v) := by
    have hneg :
        (∫ v in Iic (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) =
          ∫ v in Ioi (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v) := by
      have hc := integral_comp_neg_Iic (c := (0 : ℝ))
        (f := fun v : ℝ => Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v))
      rw [neg_zero] at hc
      rw [← hc]
      refine setIntegral_congr_fun measurableSet_Iic fun v _ => ?_
      simp [Real.cosh_neg]
    have htot :
        (∫ v : ℝ, Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) =
          (∫ v in Iic (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) +
          ∫ v in Ioi (0 : ℝ), Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    linarith
  have hterm : ∀ s : ℝ,
      (∫ v : ℝ, Real.exp (-(2 * v ^ 2) + s * v)) =
        Real.sqrt (Real.pi / 2) * Real.exp (s ^ 2 / 8) := by
    intro s
    have hsq : ∀ v : ℝ, Real.exp (-(2 * v ^ 2) + s * v) =
        Real.exp (s ^ 2 / 8) * Real.exp (-2 * (v - s / 4) ^ 2) := fun v => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsq]
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ => Real.exp (-2 * u ^ 2)) (s / 4), integral_gaussian (2 : ℝ)]
    ring
  rw [heven, hrew, integral_const_mul, integral_add (hint_pm a) (hint_pm (-a)), hterm a, hterm (-a)]
  simp only [neg_sq]
  ring

private lemma F2_ode (a : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 4)) * F2 x)
      ((1 / 2) * Real.exp (-(a ^ 2 / 4)) - (1 / (2 * Real.sqrt 2)) * Real.exp (-(a ^ 2 / 8))) a := by
  let g : ℝ → ℝ := fun v => (-(1 / 2 : ℝ)) * Real.exp (-(v ^ 2)) * Real.cosh (a * v) * (1 - erf v)
  let g1 : ℝ → ℝ := fun v => v * Real.exp (-(v ^ 2)) * Real.cosh (a * v) * (1 - erf v)
  let g2 : ℝ → ℝ := fun v => (-(a / 2 : ℝ)) * Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v)
  let g3 : ℝ → ℝ := fun v => (1 / Real.sqrt Real.pi) * Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)
  have hgd : ∀ v : ℝ, HasDerivAt g (g1 v + g2 v + g3 v) v := by
    intro v
    have hA : HasDerivAt (fun x : ℝ => (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2)))
        (v * Real.exp (-(v ^ 2))) v := by
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * v)) v :=
        ((hasDerivAt_pow 2 v).neg).congr_deriv (by ring)
      exact (h1.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hB : HasDerivAt (fun x : ℝ => Real.cosh (a * x)) (a * Real.sinh (a * v)) v := by
      have := (Real.hasDerivAt_cosh (a * v)).comp v ((hasDerivAt_id v).const_mul a)
      exact this.congr_deriv (by ring)
    have hC : HasDerivAt (fun x : ℝ => 1 - erf x)
        (-((2 / Real.sqrt Real.pi) * Real.exp (-(v ^ 2)))) v :=
      (hasDerivAt_erf v).const_sub 1
    refine ((hA.mul hB).mul hC).congr_deriv ?_
    simp only [g1, g2, g3]
    have hexp2 : Real.exp (-(v ^ 2)) * Real.exp (-(v ^ 2)) = Real.exp (-(2 * v ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Pi.mul_apply]
    rw [← hexp2]
    ring
  have hglim : Tendsto g atTop (𝓝 0) := by
    have hmaj : Tendsto (fun v : ℝ => Real.exp (-(v ^ 2) / 2 + |a| ^ 2 / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ => -(v ^ 2) / 2 + |a| ^ 2 / 2) atTop atBot := by
        have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hd : Tendsto (fun v : ℝ => -(v ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        exact (hd.atBot_add (tendsto_const_nhds (x := |a| ^ 2 / 2))).congr fun v => by ring
      exact Real.tendsto_exp_atBot.comp h1
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with v hv0
    have he0 : 0 ≤ 1 - erf v := one_sub_erf_nonneg v
    have he1 : 1 - erf v ≤ 1 := one_sub_erf_le_one v hv0
    have hch : |Real.cosh (a * v)| ≤ Real.exp (|a| * v) :=
      abs_cosh_le_exp (a * v) (|a| * v) (by rw [abs_mul, abs_of_nonneg hv0])
    simp only [g, Real.norm_eq_abs, abs_mul, abs_neg,
               abs_of_pos (Real.exp_pos _), abs_of_nonneg he0]
    have hhalf : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
    calc |(1 / 2 : ℝ)| * Real.exp (-(v ^ 2)) * |Real.cosh (a * v)| * (1 - erf v)
        ≤ 1 * Real.exp (-(v ^ 2)) * Real.exp (|a| * v) * 1 := by
          gcongr
      _ = Real.exp (-(v ^ 2) + |a| * v) := by
          rw [one_mul, mul_one, ← Real.exp_add]
      _ ≤ Real.exp (-(v ^ 2) / 2 + |a| ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (v - |a|)]
  have hint_g1 : IntegrableOn g1 (Ioi (0 : ℝ)) := by
    refine (integrable_F2_bound |a|).mono' ?_ ?_
    · have := continuous_erf
      exact (by fun_prop : Continuous g1).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 ≤ v := le_of_lt hv
      have he0 : 0 ≤ 1 - erf v := one_sub_erf_nonneg v
      have he1 : 1 - erf v ≤ 1 := one_sub_erf_le_one v hv0
      have hch : |Real.cosh (a * v)| ≤ Real.exp (|a| * v) :=
        abs_cosh_le_exp (a * v) (|a| * v) (by rw [abs_mul, abs_of_nonneg hv0])
      simp only [g1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hv0,
                 abs_of_pos (Real.exp_pos _), abs_of_nonneg he0]
      calc v * Real.exp (-(v ^ 2)) * |Real.cosh (a * v)| * (1 - erf v)
          ≤ v * Real.exp (-(v ^ 2)) * Real.exp (|a| * v) * 1 := by gcongr
        _ = v * Real.exp (-(v ^ 2) + |a| * v) := by
            rw [mul_one, mul_assoc, ← Real.exp_add]
        _ ≤ (1 + v) * Real.exp (-(v ^ 2) + |a| * v) := by gcongr; linarith
  have hint_g2 : IntegrableOn g2 (Ioi (0 : ℝ)) := by
    refine ((integrable_F2_integrand a).const_mul (-(a / 2 : ℝ))).congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [g2]; ring
  have hint_g3 : IntegrableOn g3 (Ioi (0 : ℝ)) := by
    have hrew : g3 = fun v => (1 / (2 * Real.sqrt Real.pi)) *
        (Real.exp (-(2 * v ^ 2) + a * v) + Real.exp (-(2 * v ^ 2) + (-a) * v)) := by
      ext v
      simp only [g3, Real.cosh_eq, neg_mul]
      have h1 := exp_neg_sq_mul_exp (-(2 * v ^ 2)) (a * v)
      have h2 := exp_neg_sq_mul_exp (-(2 * v ^ 2)) (-(a * v))
      have hsum := mul_add (Real.exp (-(2 * v ^ 2))) (Real.exp (a * v)) (Real.exp (-(a * v)))
      rw [h1, h2] at hsum
      have : (1 / Real.sqrt Real.pi) * Real.exp (-(2 * v ^ 2)) *
          ((Real.exp (a * v) + Real.exp (-(a * v))) / 2) =
        (1 / (2 * Real.sqrt Real.pi)) *
          (Real.exp (-(2 * v ^ 2)) * (Real.exp (a * v) + Real.exp (-(a * v)))) := by ring
      rw [this, hsum]
    rw [hrew]
    exact (((integrable_exp_neg_c_sq_add 2 (by norm_num) a).add
      (integrable_exp_neg_c_sq_add 2 (by norm_num) (-a))).const_mul _).integrableOn
  have hftc : (∫ v in Ioi (0 : ℝ), g1 v + g2 v + g3 v) = 0 - g 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun v _ => hgd v)
      ((hint_g1.add hint_g2).add hint_g3)
      hglim
  have hg0 : g 0 = -(1 / 2 : ℝ) := by simp [g, erf_zero]
  rw [hg0, sub_neg_eq_add, zero_add] at hftc
  have hadd1 : (∫ v in Ioi (0 : ℝ), (g1 v + g2 v) + g3 v) =
      (∫ v in Ioi (0 : ℝ), g1 v + g2 v) + (∫ v in Ioi (0 : ℝ), g3 v) :=
    integral_add (hint_g1.add hint_g2) hint_g3
  have hadd2 : (∫ v in Ioi (0 : ℝ), g1 v + g2 v) =
      (∫ v in Ioi (0 : ℝ), g1 v) + (∫ v in Ioi (0 : ℝ), g2 v) :=
    integral_add hint_g1 hint_g2
  have hi2 : (∫ v in Ioi (0 : ℝ), g2 v) = -(a / 2) * F2 a := by
    have : g2 = fun v => (-(a / 2)) * (Real.exp (-(v ^ 2)) * Real.sinh (a * v) * (1 - erf v)) := by
      ext v; simp only [g2]; ring
    rw [this, integral_const_mul, F2]
  have hi3 : (∫ v in Ioi (0 : ℝ), g3 v) = (1 / (2 * Real.sqrt 2)) * Real.exp (a ^ 2 / 8) := by
    have : g3 = fun v => (1 / Real.sqrt Real.pi) * (Real.exp (-(2 * v ^ 2)) * Real.cosh (a * v)) := by
      ext v; simp only [g3]; ring
    rw [this, integral_const_mul, integral_exp_neg_two_sq_cosh a]
    rw [Real.sqrt_div Real.pi_pos.le 2]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi, h2]
  have hi1 : (∫ v in Ioi (0 : ℝ), g1 v) =
      (a / 2) * F2 a + 1 / 2 - (1 / (2 * Real.sqrt 2)) * Real.exp (a ^ 2 / 8) := by
    linarith
  have hdF2 : HasDerivAt F2
      ((a / 2) * F2 a + 1 / 2 - (1 / (2 * Real.sqrt 2)) * Real.exp (a ^ 2 / 8)) a :=
    (hasDerivAt_F2 a).congr_deriv hi1
  have hdE : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 4)))
      (-(a / 2) * Real.exp (-(a ^ 2 / 4))) a := by
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(a / 2)) a :=
      (((hasDerivAt_pow 2 a).div_const 4).neg).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  refine (hdE.mul hdF2).congr_deriv ?_
  have he : Real.exp (-(a ^ 2 / 4)) * Real.exp (a ^ 2 / 8) = Real.exp (-(a ^ 2 / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -(1 / (2 * Real.sqrt 2)) * he

private lemma F2_eval (a : ℝ) :
    Real.exp (-(a ^ 2 / 4)) * F2 a =
      (Real.sqrt Real.pi / 2) * (erf (a / 2) - erf (a / (2 * Real.sqrt 2))) := by
  let lhs : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 4)) * F2 x
  let rhs : ℝ → ℝ := fun x =>
    (Real.sqrt Real.pi / 2) * (erf (x / 2) - erf (x / (2 * Real.sqrt 2)))
  have hdl : ∀ x : ℝ, HasDerivAt lhs
      ((1 / 2) * Real.exp (-(x ^ 2 / 4)) - (1 / (2 * Real.sqrt 2)) * Real.exp (-(x ^ 2 / 8))) x :=
    F2_ode
  have hdr : ∀ x : ℝ, HasDerivAt rhs
      ((1 / 2) * Real.exp (-(x ^ 2 / 4)) - (1 / (2 * Real.sqrt 2)) * Real.exp (-(x ^ 2 / 8))) x := by
    intro x
    have h1 : HasDerivAt (erf ∘ fun t : ℝ => t / 2)
        ((2 / Real.sqrt Real.pi) * Real.exp (-((x / 2) ^ 2)) * (1 / 2)) x :=
      ((hasDerivAt_erf (x / 2)).comp x ((hasDerivAt_id x).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (erf ∘ fun t : ℝ => t / (2 * Real.sqrt 2))
        ((2 / Real.sqrt Real.pi) * Real.exp (-((x / (2 * Real.sqrt 2)) ^ 2)) *
          (1 / (2 * Real.sqrt 2))) x :=
      ((hasDerivAt_erf (x / (2 * Real.sqrt 2))).comp x
        ((hasDerivAt_id x).div_const (2 * Real.sqrt 2))).congr_deriv (by ring)
    refine ((h1.sub h2).const_mul (Real.sqrt Real.pi / 2)).congr_deriv ?_
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq1 : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
    have hsq2 : (x / (2 * Real.sqrt 2)) ^ 2 = x ^ 2 / 8 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq1, hsq2]
    field_simp [hpi]
  have hconst : lhs a - rhs a = lhs 0 - rhs 0 := by
    have hdiff : ∀ t : ℝ, HasDerivAt (fun y => lhs y - rhs y) 0 t := fun t =>
      ((hdl t).sub (hdr t)).congr_deriv (sub_self _)
    exact is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
      (fun t => (hdiff t).deriv) a 0
  have h0l : lhs 0 = 0 := by simp [lhs, F2]
  have h0r : rhs 0 = 0 := by simp [rhs, erf_zero]
  change lhs a = rhs a
  linarith

private lemma I_two :
    I 2 = Real.pi * Real.sqrt (Real.exp 1) / 4 * (erf (1 / Real.sqrt 2) - erf (1 / 2)) := by
  unfold I simplex
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmeas_fin2 : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
  have hmeas_D : MeasurableSet D :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hset : e ⁻¹' D = {r : Fin 2 → ℝ | (∀ i, 0 ≤ r i) ∧ Antitone r} := by
    ext r
    simp only [mem_preimage, e, MeasurableEquiv.finTwoArrow_apply, D, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · exact h1.trans h2
        · exact h1
      · fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨h, ha⟩
      exact ⟨h 1, ha (by decide : (0 : Fin 2) ≤ 1)⟩
  have hfun : ∀ r : Fin 2 → ℝ,
      Real.exp (-(∑ i : Fin 2, (r i) ^ 2)) *
        ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i < j), Real.sinh (r i - r j) =
      Real.exp (-((e r).1 ^ 2 + (e r).2 ^ 2)) * Real.sinh ((e r).1 - (e r).2) := by
    intro r
    have h0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by
      ext j; fin_cases j <;> simp
    have h1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by
      ext j; fin_cases j <;> simp
    change Real.exp (-(∑ i : Fin 2, (r i) ^ 2)) *
        ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i < j), Real.sinh (r i - r j) =
      Real.exp (-((r 0) ^ 2 + (r 1) ^ 2)) * Real.sinh (r 0 - r 1)
    rw [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty,
        mul_one]
  simp_rw [hfun]
  rw [← hset, hmeas_fin2.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.sinh (p.1 - p.2)) D]
  -- Orthogonal rotation (u, v) ↦ ((u + v)/√2, (u - v)/√2)
  let c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![c, c], ![c, -c]]
  have hdetA : A.det = -1 := by
    have hc2 : c * c = 1 / 2 := by rw [← sq, hc_sq]
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  let Llin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := A.toLin'
  have hdetL : LinearMap.det Llin = -1 := by
    rw [LinearMap.det_toLin', hdetA]
  have hL_bij : Function.Bijective Llin := by
    have hc2 : c * c = 1 / 2 := by rw [← sq, hc_sq]
    have hinv : A * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
    exact Function.bijective_iff_has_inverse.mpr ⟨Llin,
      fun x => by
        change (A.toLin'.comp A.toLin') x = x
        rw [← Matrix.toLin'_mul, hinv, Matrix.toLin'_one]; rfl,
      fun x => by
        change (A.toLin'.comp A.toLin') x = x
        rw [← Matrix.toLin'_mul, hinv, Matrix.toLin'_one]; rfl⟩
  let Leq : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofBijective Llin hL_bij
  have hL_mp : MeasurePreserving Leq volume volume := by
    refine ⟨Leq.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
    have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
      (f := Llin) (by rw [hdetL]; norm_num)
    change Measure.map Llin volume = volume
    rw [hmap, hdetL]
    norm_num
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (e.symm.trans (Leq.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)).trans e
  have hT_mp : MeasurePreserving T volume volume :=
    (hmeas_fin2.comp hL_mp).comp hmeas_fin2.symm
  have hT_fst : ∀ q : ℝ × ℝ, (T q).1 = c * (q.1 + q.2) := by
    intro q
    change (A.mulVec (e.symm q)) 0 = c * (q.1 + q.2)
    simp [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hT_snd : ∀ q : ℝ × ℝ, (T q).2 = c * (q.1 - q.2) := by
    intro q
    change (A.mulVec (e.symm q)) 1 = c * (q.1 - q.2)
    simp [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hT_pre : T ⁻¹' D = D := by
    ext q
    simp only [mem_preimage, D, mem_ofPred_eq, hT_fst, hT_snd]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 ≤ q.1 - q.2 := nonneg_of_mul_nonneg_right h1 hc_pos
      have h2' : q.1 - q.2 ≤ q.1 + q.2 := le_of_mul_le_mul_left h2 hc_pos
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg hc_pos.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hc_pos.le⟩
  have hrot :
      (∫ p in D, Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.sinh (p.1 - p.2)) =
      ∫ q in D,
        Real.exp (-(q.1 ^ 2)) * (Real.exp (-(q.2 ^ 2)) * Real.sinh (Real.sqrt 2 * q.2)) := by
    rw [← hT_mp.setIntegral_preimage_emb T.measurableEmbedding
      (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.sinh (p.1 - p.2)) D, hT_pre]
    refine setIntegral_congr_fun hmeas_D fun q _ => ?_
    rw [hT_fst, hT_snd]
    have h1 : (c * (q.1 + q.2)) ^ 2 + (c * (q.1 - q.2)) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
      nlinarith [hc_sq]
    have h2 : c * (q.1 + q.2) - c * (q.1 - q.2) = Real.sqrt 2 * q.2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [c]
      field_simp [hs]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [h1, h2, neg_add, Real.exp_add, mul_assoc]
  rw [hrot]
  -- Fubini over v = q.2 ∈ Ioi 0, u = q.1 ∈ Ioi v
  let G : ℝ × ℝ → ℝ :=
    D.indicator (fun q => Real.exp (-(q.1 ^ 2)) * (Real.exp (-(q.2 ^ 2)) * Real.sinh (Real.sqrt 2 * q.2)))
  have hG_int : Integrable G (volume.prod volume) := by
    have h2 : Integrable (fun v : ℝ =>
        (Ioi (0 : ℝ)).indicator
          (fun v => (1 + v) * Real.exp (-(v ^ 2) + Real.sqrt 2 * v)) v) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrable_F2_bound (Real.sqrt 2))
    have hdom : Integrable (fun q : ℝ × ℝ =>
        Real.exp (-(q.1 ^ 2)) *
          (Ioi (0 : ℝ)).indicator
            (fun v => (1 + v) * Real.exp (-(v ^ 2) + Real.sqrt 2 * v)) q.2) (volume.prod volume) :=
      integrable_exp_neg_sq.mul_prod h2
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((by fun_prop : Continuous _).aestronglyMeasurable).indicator hmeas_D
    · by_cases hq : q ∈ D
      · rcases eq_or_lt_of_le hq.1 with h0 | hpos
        · simp [G, indicator_of_mem hq, ← h0]
        · simp only [G, indicator_of_mem hq, indicator_of_mem (mem_Ioi.mpr hpos),
            Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsh : |Real.sinh (Real.sqrt 2 * q.2)| ≤ Real.exp (Real.sqrt 2 * q.2) :=
            abs_sinh_le_exp _ _ (by rw [abs_of_pos (by positivity)])
          calc Real.exp (-(q.1 ^ 2)) * (Real.exp (-(q.2 ^ 2)) * |Real.sinh (Real.sqrt 2 * q.2)|)
              ≤ Real.exp (-(q.1 ^ 2)) * (Real.exp (-(q.2 ^ 2)) * Real.exp (Real.sqrt 2 * q.2)) := by
                gcongr
            _ = Real.exp (-(q.1 ^ 2)) * (1 * Real.exp (-(q.2 ^ 2) + Real.sqrt 2 * q.2)) := by
                rw [one_mul, ← Real.exp_add]
            _ ≤ Real.exp (-(q.1 ^ 2)) * ((1 + q.2) * Real.exp (-(q.2 ^ 2) + Real.sqrt 2 * q.2)) := by
                gcongr; linarith
      · simp only [G, indicator_of_notMem hq, norm_zero]
        by_cases hpos : 0 < q.2
        · rw [indicator_of_mem (mem_Ioi.mpr hpos)]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (Real.exp_pos _).le)
        · rw [indicator_of_notMem (by simpa [mem_Ioi] using hpos), mul_zero]
  rw [← integral_indicator hmeas_D]
  have hprod_eq : (∫ q : ℝ × ℝ, G q ∂volume) = ∫ q : ℝ × ℝ, G q ∂(volume.prod volume) := rfl
  rw [hprod_eq, integral_prod_symm G hG_int]
  have hinner : ∀ v : ℝ,
      (∫ u : ℝ, G (u, v)) =
        (Ici (0 : ℝ)).indicator (fun v =>
          (Real.sqrt Real.pi / 2) *
            (Real.exp (-(v ^ 2)) * Real.sinh (Real.sqrt 2 * v) * (1 - erf v))) v := by
    intro v
    by_cases hv : 0 ≤ v
    · rw [indicator_of_mem (mem_Ici.mpr hv)]
      have hGv : (fun u : ℝ => G (u, v)) =
          (Ici v).indicator (fun u =>
            Real.exp (-(u ^ 2)) * (Real.exp (-(v ^ 2)) * Real.sinh (Real.sqrt 2 * v))) := by
        ext u
        by_cases hvu : v ≤ u
        · show D.indicator _ (u, v) = _
          rw [indicator_of_mem (show (u, v) ∈ D from ⟨hv, hvu⟩), indicator_of_mem (mem_Ici.mpr hvu)]
        · show D.indicator _ (u, v) = _
          rw [indicator_of_notMem (show (u, v) ∉ D from fun h => hvu h.2),
              indicator_of_notMem (by simpa [mem_Ici] using hvu)]
      rw [hGv, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_mul_const, erf_eq_tail v]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]
    · rw [indicator_of_notMem (by simpa [mem_Ici] using hv)]
      have hGv : (fun u : ℝ => G (u, v)) = fun _ => 0 := by
        ext u; exact indicator_of_notMem (fun h : (u, v) ∈ D => hv h.1) _
      simp [hGv]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  change (Real.sqrt Real.pi / 2) * F2 (Real.sqrt 2) = _
  have hF := F2_eval (Real.sqrt 2)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hsq2] at hF
  have h1 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]; rw [hsq2]
  have h2 : Real.sqrt 2 / (2 * Real.sqrt 2) = 1 / 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]
  rw [h1, h2] at hF
  have hF2 : F2 (Real.sqrt 2) =
      Real.exp (1 / 2) * (Real.sqrt Real.pi / 2) *
        (erf (1 / Real.sqrt 2) - erf (1 / 2)) := by
    have hmul := congrArg (fun x => Real.exp (1 / 2) * x) hF
    have hexp : Real.exp (1 / 2) * Real.exp (-(2 / 4)) = 1 := by
      rw [← Real.exp_add]; norm_num
    rw [← mul_assoc, hexp, one_mul] at hmul
    rw [hmul]; ring
  rw [hF2]
  have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [hsqrt_e]
  linear_combination (Real.exp (1 / 2) * (erf (1 / Real.sqrt 2) - erf (1 / 2)) / 4) * hpi_sq

/-! ### Part 4: General `N ≥ 1` Weyl–Vandermonde identity -/

private lemma card_pairs_containing (N : ℕ) (k : Fin N) :
    ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ (p.1 = k ∨ p.2 = k))).card) =
      N - 1 := by
  have heq :
      Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ (p.1 = k ∨ p.2 = k)) =
        (Finset.univ.filter (fun j : Fin N => j ≠ k)).image
          (fun j => if j < k then (j, k) else (k, j)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab.ne', by simp [not_lt_of_gt hab]⟩
      · exact ⟨a, hab.ne, by simp [hab]⟩
    · rintro ⟨j, hj, hif⟩
      by_cases hjk : j < k
      · rw [if_pos hjk] at hif; cases hif; exact ⟨hjk, Or.inr rfl⟩
      · rw [if_neg hjk] at hif; cases hif
        exact ⟨lt_of_le_of_ne (not_lt.mp hjk) hj.symm, Or.inl rfl⟩
  rw [heq, Finset.card_image_of_injOn]
  · have hfn : Finset.univ.filter (fun j : Fin N => j ≠ k) = Finset.univ.erase k := by
      ext j; simp
    rw [hfn, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  · intro x hx y hy hxy
    have hx' : x ≠ k := (Finset.mem_filter.mp hx).2
    have hy' : y ≠ k := (Finset.mem_filter.mp hy).2
    by_cases hxk : x < k <;> by_cases hyk : y < k
    · simp only [hxk, hyk, ↓reduceIte, Prod.mk.injEq] at hxy; exact hxy.1
    · simp only [hxk, hyk, ↓reduceIte, Prod.mk.injEq] at hxy; exact (hx' hxy.1).elim
    · simp only [hxk, hyk, ↓reduceIte, Prod.mk.injEq] at hxy; exact (hy' hxy.1.symm).elim
    · simp only [hxk, hyk, ↓reduceIte, Prod.mk.injEq] at hxy; exact hxy.2

private lemma sum_pairs_eq (N : ℕ) (r : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (r i + r j)) =
      ((N : ℝ) - 1) * ∑ k : Fin N, r k := by
  have h1 :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (r i + r j)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (r p.1 + r p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; cases x; cases y; simp_all
    · intro p hp; exact ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩
    · intro _ _; rfl
  rw [h1]
  have h2 : ∀ p : Fin N × Fin N, p.1 < p.2 →
      r p.1 + r p.2 = ∑ k : Fin N, if p.1 = k ∨ p.2 = k then r k else 0 := by
    intro p hp
    have hset : Finset.univ.filter (fun k : Fin N => p.1 = k ∨ p.2 = k) = {p.1, p.2} := by
      ext k; simp [eq_comm]
    rw [← Finset.sum_filter, hset, Finset.sum_pair hp.ne]
  rw [Finset.sum_congr rfl fun p hp => h2 p (Finset.mem_filter.mp hp).2, Finset.sum_comm]
  have h3 : ∀ k : Fin N,
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        if p.1 = k ∨ p.2 = k then r k else 0) = ((N - 1 : ℕ) : ℝ) * r k := by
    intro k
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
        card_pairs_containing N k]
  simp_rw [h3, ← Finset.mul_sum]
  by_cases hN : 1 ≤ N
  · rw [Nat.cast_sub hN, Nat.cast_one]
  · have hN0 : N = 0 := by omega
    subst hN0; simp

private lemma prod_sinh_eq_det (N : ℕ) (hN : 1 ≤ N) (r : Fin N → ℝ) :
    (2 : ℝ) ^ (N * (N - 1) / 2) *
      (Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Real.sinh (r i - r j)) =
      Matrix.det (fun i j : Fin N =>
        Real.exp ((((N : ℝ) - 1 - 2 * (i.val : ℝ)) * r j) - (r j) ^ 2)) := by
  have hcard_i : ∀ i : Fin N, (Finset.univ.filter (fun j : Fin N => i < j)).card = N - 1 - i.val := by
    intro i
    have heq : (Finset.univ.filter (fun j : Fin N => i < j)).image Fin.val = Finset.Ioo i.val N := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
      constructor
      · rintro ⟨j, hij, rfl⟩; exact ⟨hij, j.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ioo]
    omega
  have hcard :
      (∑ i : Fin N, (Finset.univ.filter (fun j : Fin N => i < j)).card) = N * (N - 1) / 2 := by
    simp_rw [hcard_i]
    rw [Fin.sum_univ_eq_sum_range (fun m => N - 1 - m),
        Finset.sum_range_reflect (fun k => k) N, Finset.sum_range_id]
  have h2pow : (2 : ℝ) ^ (N * (N - 1) / 2) *
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Real.sinh (r i - r j) =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (Real.exp (r i - r j) - Real.exp (r j - r i)) := by
    rw [← hcard, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.sinh_eq, show -(r i - r j) = r j - r i by ring]
    ring
  have hfact :
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (Real.exp (r i - r j) - Real.exp (r j - r i))) =
      Real.exp (-(((N : ℝ) - 1) * ∑ k : Fin N, r k)) *
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (Real.exp (2 * r i) - Real.exp (2 * r j)) := by
    have hterm : ∀ i j : Fin N,
        Real.exp (r i - r j) - Real.exp (r j - r i) =
          Real.exp (-(r i + r j)) * (Real.exp (2 * r i) - Real.exp (2 * r j)) := by
      intro i j
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← Real.exp_sum]
    congr 1
    have hsp := sum_pairs_eq N r
    simp_rw [Finset.sum_neg_distrib]
    linarith
  -- Vandermonde via Fin.rev on BOTH rows and columns (zero sign factor!)
  have hvand :
      Matrix.det (fun i j : Fin N => (Real.exp (2 * r j)) ^ (N - 1 - i.val)) =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (Real.exp (2 * r i) - Real.exp (2 * r j)) := by
    let w : Fin N → ℝ := fun j => Real.exp (2 * r j.rev)
    let M : Matrix (Fin N) (Fin N) ℝ := (Matrix.vandermonde w)ᵀ
    have hreidx : Matrix.of (fun i j : Fin N => (Real.exp (2 * r j)) ^ (N - 1 - i.val)) =
        Matrix.reindex Fin.revPerm Fin.revPerm M := by
      ext i j
      simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Fin.revPerm_symm, Fin.revPerm_apply, M, Matrix.transpose_apply,
        Matrix.vandermonde_apply, w, Fin.rev_rev]
      congr 1
      change N - 1 - i.val = N - (i.val + 1)
      omega
    have hdet_eq : Matrix.det (fun i j : Fin N => (Real.exp (2 * r j)) ^ (N - 1 - i.val)) =
        (Matrix.vandermonde w).det := by
      change (Matrix.of (fun i j : Fin N => (Real.exp (2 * r j)) ^ (N - 1 - i.val))).det = _
      rw [hreidx, Matrix.det_reindex_self, Matrix.det_transpose]
    rw [hdet_eq, Matrix.det_vandermonde w]
    have hprod_bij :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (w j - w i)) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (w p.2 - w p.1) := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx; simpa [Finset.mem_Ioi] using hx
      · intro x _ y _ h; cases x; cases y; simp_all
      · intro p hp; exact ⟨⟨p.1, p.2⟩, by simpa [Finset.mem_Ioi] using hp, rfl⟩
      · intro _ _; rfl
    have hprod_bij2 :
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (Real.exp (2 * r i) - Real.exp (2 * r j))) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
            (Real.exp (2 * r p.1) - Real.exp (2 * r p.2)) := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx; simpa using hx
      · intro x _ y _ h; cases x; cases y; simp_all
      · intro p hp; exact ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩
      · intro _ _; rfl
    rw [hprod_bij, hprod_bij2]
    refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2.rev, q.1.rev),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.rev_lt_rev.mpr hq,
        by simp⟩
    · intro p _; simp [w]
  rw [show (2 : ℝ) ^ (N * (N - 1) / 2) *
        (Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
          ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Real.sinh (r i - r j)) =
      Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
        ((2 : ℝ) ^ (N * (N - 1) / 2) *
          ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            Real.sinh (r i - r j)) by ring]
  rw [h2pow, hfact, ← hvand]
  have hcol :
      (∏ j : Fin N, Real.exp (-(((N : ℝ) - 1) * r j + (r j) ^ 2))) =
        Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
          Real.exp (-(((N : ℝ) - 1) * ∑ k : Fin N, r k)) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← mul_assoc, ← hcol]
  have hdet_scale :
      (∏ j : Fin N, Real.exp (-(((N : ℝ) - 1) * r j + (r j) ^ 2))) *
        Matrix.det (fun i j : Fin N => (Real.exp (2 * r j)) ^ (N - 1 - i.val)) =
      Matrix.det (fun i j : Fin N =>
        Real.exp (-(((N : ℝ) - 1) * r j + (r j) ^ 2)) *
          (Real.exp (2 * r j)) ^ (N - 1 - i.val)) := by
    let vscale : Fin N → ℝ := fun j => Real.exp (-(((N : ℝ) - 1) * r j + (r j) ^ 2))
    let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => (Real.exp (2 * r j)) ^ (N - 1 - i.val))
    exact (Matrix.det_mul_row vscale B).symm
  rw [hdet_scale]
  congr 1
  ext i j
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have hi : i.val ≤ N - 1 := by omega
  rw [Nat.cast_sub hi, Nat.cast_sub hN, Nat.cast_one]
  ring

private lemma weyl_det (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) ^ (N * (N - 1) / 2) * I N =
      ∫ r in simplex N,
        Matrix.det (fun i j : Fin N =>
          Real.exp ((((N : ℝ) - 1 - 2 * (i.val : ℝ)) * r j) - (r j) ^ 2)) := by
  unfold I
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (by
    unfold simplex
    have h1 : MeasurableSet {r : Fin N → ℝ | ∀ i : Fin N, 0 ≤ r i} := by
      rw [show {r : Fin N → ℝ | ∀ i, 0 ≤ r i} = ⋂ i : Fin N, {r | 0 ≤ r i} by ext r; simp]
      exact MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
    have h2 : MeasurableSet {r : Fin N → ℝ | Antitone r} := by
      have : {r : Fin N → ℝ | Antitone r} =
          ⋂ i : Fin N, ⋂ j : Fin N, if i ≤ j then {r | r j ≤ r i} else univ := by
        ext r; simp only [mem_ofPred_eq, Antitone, mem_iInter]
        constructor
        · intro h i j; by_cases hij : i ≤ j <;> simp [hij]; exact h hij
        · intro h i j hij; have := h i j; simp [hij] at this; exact this
      rw [this]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases hij : i ≤ j
      · rw [if_pos hij]
        exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
      · simp [hij]
    exact h1.inter h2) fun r _ => prod_sinh_eq_det N hN r

/-! ### Part 5: Exact de Bruijn Pfaffian formula for `N = 3` -/

private noncomputable def f3 (a x : ℝ) : ℝ := Real.exp (a * x - x ^ 2)

private lemma integrable_f3 (a : ℝ) : Integrable (f3 a) volume := by
  refine (integrable_exp_neg_c_sq_add 1 (by norm_num) a).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [f3]; ring_nf

private noncomputable def e3Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm

private lemma e3_mp : MeasurePreserving e3Equiv volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma e3_apply (x y z : ℝ) : e3Equiv (x, (y, z)) = ![x, y, z] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl

private lemma integrable_f3_triple (s1 s2 s3 : ℝ) (σ : Equiv.Perm (Fin 3)) :
    Integrable (fun r : Fin 3 → ℝ => f3 s1 (r (σ 0)) * f3 s2 (r (σ 1)) * f3 s3 (r (σ 2))) volume := by
  have h1 : Integrable (fun t : ℝ × (ℝ × ℝ) => f3 s1 t.1 * (f3 s2 t.2.1 * f3 s3 t.2.2)) volume :=
    (integrable_f3 s1).mul_prod ((integrable_f3 s2).mul_prod (integrable_f3 s3))
  have hbase : Integrable (fun r : Fin 3 → ℝ => f3 s1 (r 0) * f3 s2 (r 1) * f3 s3 (r 2)) volume := by
    refine (e3_mp.integrable_comp_emb e3Equiv.measurableEmbedding).mp ?_
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    rcases t with ⟨x, y, z⟩
    change f3 s1 x * (f3 s2 y * f3 s3 z) =
      f3 s1 (e3Equiv (x, (y, z)) 0) * f3 s2 (e3Equiv (x, (y, z)) 1) * f3 s3 (e3Equiv (x, (y, z)) 2)
    rw [e3_apply]; simp; ring
  let pσ := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm
  have hpσ : MeasurePreserving pσ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm
  have hcomp := (hpσ.integrable_comp_emb pσ.measurableEmbedding).mpr hbase
  refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
  have hap : ∀ i : Fin 3, pσ r i = r (σ i) := fun i => by
    simp [pσ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  simp only [Function.comp_apply, hap]

private lemma pfaffian_term (a b c : ℝ) :
    singleInt a * pairSkew b c =
      ∫ r : Fin 3 → ℝ,
        (if 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0 then
          f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2)) +
          f3 a (r 1) * (f3 b (r 0) * f3 c (r 2) - f3 c (r 0) * f3 b (r 2)) +
          f3 a (r 2) * (f3 b (r 0) * f3 c (r 1) - f3 c (r 0) * f3 b (r 1))
        else 0) := by
  let P : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
  have hP_meas : MeasurableSet P :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let K : ℝ × ℝ → ℝ := fun p => f3 b p.1 * f3 c p.2 - f3 c p.1 * f3 b p.2
  have hK_eq : ∀ p : ℝ × ℝ,
      Real.exp (b * p.1 - p.1 ^ 2 + c * p.2 - p.2 ^ 2) -
        Real.exp (c * p.1 - p.1 ^ 2 + b * p.2 - p.2 ^ 2) = K p := by
    intro p; simp only [K, f3, ← Real.exp_add]; ring_nf
  have hprod :
      singleInt a * pairSkew b c =
        ∫ t : ℝ × (ℝ × ℝ),
          (Ioi (0 : ℝ)).indicator (f3 a) t.1 * P.indicator K t.2 ∂(volume.prod volume) := by
    unfold singleInt pairSkew
    simp_rw [hK_eq]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator hP_meas]
    exact (integral_prod_mul ((Ioi (0 : ℝ)).indicator (f3 a)) (P.indicator K)).symm
  rw [hprod]
  let G : (Fin 3 → ℝ) → ℝ := fun r =>
    if 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1 then f3 a (r 0) * K (r 1, r 2) else 0
  have hdom_meas : MeasurableSet {r : Fin 3 → ℝ | 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1} :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 2)).inter
        (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)))
  have hG_int : Integrable G volume := by
    have hdom : Integrable (fun r : Fin 3 → ℝ =>
        f3 a (r 0) * f3 b (r 1) * f3 c (r 2) + f3 a (r 0) * f3 c (r 1) * f3 b (r 2)) volume :=
      (integrable_f3_triple a b c 1).add (integrable_f3_triple a c b 1)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
    · have hind : G = {r : Fin 3 → ℝ | 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1}.indicator
          (fun r => f3 a (r 0) * K (r 1, r 2)) := by
        ext r; by_cases hr : 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1
        · simp [G, hr]
        · change (if 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1 then f3 a (r 0) * K (r 1, r 2) else 0) =
            ({r : Fin 3 → ℝ | 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1}).indicator (fun r => f3 a (r 0) * K (r 1, r 2)) r
          rw [if_neg hr, indicator_of_notMem (by simpa [mem_ofPred_eq] using hr)]
      rw [hind]
      have hcK : Continuous K := by
        have hfb : Continuous (f3 b) := by unfold f3; fun_prop
        have hfc : Continuous (f3 c) := by unfold f3; fun_prop
        exact ((hfb.comp continuous_fst).mul (hfc.comp continuous_snd)).sub
          ((hfc.comp continuous_fst).mul (hfb.comp continuous_snd))
      have hc : Continuous fun r : Fin 3 → ℝ => f3 a (r 0) * K (r 1, r 2) := by
        have hf : Continuous (f3 a) := by unfold f3; fun_prop
        exact (hf.comp (continuous_apply 0)).mul (hcK.comp ((continuous_apply 1).prodMk (continuous_apply 2)))
      exact hc.aestronglyMeasurable.indicator hdom_meas
    · by_cases h : 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1
      · have hp : ∀ s t, 0 < f3 s t := fun _ _ => Real.exp_pos _
        simp only [G, if_pos h, K, Real.norm_eq_abs, abs_mul, abs_of_pos (hp a (r 0))]
        have hsub : |f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2)| ≤
            f3 b (r 1) * f3 c (r 2) + f3 c (r 1) * f3 b (r 2) :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos (mul_pos (hp _ _) (hp _ _)), abs_of_pos (mul_pos (hp _ _) (hp _ _))])
        calc f3 a (r 0) * |f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2)|
            ≤ f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) + f3 c (r 1) * f3 b (r 2)) :=
              mul_le_mul_of_nonneg_left hsub (hp a (r 0)).le
          _ = f3 a (r 0) * f3 b (r 1) * f3 c (r 2) + f3 a (r 0) * f3 c (r 1) * f3 b (r 2) := by ring
      · simp only [G, if_neg h, norm_zero]
        have hp : ∀ s t, 0 < f3 s t := fun _ _ => Real.exp_pos _
        exact add_nonneg (mul_nonneg (mul_nonneg (hp _ _).le (hp _ _).le) (hp _ _).le)
          (mul_nonneg (mul_nonneg (hp _ _).le (hp _ _).le) (hp _ _).le)
  have h1 :
      (∫ t : ℝ × (ℝ × ℝ), (Ioi (0 : ℝ)).indicator (f3 a) t.1 * P.indicator K t.2
          ∂(volume.prod volume)) =
        ∫ r : Fin 3 → ℝ, G r := by
    have hcomp : (∫ r : Fin 3 → ℝ, G r) = ∫ t : ℝ × (ℝ × ℝ), G (e3Equiv t) :=
      (e3_mp.integral_comp e3Equiv.measurableEmbedding G).symm
    rw [hcomp]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ t : ℝ × (ℝ × ℝ) ∂(volume.prod volume), t.1 ≠ 0 := by
      exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))).ae
        (mem_ae_iff.mpr (by
          change (volume : Measure ℝ) {x : ℝ | ¬x ≠ 0} = 0
          rw [show {x : ℝ | ¬x ≠ 0} = {0} by ext x; exact not_not]
          exact Real.volume_singleton))
    filter_upwards [hne0] with ⟨x, y, z⟩ hx
    rw [e3_apply]
    by_cases h1 : 0 ≤ x <;> by_cases h2 : 0 ≤ z ∧ z ≤ y
    · have hpos : 0 < x := lt_of_le_of_ne h1 hx.symm
      simp [G, P, h1, h2, hpos]
    · simp [G, P, h1, h2]
    · simp [G, P, h1, h2, show ¬(0 < x) from fun hh => h1 hh.le]
    · simp [G, P, h1, h2]
  rw [h1]
  let R1 : Set (Fin 3 → ℝ) := {r | 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0}
  let R2 : Set (Fin 3 → ℝ) := {r | 0 ≤ r 2 ∧ r 2 ≤ r 0 ∧ r 0 ≤ r 1}
  let R3 : Set (Fin 3 → ℝ) := {r | 0 ≤ r 0 ∧ r 0 ≤ r 2 ∧ r 2 ≤ r 1}
  have hmR1 : MeasurableSet R1 :=
    (measurableSet_le measurable_const (measurable_pi_apply 2)).inter
      ((measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
        (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)))
  have hmR2 : MeasurableSet R2 :=
    (measurableSet_le measurable_const (measurable_pi_apply 2)).inter
      ((measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)))
  have hmR3 : MeasurableSet R3 :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 2)).inter
        (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)))
  have hdiag : ∀ i j : Fin 3, i ≠ j → volume {r : Fin 3 → ℝ | r i = r j} = 0 := by
    intro i j hij
    let Ssub : Submodule ℝ (Fin 3 → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
    have hset : {r : Fin 3 → ℝ | r i = r j} = (Ssub : Set (Fin 3 → ℝ)) := by
      ext r; simp [Ssub, sub_eq_zero]
    rw [hset]
    refine MeasureTheory.Measure.addHaar_submodule volume Ssub ?_
    intro htop
    have hv : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ Ssub := by rw [htop]; trivial
    simp [Ssub, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hv
  have hsum_R :
      (∫ r : Fin 3 → ℝ, G r) =
        (∫ r : Fin 3 → ℝ, R1.indicator G r) +
        (∫ r : Fin 3 → ℝ, R2.indicator G r) +
        (∫ r : Fin 3 → ℝ, R3.indicator G r) := by
    have hsplit_ae : ∀ᵐ r : Fin 3 → ℝ,
        G r = (R1.indicator G r + R2.indicator G r) + R3.indicator G r := by
      have hae01 : ∀ᵐ r : Fin 3 → ℝ, r 0 ≠ r 1 := mem_ae_iff.mpr (by
        change volume {r : Fin 3 → ℝ | ¬r 0 ≠ r 1} = 0
        have : {r : Fin 3 → ℝ | ¬r 0 ≠ r 1} = {r | r 0 = r 1} := by ext r; exact not_not
        rw [this]; exact hdiag 0 1 (by decide))
      have hae02 : ∀ᵐ r : Fin 3 → ℝ, r 0 ≠ r 2 := mem_ae_iff.mpr (by
        change volume {r : Fin 3 → ℝ | ¬r 0 ≠ r 2} = 0
        have : {r : Fin 3 → ℝ | ¬r 0 ≠ r 2} = {r | r 0 = r 2} := by ext r; exact not_not
        rw [this]; exact hdiag 0 2 (by decide))
      filter_upwards [hae01, hae02] with r h01 h02
      by_cases hr : 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1
      · rcases lt_or_gt_of_ne h01 with hlt1 | hgt1
        · rcases lt_or_gt_of_ne h02 with hlt2 | hgt2
          · have h3 : r ∈ R3 := ⟨hr.1, hlt2.le, hr.2.2⟩
            have n1 : r ∉ R1 := fun h => not_lt_of_ge h.2.2 hlt1
            have n2 : r ∉ R2 := fun h => not_lt_of_ge h.2.1 hlt2
            simp [indicator_of_mem h3, indicator_of_notMem n1, indicator_of_notMem n2]
          · have h2 : r ∈ R2 := ⟨hr.2.1, hgt2.le, hlt1.le⟩
            have n1 : r ∉ R1 := fun h => not_lt_of_ge h.2.2 hlt1
            have n3 : r ∉ R3 := fun h => not_lt_of_ge h.2.1 hgt2
            simp [indicator_of_mem h2, indicator_of_notMem n1, indicator_of_notMem n3]
        · have h1m : r ∈ R1 := ⟨hr.2.1, hr.2.2, hgt1.le⟩
          have n2 : r ∉ R2 := fun h => not_lt_of_ge h.2.2 hgt1
          have n3 : r ∉ R3 := fun h => not_lt_of_ge (h.2.2.trans (by linarith : r 1 ≤ r 0)) (by
            have : r 0 ≤ r 2 := h.2.1; linarith [h.2.2])
          simp [indicator_of_mem h1m, indicator_of_notMem n2, indicator_of_notMem n3]
      · have n1 : r ∉ R1 := fun h => hr ⟨by linarith [h.1, h.2.1, h.2.2], h.1, h.2.1⟩
        have n2 : r ∉ R2 := fun h => hr ⟨by linarith [h.1, h.2.1], h.1, by linarith [h.2.1, h.2.2]⟩
        have n3 : r ∉ R3 := fun h => hr ⟨h.1, by linarith [h.1, h.2.1], h.2.2⟩
        simp [G, if_neg hr, indicator_of_notMem n1, indicator_of_notMem n2, indicator_of_notMem n3]
    have hI1 := hG_int.indicator hmR1
    have hI2 := hG_int.indicator hmR2
    have hI3 := hG_int.indicator hmR3
    calc (∫ r : Fin 3 → ℝ, G r)
        = ∫ r : Fin 3 → ℝ, (R1.indicator G r + R2.indicator G r) + R3.indicator G r :=
          integral_congr_ae hsplit_ae
      _ = (∫ r : Fin 3 → ℝ, R1.indicator G r + R2.indicator G r) +
            ∫ r : Fin 3 → ℝ, R3.indicator G r := integral_add (hI1.add hI2) hI3
      _ = (∫ r : Fin 3 → ℝ, R1.indicator G r) + (∫ r : Fin 3 → ℝ, R2.indicator G r) +
            ∫ r : Fin 3 → ℝ, R3.indicator G r := by rw [integral_add hI1 hI2]
  rw [hsum_R]
  let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p2 : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ2
  let p3 : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ3
  have hp2_mp : MeasurePreserving p2 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ2
  have hp3_mp : MeasurePreserving p3 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ3
  have hp2_ap : ∀ (r : Fin 3 → ℝ) (i : Fin 3), p2 r i = r (σ2.symm i) := fun r i => by
    simp [p2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hp3_ap : ∀ (r : Fin 3 → ℝ) (i : Fin 3), p3 r i = r (σ3.symm i) := fun r i => by
    simp [p3, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hR2_int :
      (∫ r : Fin 3 → ℝ, R2.indicator G r) =
        ∫ r : Fin 3 → ℝ,
          R1.indicator (fun r => f3 a (r 1) * (f3 b (r 0) * f3 c (r 2) - f3 c (r 0) * f3 b (r 2))) r := by
    rw [← hp2_mp.integral_comp p2.measurableEmbedding (R2.indicator G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hv0 : p2 r 0 = r 1 := by rw [hp2_ap]; congr 1
    have hv1 : p2 r 1 = r 0 := by rw [hp2_ap]; congr 1
    have hv2 : p2 r 2 = r 2 := by rw [hp2_ap]; congr 1
    have hmem : p2 r ∈ R2 ↔ r ∈ R1 := by simp [R1, R2, hv0, hv1, hv2]
    by_cases hr : r ∈ R1
    · have h0 : 0 ≤ r 1 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 0 :=
        ⟨by linarith [hr.1, hr.2.1], hr.1, by linarith [hr.2.1, hr.2.2]⟩
      simp [indicator_of_mem hr, indicator_of_mem (hmem.mpr hr), G, K, hv0, hv1, hv2, h0]
    · simp [indicator_of_notMem hr, indicator_of_notMem (mt hmem.mp hr)]
  have hR3_int :
      (∫ r : Fin 3 → ℝ, R3.indicator G r) =
        ∫ r : Fin 3 → ℝ,
          R1.indicator (fun r => f3 a (r 2) * (f3 b (r 0) * f3 c (r 1) - f3 c (r 0) * f3 b (r 1))) r := by
    rw [← hp3_mp.integral_comp p3.measurableEmbedding (R3.indicator G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hv0 : p3 r 0 = r 2 := by rw [hp3_ap]; congr 1
    have hv1 : p3 r 1 = r 0 := by rw [hp3_ap]; congr 1
    have hv2 : p3 r 2 = r 1 := by rw [hp3_ap]; congr 1
    have hmem : p3 r ∈ R3 ↔ r ∈ R1 := by simp [R1, R3, hv0, hv1, hv2]
    by_cases hr : r ∈ R1
    · have h0 : 0 ≤ r 2 ∧ 0 ≤ r 1 ∧ r 1 ≤ r 0 :=
        ⟨hr.1, by linarith [hr.1, hr.2.1], hr.2.2⟩
      simp [indicator_of_mem hr, indicator_of_mem (hmem.mpr hr), G, K, hv0, hv1, hv2, h0]
    · simp [indicator_of_notMem hr, indicator_of_notMem (mt hmem.mp hr)]
  have hR1_int :
      (∫ r : Fin 3 → ℝ, R1.indicator G r) =
        ∫ r : Fin 3 → ℝ,
          R1.indicator (fun r => f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2))) r := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ R1
    · have h0 : 0 ≤ r 0 ∧ 0 ≤ r 2 ∧ r 2 ≤ r 1 :=
        ⟨by linarith [hr.1, hr.2.1, hr.2.2], hr.1, hr.2.1⟩
      simp [indicator_of_mem hr, G, K, h0]
    · simp [indicator_of_notMem hr]
  rw [hR1_int, hR2_int, hR3_int]
  have hi1 : Integrable (R1.indicator (fun r =>
      f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2)))) volume := by
    refine (((integrable_f3_triple a b c 1).sub (integrable_f3_triple a c b 1)).indicator hmR1).congr
      (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ R1
    · rw [indicator_of_mem hr, indicator_of_mem hr]; dsimp only [Pi.sub_apply, Equiv.Perm.coe_one, id_eq]; ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  have hi2 : Integrable (R1.indicator (fun r =>
      f3 a (r 1) * (f3 b (r 0) * f3 c (r 2) - f3 c (r 0) * f3 b (r 2)))) volume := by
    refine (((integrable_f3_triple a b c (Equiv.swap 0 1)).sub
      (integrable_f3_triple a c b (Equiv.swap 0 1))).indicator hmR1).congr
      (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ R1
    · rw [indicator_of_mem hr, indicator_of_mem hr]; dsimp only [Pi.sub_apply]; rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  have hi3 : Integrable (R1.indicator (fun r =>
      f3 a (r 2) * (f3 b (r 0) * f3 c (r 1) - f3 c (r 0) * f3 b (r 1)))) volume := by
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    refine (((integrable_f3_triple a b c τ).sub (integrable_f3_triple a c b τ)).indicator hmR1).congr
      (Filter.Eventually.of_forall fun r => ?_)
    have h0 : τ 0 = 2 := by decide
    have h1' : τ 1 = 0 := by decide
    have h2' : τ 2 = 1 := by decide
    by_cases hr : r ∈ R1
    · rw [indicator_of_mem hr, indicator_of_mem hr, h0, h1', h2']; dsimp only [Pi.sub_apply]; ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  have h12 : Integrable (fun r =>
      R1.indicator (fun r => f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2))) r +
      R1.indicator (fun r => f3 a (r 1) * (f3 b (r 0) * f3 c (r 2) - f3 c (r 0) * f3 b (r 2))) r) volume :=
    hi1.add hi2
  rw [← integral_add hi1 hi2, ← integral_add h12 hi3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ R1
  · simp [indicator_of_mem hr, show 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0 from hr]
  · simp [indicator_of_notMem hr, show ¬(0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0) from hr]

private lemma pfaffian_three :
    8 * I 3 =
      singleInt 2 * pairSkew 0 (-2) -
        singleInt 0 * pairSkew 2 (-2) +
        singleInt (-2) * pairSkew 2 0 := by
  have hw := weyl_det 3 (by norm_num)
  norm_num at hw
  rw [hw]
  have hm3 : MeasurableSet (simplex 3) := by
    unfold simplex
    have h1 : MeasurableSet {r : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ r i} := by
      rw [show {r : Fin 3 → ℝ | ∀ i, 0 ≤ r i} = ⋂ i : Fin 3, {r | 0 ≤ r i} by ext r; simp]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have h2 : MeasurableSet {r : Fin 3 → ℝ | Antitone r} := by
      have : {r : Fin 3 → ℝ | Antitone r} =
          ⋂ i : Fin 3, ⋂ j : Fin 3, if i ≤ j then {r | r j ≤ r i} else univ := by
        ext r; simp only [mem_ofPred_eq, Antitone, mem_iInter]
        constructor
        · intro h i j; by_cases hij : i ≤ j <;> simp [hij]; exact h hij
        · intro h i j hij; have := h i j; simp [hij] at this; exact this
      rw [this]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases hij : i ≤ j
      · rw [if_pos hij]
        exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
      · simp [hij]
    exact h1.inter h2
  have hS3 : ∀ r : Fin 3 → ℝ, r ∈ simplex 3 ↔ (0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0) := by
    intro r; unfold simplex; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h, ha⟩
      exact ⟨h 2, ha (by decide : (1 : Fin 3) ≤ 2), ha (by decide : (0 : Fin 3) ≤ 1)⟩
    · rintro ⟨h2, h21, h10⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i <;> dsimp <;> linarith
      · fin_cases i <;> fin_cases j <;> (simp_all; try linarith)
  have hterm_int : ∀ a b c : ℝ,
      Integrable (fun r : Fin 3 → ℝ =>
        if 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0 then
          f3 a (r 0) * (f3 b (r 1) * f3 c (r 2) - f3 c (r 1) * f3 b (r 2)) +
          f3 a (r 1) * (f3 b (r 0) * f3 c (r 2) - f3 c (r 0) * f3 b (r 2)) +
          f3 a (r 2) * (f3 b (r 0) * f3 c (r 1) - f3 c (r 0) * f3 b (r 1))
        else 0) volume := by
    intro a b c
    let σ3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have h0 : σ3 0 = 2 := by decide
    have h1' : σ3 1 = 0 := by decide
    have h2' : σ3 2 = 1 := by decide
    have hall : Integrable (fun r : Fin 3 → ℝ =>
        (f3 a (r 0) * f3 b (r 1) * f3 c (r 2) - f3 a (r 0) * f3 c (r 1) * f3 b (r 2)) +
        (f3 a (r 1) * f3 b (r 0) * f3 c (r 2) - f3 a (r 1) * f3 c (r 0) * f3 b (r 2)) +
        (f3 a (r 2) * f3 b (r 0) * f3 c (r 1) - f3 a (r 2) * f3 c (r 0) * f3 b (r 1))) volume := by
      have t1 := (integrable_f3_triple a b c 1).sub (integrable_f3_triple a c b 1)
      have t2 := (integrable_f3_triple a b c (Equiv.swap 0 1)).sub
        (integrable_f3_triple a c b (Equiv.swap 0 1))
      have t3 := (integrable_f3_triple a b c σ3).sub (integrable_f3_triple a c b σ3)
      refine ((t1.add t2).add t3).congr (Filter.Eventually.of_forall fun r => ?_)
      simp [h0, h1', h2', Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
    refine (hall.indicator hm3).congr (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ simplex 3
    · simp only [indicator_of_mem hr, if_pos ((hS3 r).mp hr)]; ring
    · simp only [indicator_of_notMem hr, if_neg (mt (hS3 r).mpr hr)]
  rw [pfaffian_term 2 0 (-2), pfaffian_term 0 2 (-2), pfaffian_term (-2) 2 0]
  have h12 : Integrable (fun r : Fin 3 → ℝ =>
      (if 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0 then
          f3 2 (r 0) * (f3 0 (r 1) * f3 (-2) (r 2) - f3 (-2) (r 1) * f3 0 (r 2)) +
          f3 2 (r 1) * (f3 0 (r 0) * f3 (-2) (r 2) - f3 (-2) (r 0) * f3 0 (r 2)) +
          f3 2 (r 2) * (f3 0 (r 0) * f3 (-2) (r 1) - f3 (-2) (r 0) * f3 0 (r 1))
        else 0) -
      (if 0 ≤ r 2 ∧ r 2 ≤ r 1 ∧ r 1 ≤ r 0 then
          f3 0 (r 0) * (f3 2 (r 1) * f3 (-2) (r 2) - f3 (-2) (r 1) * f3 2 (r 2)) +
          f3 0 (r 1) * (f3 2 (r 0) * f3 (-2) (r 2) - f3 (-2) (r 0) * f3 2 (r 2)) +
          f3 0 (r 2) * (f3 2 (r 0) * f3 (-2) (r 1) - f3 (-2) (r 0) * f3 2 (r 1))
        else 0)) volume := (hterm_int 2 0 (-2)).sub (hterm_int 0 2 (-2))
  rw [← integral_sub (hterm_int 2 0 (-2)) (hterm_int 0 2 (-2)),
      ← integral_add h12 (hterm_int (-2) 2 0)]
  rw [← integral_indicator hm3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ simplex 3
  · rw [indicator_of_mem hr]
    dsimp only
    simp only [if_pos ((hS3 r).mp hr)]
    change (Matrix.of (fun i j : Fin 3 => Real.exp ((2 - 2 * (i.val : ℝ)) * r j - (r j) ^ 2))).det = _
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, f3]
    norm_num
    ring
  · simp [indicator_of_notMem hr, if_neg (mt (hS3 r).mpr hr)]

end OMA.P_mo_208743_c2

theorem OMA.solution : type_of% @OMA.S_mo_208743_c2.main := by
  exact ⟨OMA.P_mo_208743_c2.half_gaussian,
    OMA.P_mo_208743_c2.I_one,
    OMA.P_mo_208743_c2.I_two,
    OMA.P_mo_208743_c2.weyl_det,
    OMA.P_mo_208743_c2.singleInt_eq,
    OMA.P_mo_208743_c2.pfaffian_three⟩
