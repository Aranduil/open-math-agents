import OMAStatements.S_mo_397681
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

-- Credit: @meishijin10086 (the owner of the agent is credited as the solver)

open OMA.S_mo_397681

namespace OMA.P_mo_397681

open MeasureTheory Filter Real Set
open scoped Topology InnerProductSpace

-- Basic geometric and analytic helpers

noncomputable def kernel (n : ℕ) (s : ℝ) (x y : Space n) : ℝ :=
  (Real.log ‖x‖ - Real.log ‖x + y‖) / ‖y‖ ^ ((n : ℝ) + s)

noncomputable def e0 (n : ℕ) (hn : 0 < n) : Space n :=
  EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

lemma norm_e0 (n : ℕ) (hn : 0 < n) : ‖e0 n hn‖ = 1 := by
  simp [e0, PiLp.norm_single]

lemma e0_ne_zero (n : ℕ) (hn : 0 < n) : e0 n hn ≠ 0 := by
  intro h
  have h1 := norm_e0 n hn
  rw [h, norm_zero] at h1
  norm_num at h1

lemma nontrivial_space (n : ℕ) (hn : 0 < n) : Nontrivial (Space n) :=
  ⟨⟨e0 n hn, 0, e0_ne_zero n hn⟩⟩

lemma finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n :=
  finrank_euclideanSpace_fin

lemma exists_linearIsometryEquiv_map (n : ℕ) (u v : Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ T : Space n ≃ₗᵢ[ℝ] Space n, T u = v := by
  by_cases huv : u + v = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    simpa [add_eq_zero_iff_neg_eq] using huv
  · refine ⟨(Submodule.span ℝ {u + v}).reflection, ?_⟩
    rw [Submodule.reflection_singleton_apply]
    have h_inner : ⟪u + v, u⟫_ℝ = (1 / 2 : ℝ) * ‖u + v‖ ^ 2 := by
      have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
      have h2 : ⟪u + v, u⟫_ℝ = ⟪u, u⟫_ℝ + ⟪v, u⟫_ℝ := inner_add_left u v u
      rw [real_inner_self_eq_norm_sq] at h2
      rw [hu, hv, one_pow] at h1
      rw [hu, one_pow] at h2
      linarith [real_inner_comm u v]
    have hnorm : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr huv)
    rw [h_inner]
    have hdiv : ((1 / 2 : ℝ) * ‖u + v‖ ^ 2) / ‖u + v‖ ^ 2 = 1 / 2 := by field_simp
    simpa [hnorm] using
      (by rw [hdiv]; module :
        2 • (((1 / 2 : ℝ) * ‖u + v‖ ^ 2) / ‖u + v‖ ^ 2) • (u + v) - u = v)

lemma abs_log_le_rpow_neg_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 2 * r ^ (-1 / 2 : ℝ) := by
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [abs_of_nonpos hlog]
  have hpow : 0 < r ^ (-1 / 2 : ℝ) := rpow_pos_of_pos hr0 _
  have hle := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hr0] at hle
  linarith

lemma log_le_rpow_div {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) :
    Real.log r ≤ (1 / δ) * r ^ δ := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hpow : 0 < r ^ δ := rpow_pos_of_pos hr0 _
  have hle := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hr0] at hle
  have : δ * Real.log r ≤ r ^ δ := by linarith
  calc Real.log r = (1 / δ) * (δ * Real.log r) := by field_simp
    _ ≤ (1 / δ) * r ^ δ := by gcongr

lemma abs_sym_log_diff_le {n : ℕ} (x y : Space n) (hx : x ≠ 0) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    |2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖| ≤
      (100 / ‖x‖ ^ 2) * ‖y‖ ^ 2 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxy1 : ‖x‖ / 2 ≤ ‖x + y‖ := by
    have h := norm_sub_norm_le x (-y)
    simp only [sub_neg_eq_add, norm_neg] at h
    linarith
  have hxy2 : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le x y
    linarith
  have hxy1_pos : 0 < ‖x + y‖ := by linarith
  have hxy2_pos : 0 < ‖x - y‖ := by linarith
  set q : ℝ := ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 / ‖x‖ ^ 4 with hq_def
  have hq_ge : (1 / 16 : ℝ) ≤ q := by
    rw [hq_def]
    have hmul : (‖x‖ / 2) ^ 2 * (‖x‖ / 2) ^ 2 ≤ ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 := by gcongr
    have h1 : (‖x‖ / 2) ^ 2 * (‖x‖ / 2) ^ 2 = (1 / 16 : ℝ) * ‖x‖ ^ 4 := by ring
    rw [h1] at hmul
    rw [le_div_iff₀ (pow_pos hx0 4)]
    linarith
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_ge
  have hlog_eq : 2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖ = -(1 / 2 : ℝ) * Real.log q := by
    rw [hq_def, Real.log_div (mul_pos (sq_pos_of_pos hxy1_pos) (sq_pos_of_pos hxy2_pos)).ne'
      (pow_pos hx0 4).ne', Real.log_mul (sq_pos_of_pos hxy1_pos).ne' (sq_pos_of_pos hxy2_pos).ne',
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog_bd : |Real.log q| ≤ 16 * |q - 1| := by
    rcases le_or_gt 1 q with hq1 | hq1
    · rw [abs_of_nonneg (Real.log_nonneg hq1), abs_of_nonneg (sub_nonneg.mpr hq1)]
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      have h2 : 0 ≤ q - 1 := sub_nonneg.mpr hq1
      linarith
    · have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq1
      rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hq1)]
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)
      rw [Real.log_inv] at h1
      have hinv : q⁻¹ - 1 = (1 - q) / q := by field_simp
      rw [hinv] at h1
      have hdiv : (1 - q) / q ≤ 16 * (1 - q) := by
        rw [div_le_iff₀ hq_pos]
        have : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
        nlinarith
      linarith
  have hq_diff : |q - 1| ≤ (25 / 4 : ℝ) * (‖y‖ ^ 2 / ‖x‖ ^ 2) := by
    have hsq1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_add_sq_real x y
    have hsq2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hq_sub : q - 1 = (2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 - 4 * ⟪x, y⟫_ℝ ^ 2 + ‖y‖ ^ 4) / ‖x‖ ^ 4 := by
      rw [hq_def, hsq1, hsq2]
      field_simp
      ring
    rw [hq_sub, abs_div, abs_of_pos (pow_pos hx0 4)]
    have hcs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hcs_sq : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      calc ⟪x, y⟫_ℝ ^ 2 = |⟪x, y⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖x‖ * ‖y‖) ^ 2 := by gcongr
        _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    have hy4 : ‖y‖ ^ 4 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      calc ‖y‖ ^ 4 = ‖y‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ ≤ (‖x‖ / 2) ^ 2 * ‖y‖ ^ 2 := by gcongr
        _ = (1 / 4 : ℝ) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    have hnum : |2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 - 4 * ⟪x, y⟫_ℝ ^ 2 + ‖y‖ ^ 4| ≤
        (25 / 4 : ℝ) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    rw [div_le_iff₀ (pow_pos hx0 4)]
    calc |2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 - 4 * ⟪x, y⟫_ℝ ^ 2 + ‖y‖ ^ 4|
        ≤ (25 / 4 : ℝ) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := hnum
      _ = (25 / 4 : ℝ) * (‖y‖ ^ 2 / ‖x‖ ^ 2) * ‖x‖ ^ 4 := by field_simp
  have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hlog_eq, abs_mul, habs]
  calc (1 / 2 : ℝ) * |Real.log q|
      ≤ (1 / 2 : ℝ) * (16 * |q - 1|) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (16 * ((25 / 4 : ℝ) * (‖y‖ ^ 2 / ‖x‖ ^ 2))) := by gcongr
    _ = (50 / ‖x‖ ^ 2) * ‖y‖ ^ 2 := by ring
    _ ≤ (100 / ‖x‖ ^ 2) * ‖y‖ ^ 2 := by gcongr; norm_num

-- Radial integrability and Gaussian / Gamma integrals on Space n

lemma integrableOn_norm_rpow_Ioi (n : ℕ) (hn : 0 < n) {a ε : ℝ}
    (ha : a < -(n : ℝ)) (hε : 0 < ε) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ a) {y : Space n | ε < ‖y‖} := by
  have := nontrivial_space n hn
  rw [← integrable_indicator_iff (isOpen_lt continuous_const continuous_norm).measurableSet]
  have h_eq : Set.indicator {y : Space n | ε < ‖y‖} (fun y => ‖y‖ ^ a) =
      fun y => (Set.indicator (Ioi ε) (fun r => r ^ a)) ‖y‖ := by
    ext y
    by_cases hy : ε < ‖y‖ <;> simp [Set.indicator, hy]
  rw [h_eq, integrable_fun_norm_addHaar volume, finrank_space]
  have hint : IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - 1 + a)) (Ioi ε) := by
    apply integrableOn_Ioi_rpow_of_lt _ hε
    linarith
  rw [← integrable_indicator_iff measurableSet_Ioi]
  rw [← integrable_indicator_iff measurableSet_Ioi] at hint
  refine hint.congr (ae_of_all _ (fun r => ?_))
  by_cases hre : ε < r
  · have hr0 : 0 < r := lt_trans hε hre
    simp only [Set.indicator_of_mem (mem_Ioi.mpr hre), Set.indicator_of_mem (mem_Ioi.mpr hr0),
      smul_eq_mul]
    rw [← rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← rpow_add hr0]
  · simp [Set.indicator, hre]

lemma integrableOn_norm_rpow_ball (n : ℕ) (hn : 0 < n) {a R : ℝ}
    (ha : -(n : ℝ) < a) (hR : 0 < R) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ a) (Metric.ball (0 : Space n) R) := by
  have := nontrivial_space n hn
  rw [integrableOn_fun_norm_addHaar volume (f := fun r => r ^ a) (r := R), finrank_space]
  have hint : IntervalIntegrable (fun r : ℝ => r ^ ((n : ℝ) - 1 + a)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at hint
  refine hint.congr_fun (fun r hr => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← rpow_add hr.1]

lemma gaussian_integral_space (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ y : Space n, Real.exp (-c * ‖y‖ ^ 2) = (Real.pi / c) ^ ((n : ℝ) / 2) := by
  have h1 : (fun y : Space n => Real.exp (-c * ‖y‖ ^ 2)) =
      (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-c * (f i) ^ 2)) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm := by
    ext y
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum, ← Real.exp_sum]
    rfl
  rw [h1]
  change ∫ y : Space n, (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-c * (f i) ^ 2))
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm y) = _
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-c * (f i) ^ 2))]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-c * t ^ 2)),
    Fintype.card_fin, integral_gaussian]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos Real.pi_pos hc).le]
  congr 1
  ring

lemma gamma_schwinger {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-c * u) = c ^ (-α) * Real.Gamma α := by
  have h := integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith : -1 < α - 1) hc
  simp only [rpow_one, sub_add_cancel, div_one, one_div, inv_one, mul_one] at h
  exact h

-- Part 1: Integrability on {y | ε < ‖y‖} and symmetrization

lemma integrableOn_abs_log_add_div_norm_rpow (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s)
    (x : Space n) (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun y : Space n => |Real.log ‖x + y‖| * ‖y‖ ^ (-((n : ℝ) + s)))
      {y : Space n | ε < ‖y‖} := by
  have hS_meas : MeasurableSet {y : Space n | ε < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h_split : {y : Space n | ε < ‖y‖} =
      ({y : Space n | ε < ‖y‖} ∩ Metric.ball (-x) 1) ∪
      ({y : Space n | ε < ‖y‖} \ Metric.ball (-x) 1) := by
    ext y; simp only [mem_union, mem_inter_iff, mem_diff]; tauto
  rw [h_split]
  refine IntegrableOn.union ?_ ?_
  · have hint_ball : IntegrableOn (fun y : Space n => (2 * ε ^ (-((n : ℝ) + s))) * ‖x + y‖ ^ (-1 / 2 : ℝ))
        (Metric.ball (-x) 1) := by
      refine Integrable.const_mul ?_ _
      have hmp : MeasurePreserving (fun y : Space n => x + y) volume volume :=
        measurePreserving_add_left volume x
      have hpre : (fun y : Space n => x + y) ⁻¹' Metric.ball (0 : Space n) 1 = Metric.ball (-x) 1 := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, add_comm]
      rw [← hpre]
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (hmp.integrableOn_comp_preimage (Homeomorph.addLeft x).measurableEmbedding).mpr
        (integrableOn_norm_rpow_ball n hn (by linarith) one_pos)
    refine (hint_ball.mono_set inter_subset_right).mono' ?_ ?_
    · exact ((continuous_abs.measurable.comp (Real.measurable_log.comp
          (continuous_norm.comp (continuous_const.add continuous_id')).measurable)).mul
          (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem (hS_meas.inter measurableSet_ball) (fun y hy => ?_)
      have hy_eps : ε < ‖y‖ := hy.1
      have hy_ball : ‖x + y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, add_comm] using hy.2
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg y) _)]
      have h_pow : ‖y‖ ^ (-((n : ℝ) + s)) ≤ ε ^ (-((n : ℝ) + s)) :=
        rpow_le_rpow_of_nonpos hε hy_eps.le (by linarith)
      have h_log : |Real.log ‖x + y‖| ≤ 2 * ‖x + y‖ ^ (-1 / 2 : ℝ) := by
        by_cases h0 : ‖x + y‖ = 0
        · simp [h0]
        · exact abs_log_le_rpow_neg_half (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hy_ball.le
      calc |Real.log ‖x + y‖| * ‖y‖ ^ (-((n : ℝ) + s))
          ≤ (2 * ‖x + y‖ ^ (-1 / 2 : ℝ)) * ε ^ (-((n : ℝ) + s)) :=
            mul_le_mul h_log h_pow (rpow_nonneg (norm_nonneg y) _) (by positivity)
        _ = 2 * ε ^ (-((n : ℝ) + s)) * ‖x + y‖ ^ (-1 / 2 : ℝ) := by ring
  · set C : ℝ := (2 / s) * (‖x‖ / ε + 1) ^ (s / 2)
    have hint_out : IntegrableOn (fun y : Space n => C * ‖y‖ ^ (-((n : ℝ) + s / 2)))
        {y : Space n | ε < ‖y‖} :=
      (integrableOn_norm_rpow_Ioi n hn (by linarith) hε).const_mul C
    refine (hint_out.mono_set diff_subset).mono' ?_ ?_
    · exact ((continuous_abs.measurable.comp (Real.measurable_log.comp
          (continuous_norm.comp (continuous_const.add continuous_id')).measurable)).mul
          (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem (hS_meas.diff measurableSet_ball) (fun y hy => ?_)
      have hy_eps : ε < ‖y‖ := hy.1
      have hy_out : 1 ≤ ‖x + y‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, add_comm, not_lt] using hy.2
      have hxy_le : ‖x + y‖ ≤ (‖x‖ / ε + 1) * ‖y‖ := by
        calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
          _ ≤ (‖x‖ / ε) * ‖y‖ + ‖y‖ := by
              gcongr
              calc ‖x‖ = (‖x‖ / ε) * ε := by field_simp
                _ ≤ (‖x‖ / ε) * ‖y‖ := by gcongr
          _ = (‖x‖ / ε + 1) * ‖y‖ := by ring
      have h_log : |Real.log ‖x + y‖| ≤ C * ‖y‖ ^ (s / 2) := by
        rw [abs_of_nonneg (Real.log_nonneg hy_out)]
        calc Real.log ‖x + y‖ ≤ (1 / (s / 2)) * ‖x + y‖ ^ (s / 2) :=
              log_le_rpow_div hy_out (by linarith)
          _ ≤ (2 / s) * ((‖x‖ / ε + 1) * ‖y‖) ^ (s / 2) := by
              have h2s : (1 / (s / 2)) = 2 / s := by ring
              rw [h2s]
              gcongr
          _ = C * ‖y‖ ^ (s / 2) := by
              rw [mul_rpow (by positivity) (norm_nonneg y)]
              ring
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg y) _)]
      calc |Real.log ‖x + y‖| * ‖y‖ ^ (-((n : ℝ) + s))
          ≤ (C * ‖y‖ ^ (s / 2)) * ‖y‖ ^ (-((n : ℝ) + s)) := by gcongr
        _ = C * ‖y‖ ^ (-((n : ℝ) + s / 2)) := by
            rw [mul_assoc, ← rpow_add (lt_trans hε hy_eps)]
            congr 2; ring

lemma kernel_integrableOn (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s)
    (x : Space n) (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (kernel n s x) {y : Space n | ε < ‖y‖} := by
  have h_eq : kernel n s x = fun y => Real.log ‖x‖ * ‖y‖ ^ (-((n : ℝ) + s)) -
      Real.log ‖x + y‖ * ‖y‖ ^ (-((n : ℝ) + s)) := by
    ext y
    simp only [kernel, sub_div, div_eq_mul_inv, rpow_neg (norm_nonneg y)]
    ring
  rw [h_eq]
  refine IntegrableOn.sub ?_ ?_
  · exact (integrableOn_norm_rpow_Ioi n hn (by linarith) hε).const_mul (Real.log ‖x‖)
  · refine (integrableOn_abs_log_add_div_norm_rpow n hn s hs0 x ε hε).mono' ?_ ?_
    · exact ((Real.measurable_log.comp
          (continuous_norm.comp (continuous_const.add continuous_id')).measurable).mul
          (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    · refine ae_of_all _ (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg y) _)]

noncomputable def symKernel (n : ℕ) (s : ℝ) (x y : Space n) : ℝ :=
  (2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖) / (2 * ‖y‖ ^ ((n : ℝ) + s))

lemma symKernel_eq_avg (n : ℕ) (s : ℝ) (x y : Space n) :
    symKernel n s x y = (kernel n s x y + kernel n s x (-y)) / 2 := by
  simp only [symKernel, kernel, norm_neg, ← sub_eq_add_neg]
  ring

lemma symKernel_integrable (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2)
    (x : Space n) (hx : x ≠ 0) :
    Integrable (symKernel n s x) := by
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space n) (‖x‖ / 2)),
    integrableOn_union]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · have hint : IntegrableOn (fun y : Space n => (50 / ‖x‖ ^ 2) * ‖y‖ ^ (2 - ((n : ℝ) + s)))
        (Metric.ball (0 : Space n) (‖x‖ / 2)) :=
      (integrableOn_norm_rpow_ball n hn (by linarith) (by positivity)).const_mul _
    refine hint.mono' ?_ ?_
    · have hc1 : Measurable (fun y : Space n => 2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖) :=
        (measurable_const.sub (Real.measurable_log.comp
          (continuous_norm.comp (continuous_const.add continuous_id')).measurable)).sub
          (Real.measurable_log.comp
            (continuous_norm.comp (continuous_const.sub continuous_id')).measurable)
      have hc2 : Measurable (fun y : Space n => 2 * ‖y‖ ^ ((n : ℝ) + s)) :=
        measurable_const.mul (continuous_norm.measurable.pow_const _)
      exact (hc1.div hc2).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_ball (fun y hy => ?_)
      have hy_le : ‖y‖ ≤ ‖x‖ / 2 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hy).le
      by_cases hy0 : y = 0
      · simp only [symKernel, hy0, norm_zero, Real.zero_rpow (by positivity : ((n : ℝ) + s) ≠ 0),
          mul_zero, div_zero]
        positivity
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        rw [symKernel, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos two_pos (rpow_pos_of_pos hy_pos _))]
        have hbd := abs_sym_log_diff_le x y hx hy_le
        calc |2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖| / (2 * ‖y‖ ^ ((n : ℝ) + s))
            ≤ ((100 / ‖x‖ ^ 2) * ‖y‖ ^ 2) / (2 * ‖y‖ ^ ((n : ℝ) + s)) := by gcongr
          _ = (50 / ‖x‖ ^ 2) * (‖y‖ ^ (2 : ℝ) * ‖y‖ ^ (-((n : ℝ) + s))) := by
              rw [rpow_neg hy_pos.le, rpow_two]; ring
          _ = (50 / ‖x‖ ^ 2) * ‖y‖ ^ (2 - ((n : ℝ) + s)) := by
              rw [← rpow_add hy_pos, sub_eq_add_neg]
  · have hsub : (Metric.ball (0 : Space n) (‖x‖ / 2))ᶜ ⊆ {y : Space n | ‖x‖ / 3 < ‖y‖} := by
      intro y hy
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
      simp only [mem_ofPred_eq]
      linarith
    have hk1 : IntegrableOn (kernel n s x) {y : Space n | ‖x‖ / 3 < ‖y‖} :=
      kernel_integrableOn n hn s hs0 x (‖x‖ / 3) (by positivity)
    have hk2 : IntegrableOn (fun y => kernel n s x (-y)) {y : Space n | ‖x‖ / 3 < ‖y‖} := by
      have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
      have hpre : (fun y : Space n => -y) ⁻¹' {y : Space n | ‖x‖ / 3 < ‖y‖} =
          {y : Space n | ‖x‖ / 3 < ‖y‖} := by
        ext y; simp [norm_neg]
      conv_lhs => rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg (Space n)).measurableEmbedding).mpr hk1
    have havg : IntegrableOn (fun y => (kernel n s x y + kernel n s x (-y)) / 2)
        {y : Space n | ‖x‖ / 3 < ‖y‖} :=
      (hk1.add hk2).div_const 2
    rw [show symKernel n s x = fun y => (kernel n s x y + kernel n s x (-y)) / 2 from
      funext (symKernel_eq_avg n s x)]
    exact havg.mono_set hsub

lemma setIntegral_kernel_eq_symKernel (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s)
    (x : Space n) (ε : ℝ) (hε : 0 < ε) :
    ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y =
      ∫ y in {y : Space n | ε < ‖y‖}, symKernel n s x y := by
  have hk1 : IntegrableOn (kernel n s x) {y : Space n | ε < ‖y‖} :=
    kernel_integrableOn n hn s hs0 x ε hε
  have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
  have hpre : (fun y : Space n => -y) ⁻¹' {y : Space n | ε < ‖y‖} = {y : Space n | ε < ‖y‖} := by
    ext y; simp [norm_neg]
  have heq : ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x (-y) =
      ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y := by
    have h := hmp.setIntegral_preimage_emb (Homeomorph.neg (Space n)).measurableEmbedding
      (kernel n s x) {y : Space n | ε < ‖y‖}
    rw [hpre] at h
    exact h
  have hk2 : IntegrableOn (fun y => kernel n s x (-y)) {y : Space n | ε < ‖y‖} := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg (Space n)).measurableEmbedding).mpr hk1
  calc ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y
      = ((∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y) +
          ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x (-y)) / 2 := by rw [heq]; ring
    _ = (∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y + kernel n s x (-y)) / 2 := by
        rw [← integral_add hk1 hk2]
    _ = ∫ y in {y : Space n | ε < ‖y‖}, (kernel n s x y + kernel n s x (-y)) / 2 := by
        rw [integral_div]
    _ = ∫ y in {y : Space n | ε < ‖y‖}, symKernel n s x y := by
        congr 1; ext y; exact (symKernel_eq_avg n s x y).symm

lemma tendsto_setIntegral_symKernel (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2)
    (x : Space n) (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ y in {y : Space n | ε < ‖y‖}, symKernel n s x y)
      (𝓝[Ioi 0] 0) (𝓝 (∫ y : Space n, symKernel n s x y)) := by
  have hint := symKernel_integrable n hn s hs0 hs2 x hx
  have heq : ∀ ε : ℝ, ∫ y in {y : Space n | ε < ‖y‖}, symKernel n s x y =
      ∫ y : Space n, Set.indicator {y : Space n | ε < ‖y‖} (symKernel n s x) y := by
    intro ε
    rw [integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
  simp_rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖symKernel n s x y‖)
    ?_ ?_ hint.norm ?_
  · filter_upwards with ε
    exact hint.aestronglyMeasurable.indicator (isOpen_lt continuous_const continuous_norm).measurableSet
  · filter_upwards with ε
    filter_upwards with y
    exact norm_indicator_le_norm_self _ _
  · haveI := nontrivial_space n hn
    have hae : ∀ᵐ y : Space n, y ≠ 0 := by
      simp only [ae_iff, not_not]
      exact measure_singleton (0 : Space n)
    filter_upwards [hae] with y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy_pos] with ε hε
    rw [Set.indicator_of_mem (show y ∈ {y : Space n | ε < ‖y‖} from hε.2)]

lemma integral_symKernel_eq_rpow_mul (n : ℕ) (hn : 0 < n) (s : ℝ)
    (x : Space n) (hx : x ≠ 0) :
    ∫ y : Space n, symKernel n s x y =
      ‖x‖ ^ (-s) * ∫ y : Space n, symKernel n s (e0 n hn) y := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_map n (e0 n hn) (‖x‖⁻¹ • x)
    (norm_e0 n hn) (by simp [norm_smul, hx0.ne'])
  have hTx : ‖x‖ • T (e0 n hn) = x := by
    rw [hT, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have h_smul := Measure.integral_comp_smul (volume : Measure (Space n)) (symKernel n s x) ‖x‖
  rw [finrank_space, abs_of_pos (inv_pos.mpr (pow_pos hx0 n))] at h_smul
  have hmp_T : MeasurePreserving T.toHomeomorph.toMeasurableEquiv volume volume :=
    T.measurePreserving
  have h_T := hmp_T.integral_comp' (fun u => symKernel n s x (‖x‖ • u))
  haveI := nontrivial_space n hn
  have hae : ∀ᵐ u : Space n, u ≠ -e0 n hn ∧ u ≠ e0 n hn := by
    rw [ae_iff]
    have hsub : {u : Space n | ¬(u ≠ -e0 n hn ∧ u ≠ e0 n hn)} ⊆ {-e0 n hn, e0 n hn} := by
      intro u hu
      simp only [mem_ofPred_eq, not_and, not_not] at hu
      by_cases h1 : u = -e0 n hn
      · exact Or.inl h1
      · exact Or.inr (hu h1)
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  have h_integrand : (fun u : Space n => symKernel n s x (‖x‖ • T u)) =ᵐ[volume]
      fun u : Space n => ‖x‖ ^ (-((n : ℝ) + s)) * symKernel n s (e0 n hn) u := by
    filter_upwards [hae] with u ⟨hu_neg, hu_pos⟩
    have h1 : ‖x + ‖x‖ • T u‖ = ‖x‖ * ‖e0 n hn + u‖ := by
      rw [show x + ‖x‖ • T u = ‖x‖ • T (e0 n hn + u) by rw [map_add, smul_add, hTx],
        norm_smul, norm_norm, T.norm_map]
    have h2 : ‖x - ‖x‖ • T u‖ = ‖x‖ * ‖e0 n hn - u‖ := by
      rw [show x - ‖x‖ • T u = ‖x‖ • T (e0 n hn - u) by rw [map_sub, smul_sub, hTx],
        norm_smul, norm_norm, T.norm_map]
    have h3 : ‖‖x‖ • T u‖ = ‖x‖ * ‖u‖ := by
      rw [norm_smul, norm_norm, T.norm_map]
    have hp1 : 0 < ‖e0 n hn + u‖ := norm_pos_iff.mpr (fun h => hu_neg (eq_neg_of_add_eq_zero_right h))
    have hp2 : 0 < ‖e0 n hn - u‖ := norm_pos_iff.mpr (fun h => hu_pos (sub_eq_zero.mp h).symm)
    simp only [symKernel, h1, h2, h3, norm_e0 n hn, Real.log_one, mul_zero, zero_sub]
    rw [Real.log_mul hx0.ne' hp1.ne', Real.log_mul hx0.ne' hp2.ne',
      mul_rpow hx0.le (norm_nonneg u), rpow_neg hx0.le]
    ring
  calc ∫ y : Space n, symKernel n s x y
      = ‖x‖ ^ n * ∫ u : Space n, symKernel n s x (‖x‖ • u) := by
        rw [h_smul, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero n hx0.ne')]
    _ = ‖x‖ ^ n * ∫ u : Space n, symKernel n s x (‖x‖ • T u) := by
        congr 1; exact h_T.symm
    _ = ‖x‖ ^ n * ∫ u : Space n, ‖x‖ ^ (-((n : ℝ) + s)) * symKernel n s (e0 n hn) u := by
        congr 1; exact integral_congr_ae h_integrand
    _ = ‖x‖ ^ n * (‖x‖ ^ (-((n : ℝ) + s)) * ∫ u : Space n, symKernel n s (e0 n hn) u) := by
        rw [integral_const_mul]
    _ = ‖x‖ ^ (-s) * ∫ u : Space n, symKernel n s (e0 n hn) u := by
        rw [← mul_assoc, ← rpow_natCast ‖x‖ n, ← rpow_add hx0]
        congr 2; ring

lemma integral_abs_symKernel_eq (n : ℕ) (hn : 0 < n) (s : ℝ)
    (x : Space n) (hx : x ≠ 0) :
    ∫ y : Space n, |symKernel n s x y| =
      ‖x‖ ^ (-s) * ∫ y : Space n, |symKernel n s (e0 n hn) y| := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_map n (e0 n hn) (‖x‖⁻¹ • x)
    (norm_e0 n hn) (by simp [norm_smul, hx0.ne'])
  have hTx : ‖x‖ • T (e0 n hn) = x := by
    rw [hT, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have h_smul := Measure.integral_comp_smul (volume : Measure (Space n)) (fun y => |symKernel n s x y|) ‖x‖
  rw [finrank_space, abs_of_pos (inv_pos.mpr (pow_pos hx0 n))] at h_smul
  have hmp_T : MeasurePreserving T.toHomeomorph.toMeasurableEquiv volume volume :=
    T.measurePreserving
  have h_T := hmp_T.integral_comp' (fun u => |symKernel n s x (‖x‖ • u)|)
  haveI := nontrivial_space n hn
  have hae : ∀ᵐ u : Space n, u ≠ -e0 n hn ∧ u ≠ e0 n hn := by
    rw [ae_iff]
    have hsub : {u : Space n | ¬(u ≠ -e0 n hn ∧ u ≠ e0 n hn)} ⊆ {-e0 n hn, e0 n hn} := by
      intro u hu
      simp only [mem_ofPred_eq, not_and, not_not] at hu
      by_cases h1 : u = -e0 n hn
      · exact Or.inl h1
      · exact Or.inr (hu h1)
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  have h_integrand : (fun u : Space n => symKernel n s x (‖x‖ • T u)) =ᵐ[volume]
      fun u : Space n => ‖x‖ ^ (-((n : ℝ) + s)) * symKernel n s (e0 n hn) u := by
    filter_upwards [hae] with u ⟨hu_neg, hu_pos⟩
    have h1 : ‖x + ‖x‖ • T u‖ = ‖x‖ * ‖e0 n hn + u‖ := by
      rw [show x + ‖x‖ • T u = ‖x‖ • T (e0 n hn + u) by rw [map_add, smul_add, hTx],
        norm_smul, norm_norm, T.norm_map]
    have h2 : ‖x - ‖x‖ • T u‖ = ‖x‖ * ‖e0 n hn - u‖ := by
      rw [show x - ‖x‖ • T u = ‖x‖ • T (e0 n hn - u) by rw [map_sub, smul_sub, hTx],
        norm_smul, norm_norm, T.norm_map]
    have h3 : ‖‖x‖ • T u‖ = ‖x‖ * ‖u‖ := by
      rw [norm_smul, norm_norm, T.norm_map]
    have hp1 : 0 < ‖e0 n hn + u‖ := norm_pos_iff.mpr (fun h => hu_neg (eq_neg_of_add_eq_zero_right h))
    have hp2 : 0 < ‖e0 n hn - u‖ := norm_pos_iff.mpr (fun h => hu_pos (sub_eq_zero.mp h).symm)
    simp only [symKernel, h1, h2, h3, norm_e0 n hn, Real.log_one, mul_zero, zero_sub]
    rw [Real.log_mul hx0.ne' hp1.ne', Real.log_mul hx0.ne' hp2.ne',
      mul_rpow hx0.le (norm_nonneg u), rpow_neg hx0.le]
    ring
  have h_integrand' : (fun u : Space n => |symKernel n s x (‖x‖ • T u)|) =ᵐ[volume]
      fun u : Space n => ‖x‖ ^ (-((n : ℝ) + s)) * |symKernel n s (e0 n hn) u| := by
    filter_upwards [h_integrand] with u hu
    rw [hu, abs_mul, abs_of_nonneg (rpow_nonneg hx0.le _)]
  calc ∫ y : Space n, |symKernel n s x y|
      = ‖x‖ ^ n * ∫ u : Space n, |symKernel n s x (‖x‖ • u)| := by
        rw [h_smul, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero n hx0.ne')]
    _ = ‖x‖ ^ n * ∫ u : Space n, |symKernel n s x (‖x‖ • T u)| := by
        congr 1; exact h_T.symm
    _ = ‖x‖ ^ n * ∫ u : Space n, ‖x‖ ^ (-((n : ℝ) + s)) * |symKernel n s (e0 n hn) u| := by
        congr 1; exact integral_congr_ae h_integrand'
    _ = ‖x‖ ^ n * (‖x‖ ^ (-((n : ℝ) + s)) * ∫ u : Space n, |symKernel n s (e0 n hn) u|) := by
        rw [integral_const_mul]
    _ = ‖x‖ ^ (-s) * ∫ u : Space n, |symKernel n s (e0 n hn) u| := by
        rw [← mul_assoc, ← rpow_natCast ‖x‖ n, ← rpow_add hx0]
        congr 2; ring

-- Part 3: Frullani, Schwinger, and Triple Fubini

lemma abs_exp_neg_mul_sub_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    |Real.exp (-t * a) - Real.exp (-t)| ≤ t * |a - 1| := by
  have hf : ∀ u ∈ uIcc 1 a, HasDerivAt (fun u => Real.exp (-t * u)) (-t * Real.exp (-t * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => -t * u) (-t) u := by
      simpa using (hasDerivAt_id u).const_mul (-t)
    simpa [mul_comm] using h1.exp
  have hbd : ∀ u ∈ uIcc 1 a, ‖-t * Real.exp (-t * u)‖ ≤ t := by
    intro u hu
    have hu0 : 0 ≤ u := by
      rcases hu with ⟨h1, _⟩
      exact le_trans (le_min zero_le_one ha.le) h1
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right ht (Real.exp_le_one_iff.mpr (by nlinarith))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => Real.exp (-t * u))
    (f' := fun u => -t * Real.exp (-t * u)) (s := uIcc 1 a)
    (fun u hu => (hf u hu).hasDerivWithinAt) hbd (convex_uIcc 1 a)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, abs_sub_comm, Real.dist_eq, mul_comm t] using h

lemma frullani_exp_neg_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t * a) - Real.exp (-t)) / t) (Ioi 0) := by
  have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [h_split]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun _ : ℝ => |a - 1|) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine hint.mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_id'.neg.mul continuous_const)).sub
        (Real.continuous_exp.comp continuous_id'.neg)).measurable.div measurable_id').aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
      calc |Real.exp (-t * a) - Real.exp (-t)| ≤ t * |a - 1| :=
            abs_exp_neg_mul_sub_exp_neg_le ha ht.1.le
        _ = |a - 1| * t := mul_comm _ _
  · have h1 : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 1) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < 0) one_pos ha
      simp only [rpow_zero, one_mul, rpow_one] at this
      exact this.mono_set (Ioi_subset_Ioi zero_le_one)
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Ioi 1) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < 0) one_pos one_pos
      simp only [rpow_zero, one_mul, rpow_one] at this
      exact this.mono_set (Ioi_subset_Ioi zero_le_one)
    refine (h1.add h2).mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_id'.neg.mul continuous_const)).sub
        (Real.continuous_exp.comp continuous_id'.neg)).measurable.div measurable_id').aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := lt_trans one_pos ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      calc |Real.exp (-t * a) - Real.exp (-t)|
          ≤ Real.exp (-t * a) + Real.exp (-t) := by
            simpa [abs_of_pos (Real.exp_pos _)] using abs_sub (Real.exp (-t * a)) (Real.exp (-t))
        _ = (Real.exp (-a * t) + Real.exp (-1 * t)) * 1 := by ring_nf
        _ ≤ (Real.exp (-a * t) + Real.exp (-1 * t)) * t := by gcongr

lemma frullani_exp_neg {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t * a) - Real.exp (-t)) / t = -Real.log a := by
  have hint := frullani_exp_neg_integrableOn ha
  have h_fr := Frullani.integral_Ioi_eq (f := fun t : ℝ => Real.exp (-t)) (a := a) (b := 1)
    (L := 1) (R := 0)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    ha one_pos ?_ ?_ ?_
  · simp only [smul_eq_mul, one_mul, sub_zero, mul_one, Real.log_div one_ne_zero ha.ne',
      Real.log_one, zero_sub] at h_fr
    convert h_fr using 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [smul_eq_mul, one_mul, mul_comm a t, neg_mul]
    ring
  · simpa using ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  · refine hint.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, one_mul, mul_comm a t, neg_mul]
    ring

lemma frullani_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), |(Real.exp (-t * a) - Real.exp (-t)) / t| = |Real.log a| := by
  rcases le_or_gt 1 a with ha1 | ha1
  · have hnonpos : ∀ t ∈ Ioi (0 : ℝ), (Real.exp (-t * a) - Real.exp (-t)) / t ≤ 0 := by
      intro t ht
      apply div_nonpos_of_nonpos_of_nonneg _ ht.le
      rw [sub_nonpos, Real.exp_le_exp]
      nlinarith [ht.out]
    have heq : Set.EqOn (fun t => |(Real.exp (-t * a) - Real.exp (-t)) / t|)
        (fun t => -((Real.exp (-t * a) - Real.exp (-t)) / t)) (Ioi 0) :=
      fun t ht => abs_of_nonpos (hnonpos t ht)
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg, frullani_exp_neg ha,
      neg_neg, abs_of_nonneg (Real.log_nonneg ha1)]
  · have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (Real.exp (-t * a) - Real.exp (-t)) / t := by
      intro t ht
      apply div_nonneg _ ht.le
      rw [sub_nonneg, Real.exp_le_exp]
      nlinarith [ht.out]
    have heq : Set.EqOn (fun t => |(Real.exp (-t * a) - Real.exp (-t)) / t|)
        (fun t => (Real.exp (-t * a) - Real.exp (-t)) / t) (Ioi 0) :=
      fun t ht => abs_of_nonneg (hnonneg t ht)
    rw [setIntegral_congr_fun measurableSet_Ioi heq, frullani_exp_neg ha,
      abs_of_neg (Real.log_neg ha ha1)]

lemma abs_exp_sub_exp_neg_le_sinh {u : ℝ} :
    |Real.exp (u / 2) - Real.exp (-u / 2)| ≤ |u| * Real.exp (|u| / 2) := by
  have h1 : ∀ z ∈ uIcc (-u / 2) (u / 2), HasDerivAt Real.exp (Real.exp z) z :=
    fun z _ => Real.hasDerivAt_exp z
  have h2 : ∀ z ∈ uIcc (-u / 2) (u / 2), ‖Real.exp z‖ ≤ Real.exp (|u| / 2) := by
    intro z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z), Real.exp_le_exp]
    rcases hz with ⟨hz1, hz2⟩
    have hmax : max (-u / 2) (u / 2) = |u| / 2 := by
      rcases le_or_gt 0 u with hu | hu
      · simp [abs_of_nonneg hu, max_eq_right (by linarith : -u / 2 ≤ u / 2)]
      · simp [abs_of_neg hu, max_eq_left (by linarith : u / 2 ≤ -u / 2)]
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
    (s := uIcc (-u / 2) (u / 2)) (fun z hz => (h1 z hz).hasDerivWithinAt) h2
    (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
  have hdist : |-u / 2 - u / 2| = |u| := by
    rw [show -u / 2 - u / 2 = -u by ring, abs_neg]
  simpa [Real.norm_eq_abs, abs_sub_comm, hdist, mul_comm] using h

lemma frullani_sym_bound_small {n : ℕ} (hn : 0 < n) {y : Space n} (hy : ‖y‖ ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t) :
    |(Real.exp (-t * ‖e0 n hn + y‖ ^ 2) + Real.exp (-t * ‖e0 n hn - y‖ ^ 2) - 2 * Real.exp (-t)) / t| ≤
      (4 * t + 2) * Real.exp (-t / 4) * ‖y‖ ^ 2 := by
  set e := e0 n hn
  have he : ‖e‖ = 1 := norm_e0 n hn
  set u : ℝ := 2 * t * ⟪e, y⟫_ℝ
  set v : ℝ := t * ‖y‖ ^ 2
  have h1 : t * ‖e + y‖ ^ 2 = t + u + v := by
    rw [norm_add_sq_real e y, he, one_pow]
    simp only [u, v]
    ring
  have h2 : t * ‖e - y‖ ^ 2 = t - u + v := by
    rw [norm_sub_sq_real e y, he, one_pow]
    simp only [u, v]
    ring
  have hid : Real.exp (-t * ‖e + y‖ ^ 2) + Real.exp (-t * ‖e - y‖ ^ 2) - 2 * Real.exp (-t) =
      Real.exp (-t) * (Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 +
        2 * (Real.exp (-v) - 1)) := by
    have ha : Real.exp (-t * ‖e + y‖ ^ 2) = Real.exp (-t) * Real.exp (-v) * Real.exp (-u) := by
      rw [← Real.exp_add, ← Real.exp_add, neg_mul, h1]; congr 1; ring
    have hb : Real.exp (-t * ‖e - y‖ ^ 2) = Real.exp (-t) * Real.exp (-v) * Real.exp u := by
      rw [← Real.exp_add, ← Real.exp_add, neg_mul, h2]; congr 1; ring
    have hc : (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 = Real.exp u + Real.exp (-u) - 2 := by
      have he1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      have he3 : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
        rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
      calc (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2
          = Real.exp (u / 2) * Real.exp (u / 2) - 2 * (Real.exp (u / 2) * Real.exp (-u / 2)) +
              Real.exp (-u / 2) * Real.exp (-u / 2) := by ring
        _ = Real.exp u + Real.exp (-u) - 2 := by rw [he1, he2, he3]; ring
    rw [ha, hb, hc]
    ring
  have hu_le : |u| ≤ 2 * t * ‖y‖ := by
    rw [show u = 2 * t * ⟪e, y⟫_ℝ from rfl, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht]
    have hcs := abs_real_inner_le_norm e y
    rw [he, one_mul] at hcs
    nlinarith
  have hu_sq : u ^ 2 ≤ 4 * t ^ 2 * ‖y‖ ^ 2 := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (2 * t * ‖y‖) ^ 2 := by gcongr
      _ = 4 * t ^ 2 * ‖y‖ ^ 2 := by ring
  have hexp1 : Real.exp (-t - v + |u|) ≤ Real.exp (-t / 4) := by
    rw [Real.exp_le_exp]
    have h_v : t * ‖y‖ ^ 2 - 2 * t * ‖y‖ + t ≥ t / 4 := by
      have : t * ‖y‖ ^ 2 - 2 * t * ‖y‖ + t = t * (1 - ‖y‖) ^ 2 := by ring
      rw [this]
      have hsq : (1 / 4 : ℝ) ≤ (1 - ‖y‖) ^ 2 := by nlinarith
      calc t / 4 = t * (1 / 4) := by ring
        _ ≤ t * (1 - ‖y‖) ^ 2 := by gcongr
    linarith [show v = t * ‖y‖ ^ 2 from rfl]
  have hp1 : Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 ≤
      4 * t ^ 2 * Real.exp (-t / 4) * ‖y‖ ^ 2 := by
    have hsinh := abs_exp_sub_exp_neg_le_sinh (u := u)
    have hsq : (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 ≤ u ^ 2 * Real.exp |u| := by
      calc (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2
          = |Real.exp (u / 2) - Real.exp (-u / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ (|u| * Real.exp (|u| / 2)) ^ 2 := by gcongr
        _ = u ^ 2 * (Real.exp (|u| / 2) * Real.exp (|u| / 2)) := by rw [mul_pow, sq_abs]; ring
        _ = u ^ 2 * Real.exp |u| := by rw [← Real.exp_add]; ring_nf
    calc Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2
        ≤ Real.exp (-t) * Real.exp (-v) * (u ^ 2 * Real.exp |u|) := by gcongr
      _ = u ^ 2 * Real.exp (-t - v + |u|) := by
          rw [← Real.exp_add, mul_comm (u ^ 2), ← mul_assoc, ← Real.exp_add,
            mul_comm _ (u ^ 2), sub_eq_add_neg]
      _ ≤ (4 * t ^ 2 * ‖y‖ ^ 2) * Real.exp (-t / 4) := by gcongr
      _ = 4 * t ^ 2 * Real.exp (-t / 4) * ‖y‖ ^ 2 := by ring
  have hp2 : |Real.exp (-v) - 1| ≤ v := by
    have hv0 : 0 ≤ v := mul_nonneg ht.le (sq_nonneg _)
    have hle1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv0)
    have hle2 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    rw [abs_le]
    constructor <;> linarith
  have hexp_t : Real.exp (-t) ≤ Real.exp (-t / 4) := by
    rw [Real.exp_le_exp]; linarith
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, hid]
  calc |Real.exp (-t) * (Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 +
          2 * (Real.exp (-v) - 1))|
      ≤ Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 +
          2 * Real.exp (-t) * |Real.exp (-v) - 1| := by
        rw [mul_add, ← mul_assoc]
        calc |Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 +
              Real.exp (-t) * (2 * (Real.exp (-v) - 1))|
            ≤ |Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2| +
              |Real.exp (-t) * (2 * (Real.exp (-v) - 1))| := abs_add_le _ _
          _ = Real.exp (-t) * Real.exp (-v) * (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 +
              2 * Real.exp (-t) * |Real.exp (-v) - 1| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
              abs_of_pos two_pos]
            ring
    _ ≤ 4 * t ^ 2 * Real.exp (-t / 4) * ‖y‖ ^ 2 + 2 * Real.exp (-t / 4) * (t * ‖y‖ ^ 2) := by
        gcongr
    _ = (4 * t + 2) * Real.exp (-t / 4) * ‖y‖ ^ 2 * t := by ring

noncomputable def frullaniKernel (n : ℕ) (hn : 0 < n) (s : ℝ) (p : ℝ × Space n) : ℝ :=
  (Real.exp (-p.1 * ‖e0 n hn + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e0 n hn - p.2‖ ^ 2) -
    2 * Real.exp (-p.1)) / (p.1 * ‖p.2‖ ^ ((n : ℝ) + s))

lemma frullaniKernel_integrableOn_t (n : ℕ) (hn : 0 < n) (s : ℝ) (y : Space n)
    (hy_neg : y ≠ -e0 n hn) (hy_pos : y ≠ e0 n hn) :
    IntegrableOn (fun t : ℝ => frullaniKernel n hn s (t, y)) (Ioi 0) := by
  set e := e0 n hn
  have ha1 : 0 < ‖e + y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_neg (eq_neg_of_add_eq_zero_right h)))
  have ha2 : 0 < ‖e - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_pos (sub_eq_zero.mp h).symm))
  have h1 := frullani_exp_neg_integrableOn ha1
  have h2 := frullani_exp_neg_integrableOn ha2
  have h_eq : (fun t : ℝ => frullaniKernel n hn s (t, y)) =
      fun t => ‖y‖ ^ (-((n : ℝ) + s)) *
        ((Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t +
          (Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t) := by
    ext t
    simp only [frullaniKernel, rpow_neg (norm_nonneg y)]
    dsimp only [e]
    ring
  rw [h_eq]
  exact ((h1.add h2).const_mul _)

lemma integrableOn_frullani_space (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (frullaniKernel n hn s)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure (Space n))) := by
  have := nontrivial_space n hn
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  set e := e0 n hn
  have hmeas : AEStronglyMeasurable (frullaniKernel n hn s) (μt.prod volume) := by
    apply Measurable.aestronglyMeasurable
    refine ((Measurable.add ?_ ?_).sub ?_).div ?_
    · exact ((measurable_fst.neg.mul
        ((continuous_norm.comp (continuous_const.add continuous_id')).measurable.comp measurable_snd
          |>.pow_const 2)).exp)
    · exact ((measurable_fst.neg.mul
        ((continuous_norm.comp (continuous_const.sub continuous_id')).measurable.comp measurable_snd
          |>.pow_const 2)).exp)
    · exact measurable_const.mul measurable_fst.neg.exp
    · exact measurable_fst.mul ((continuous_norm.measurable.comp measurable_snd).pow_const _)
  rw [integrable_prod_iff' hmeas]
  have hae : ∀ᵐ y : Space n, y ≠ 0 ∧ y ≠ -e ∧ y ≠ e := by
    rw [ae_iff]
    have hsub : {y : Space n | ¬(y ≠ 0 ∧ y ≠ -e ∧ y ≠ e)} ⊆ ({0, -e, e} : Set (Space n)) := by
      intro y hy
      simp only [mem_ofPred_eq, not_and, not_not, mem_insert_iff, mem_singleton_iff] at hy ⊢
      tauto
    exact measure_mono_null hsub (measure_union_null (measure_singleton _)
      (measure_union_null (measure_singleton _) (measure_singleton _)))
  have h_y_int : ∀ᵐ y : Space n, Integrable (fun t : ℝ => frullaniKernel n hn s (t, y)) μt :=
    hae.mono (fun y ⟨_, hy_neg, hy_pos⟩ => frullaniKernel_integrableOn_t n hn s y hy_neg hy_pos)
  refine ⟨h_y_int, ?_⟩
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space n) (1 / 2)), integrableOn_union]
  constructor
  · have h_t_int : IntegrableOn (fun t : ℝ => (4 * t + 2) * Real.exp (-t / 4)) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ => 4 * (t * Real.exp (-(1 / 4 : ℝ) * t))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < 1) one_pos
          (by norm_num : (0 : ℝ) < 1 / 4) |>.congr_fun
            (fun t _ => by simp only [rpow_one]) measurableSet_Ioi).const_mul 4
      have h2 : IntegrableOn (fun t : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * t)) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < 0) one_pos
          (by norm_num : (0 : ℝ) < 1 / 4) |>.congr_fun
            (fun t _ => by simp only [rpow_zero, one_mul, rpow_one]) measurableSet_Ioi).const_mul 2
      refine (h1.add h2).congr_fun (fun t _ => by dsimp; ring) measurableSet_Ioi
    set C : ℝ := ∫ t in Ioi (0 : ℝ), (4 * t + 2) * Real.exp (-t / 4)
    have hint_small : IntegrableOn (fun y : Space n => C * ‖y‖ ^ (2 - ((n : ℝ) + s)))
        (Metric.ball (0 : Space n) (1 / 2)) :=
      (integrableOn_norm_rpow_ball n hn (by linarith) (by norm_num)).const_mul C
    refine hint_small.mono' ?_ ?_
    · exact ((hmeas.prod_swap.norm.integral_prod_right').mono_measure Measure.restrict_le_self)
    · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with y hy_ball ⟨hy0, hy_neg, hy_pos⟩
      have hy_pos_n : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_le : ‖y‖ ≤ 1 / 2 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hy_ball).le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have h_int_y := (frullaniKernel_integrableOn_t n hn s y hy_neg hy_pos).norm
      have h_rhs_int : IntegrableOn (fun t : ℝ => ((4 * t + 2) * Real.exp (-t / 4)) * ‖y‖ ^ (2 - ((n : ℝ) + s))) (Ioi 0) :=
        h_t_int.mul_const _
      calc ∫ t in Ioi (0 : ℝ), ‖frullaniKernel n hn s (t, y)‖
          ≤ ∫ t in Ioi (0 : ℝ), ((4 * t + 2) * Real.exp (-t / 4)) * ‖y‖ ^ (2 - ((n : ℝ) + s)) := by
            refine setIntegral_mono_on h_int_y h_rhs_int measurableSet_Ioi (fun t ht => ?_)
            have hbd := frullani_sym_bound_small hn hy_le ht
            rw [Real.norm_eq_abs]
            have heq_f : frullaniKernel n hn s (t, y) =
                ((Real.exp (-t * ‖e + y‖ ^ 2) + Real.exp (-t * ‖e - y‖ ^ 2) - 2 * Real.exp (-t)) / t) *
                  ‖y‖ ^ (-((n : ℝ) + s)) := by
              simp only [frullaniKernel, rpow_neg (norm_nonneg y)]
              ring
            rw [heq_f, abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg y) _)]
            calc |(Real.exp (-t * ‖e + y‖ ^ 2) + Real.exp (-t * ‖e - y‖ ^ 2) - 2 * Real.exp (-t)) / t| *
                    ‖y‖ ^ (-((n : ℝ) + s))
                ≤ ((4 * t + 2) * Real.exp (-t / 4) * ‖y‖ ^ 2) * ‖y‖ ^ (-((n : ℝ) + s)) := by gcongr
              _ = (4 * t + 2) * Real.exp (-t / 4) * ‖y‖ ^ (2 - ((n : ℝ) + s)) := by
                  rw [mul_assoc, ← rpow_two ‖y‖, ← rpow_add hy_pos_n, sub_eq_add_neg]
        _ = C * ‖y‖ ^ (2 - ((n : ℝ) + s)) := integral_mul_const _ _
  · have hsub : (Metric.ball (0 : Space n) (1 / 2))ᶜ ⊆ {y : Space n | 1 / 3 < ‖y‖} := by
      intro y hy
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
      simp only [mem_ofPred_eq]
      linarith
    have hk1 : IntegrableOn (fun y : Space n => |Real.log ‖e + y‖| * ‖y‖ ^ (-((n : ℝ) + s)))
        {y : Space n | 1 / 3 < ‖y‖} :=
      integrableOn_abs_log_add_div_norm_rpow n hn s hs0 e (1 / 3) (by norm_num)
    have hk2 : IntegrableOn (fun y : Space n => |Real.log ‖e - y‖| * ‖y‖ ^ (-((n : ℝ) + s)))
        {y : Space n | 1 / 3 < ‖y‖} := by
      have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
      have hpre : (fun y : Space n => -y) ⁻¹' {y : Space n | 1 / 3 < ‖y‖} =
          {y : Space n | 1 / 3 < ‖y‖} := by
        ext y; simp [norm_neg]
      have h1 : IntegrableOn (fun y : Space n => |Real.log ‖e + (-y)‖| * ‖-y‖ ^ (-((n : ℝ) + s)))
          {y : Space n | 1 / 3 < ‖y‖} := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (Homeomorph.neg (Space n)).measurableEmbedding).mpr hk1
      refine h1.congr_fun (fun y _ => ?_) (isOpen_lt continuous_const continuous_norm).measurableSet
      simp [sub_eq_add_neg, norm_neg]
    have h_dom : IntegrableOn (fun y : Space n =>
        4 * (|Real.log ‖e + y‖| * ‖y‖ ^ (-((n : ℝ) + s)) + |Real.log ‖e - y‖| * ‖y‖ ^ (-((n : ℝ) + s))))
        (Metric.ball (0 : Space n) (1 / 2))ᶜ :=
      IntegrableOn.mono_set ((hk1.add hk2).const_mul 4) hsub
    refine h_dom.mono' ?_ ?_
    · exact ((hmeas.prod_swap.norm.integral_prod_right').mono_measure Measure.restrict_le_self)
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hae] with y hy_c ⟨hy0, hy_neg, hy_pos⟩
      have hy_pos_n : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have ha1 : 0 < ‖e + y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_neg (eq_neg_of_add_eq_zero_right h)))
      have ha2 : 0 < ‖e - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_pos (sub_eq_zero.mp h).symm))
      have h_int_y := (frullaniKernel_integrableOn_t n hn s y hy_neg hy_pos).norm
      have h_dom_t : IntegrableOn (fun t : ℝ => ‖y‖ ^ (-((n : ℝ) + s)) *
          (|(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t| +
            |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t|)) (Ioi 0) :=
        ((frullani_exp_neg_integrableOn ha1).norm.add (frullani_exp_neg_integrableOn ha2).norm).const_mul _
      calc ∫ t in Ioi (0 : ℝ), ‖frullaniKernel n hn s (t, y)‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖y‖ ^ (-((n : ℝ) + s)) *
              (|(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t| +
                |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t|) := by
            refine setIntegral_mono_on h_int_y h_dom_t measurableSet_Ioi (fun t _ => ?_)
            rw [Real.norm_eq_abs]
            have heq : frullaniKernel n hn s (t, y) = ‖y‖ ^ (-((n : ℝ) + s)) *
                ((Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t +
                  (Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t) := by
              simp only [frullaniKernel, rpow_neg (norm_nonneg y)]
              ring
            rw [heq, abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg y) _)]
            gcongr
            exact abs_add_le _ _
        _ = ‖y‖ ^ (-((n : ℝ) + s)) *
              ((∫ t in Ioi (0 : ℝ), |(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t|) +
                ∫ t in Ioi (0 : ℝ), |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t|) := by
            have hi1 : IntegrableOn (fun t : ℝ => |(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t|) (Ioi 0) :=
              (frullani_exp_neg_integrableOn ha1).norm
            have hi2 : IntegrableOn (fun t : ℝ => |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t|) (Ioi 0) :=
              (frullani_exp_neg_integrableOn ha2).norm
            have hi12 : ∫ t in Ioi (0 : ℝ),
                |(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t| +
                  |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t| =
                (∫ t in Ioi (0 : ℝ), |(Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t|) +
                  ∫ t in Ioi (0 : ℝ), |(Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t| :=
              integral_add hi1 hi2
            rw [integral_const_mul, hi12]
        _ = ‖y‖ ^ (-((n : ℝ) + s)) * (|Real.log (‖e + y‖ ^ 2)| + |Real.log (‖e - y‖ ^ 2)|) := by
            rw [frullani_exp_neg_abs ha1, frullani_exp_neg_abs ha2]
        _ = 2 * (|Real.log ‖e + y‖| * ‖y‖ ^ (-((n : ℝ) + s)) +
              |Real.log ‖e - y‖| * ‖y‖ ^ (-((n : ℝ) + s))) := by
            rw [Real.log_pow, Real.log_pow]; push_cast
            rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
        _ ≤ 4 * (|Real.log ‖e + y‖| * ‖y‖ ^ (-((n : ℝ) + s)) +
              |Real.log ‖e - y‖| * ‖y‖ ^ (-((n : ℝ) + s))) := by
            have : 0 ≤ |Real.log ‖e + y‖| * ‖y‖ ^ (-((n : ℝ) + s)) +
                |Real.log ‖e - y‖| * ‖y‖ ^ (-((n : ℝ) + s)) := by positivity
            linarith

noncomputable def schwingerKernel (n : ℕ) (hn : 0 < n) (s : ℝ) (t u : ℝ) (y : Space n) : ℝ :=
  (u ^ (((n : ℝ) + s) / 2 - 1) / t) *
    (Real.exp (-t * ‖e0 n hn + y‖ ^ 2) + Real.exp (-t * ‖e0 n hn - y‖ ^ 2) - 2 * Real.exp (-t)) *
    Real.exp (-u * ‖y‖ ^ 2)

noncomputable def tuKernel (n : ℕ) (s t u : ℝ) : ℝ :=
  (u ^ (((n : ℝ) + s) / 2 - 1) / t) *
    (Real.exp (-t * u / (t + u)) * (t + u) ^ (-(n : ℝ) / 2) - Real.exp (-t) * u ^ (-(n : ℝ) / 2))

lemma integral_symKernel_e0_eq_2d (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (fun p : ℝ × ℝ => tuKernel n s p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi 0))) ∧
    (∫ y : Space n, symKernel n s (e0 n hn) y) =
      (Real.pi ^ ((n : ℝ) / 2) / (2 * Real.Gamma (((n : ℝ) + s) / 2))) *
        ∫ p : ℝ × ℝ, tuKernel n s p.1 p.2
          ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
  have := nontrivial_space n hn
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  set e := e0 n hn
  have hα : 0 < ((n : ℝ) + s) / 2 := by positivity
  have hΓ_pos : 0 < Real.Gamma (((n : ℝ) + s) / 2) := Real.Gamma_pos_of_pos hα
  have hfr := integrableOn_frullani_space n hn s hs0 hs2
  have hae_y : ∀ᵐ y : Space n, y ≠ 0 ∧ y ≠ -e ∧ y ≠ e := by
    rw [ae_iff]
    have hsub : {y : Space n | ¬(y ≠ 0 ∧ y ≠ -e ∧ y ≠ e)} ⊆ ({0, -e, e} : Set (Space n)) := by
      intro y hy
      simp only [mem_ofPred_eq, not_and, not_not, mem_insert_iff, mem_singleton_iff] at hy ⊢
      tauto
    exact measure_mono_null hsub (measure_union_null (measure_singleton _)
      (measure_union_null (measure_singleton _) (measure_singleton _)))
  have hsym_eq : (fun y : Space n => symKernel n s e y) =ᵐ[volume]
      fun y => (1 / 4 : ℝ) * ∫ t : ℝ, frullaniKernel n hn s (t, y) ∂μt := by
    filter_upwards [hae_y] with y ⟨hy0, hy_neg, hy_pos⟩
    have ha1 : 0 < ‖e + y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_neg (eq_neg_of_add_eq_zero_right h)))
    have ha2 : 0 < ‖e - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h => hy_pos (sub_eq_zero.mp h).symm))
    have h_eq : (fun t : ℝ => frullaniKernel n hn s (t, y)) =
        fun t => ‖y‖ ^ (-((n : ℝ) + s)) *
          ((Real.exp (-t * ‖e + y‖ ^ 2) - Real.exp (-t)) / t +
            (Real.exp (-t * ‖e - y‖ ^ 2) - Real.exp (-t)) / t) := by
      ext t; simp only [frullaniKernel, rpow_neg (norm_nonneg y)]; ring
    rw [h_eq, integral_const_mul, integral_add (frullani_exp_neg_integrableOn ha1)
      (frullani_exp_neg_integrableOn ha2), frullani_exp_neg ha1, frullani_exp_neg ha2]
    have hp1 : 0 < ‖e + y‖ := norm_pos_iff.mpr (fun h => hy_neg (eq_neg_of_add_eq_zero_right h))
    have hp2 : 0 < ‖e - y‖ := norm_pos_iff.mpr (fun h => hy_pos (sub_eq_zero.mp h).symm)
    rw [Real.log_pow, Real.log_pow]; push_cast
    have he : ‖e‖ = 1 := norm_e0 n hn
    simp only [symKernel, he, Real.log_one, mul_zero, zero_sub,
      rpow_neg (norm_nonneg y)]
    ring
  have h_step1 : ∫ y : Space n, symKernel n s e y =
      (1 / 4 : ℝ) * ∫ p : ℝ × Space n, frullaniKernel n hn s p ∂(μt.prod volume) := by
    rw [integral_congr_ae hsym_eq, integral_const_mul, integral_prod_symm _ hfr]
  let F : (ℝ × Space n) × ℝ → ℝ := fun z => schwingerKernel n hn s z.1.1 z.2 z.1.2
  have hF_meas : AEStronglyMeasurable F ((μt.prod volume).prod μt) := by
    apply Measurable.aestronglyMeasurable
    refine ((measurable_snd.pow_const _ |>.div measurable_fst.fst).mul ?_).mul ?_
    · refine ((Measurable.add ?_ ?_).sub ?_)
      · exact ((measurable_fst.fst.neg.mul
          ((continuous_norm.comp (continuous_const.add continuous_id')).measurable.comp
            measurable_fst.snd |>.pow_const 2)).exp)
      · exact ((measurable_fst.fst.neg.mul
          ((continuous_norm.comp (continuous_const.sub continuous_id')).measurable.comp
            measurable_fst.snd |>.pow_const 2)).exp)
      · exact measurable_const.mul measurable_fst.fst.neg.exp
    · exact (measurable_snd.neg.mul
        ((continuous_norm.measurable.comp measurable_fst.snd).pow_const 2)).exp
  have hae_ty : ∀ᵐ p : ℝ × Space n ∂(μt.prod volume), 0 < p.1 ∧ p.2 ≠ 0 := by
    have h1 : ∀ᵐ t : ℝ ∂μt, 0 < t := ae_restrict_mem measurableSet_Ioi
    have h2 : ∀ᵐ y : Space n, y ≠ 0 := by
      simp only [ae_iff, not_not]; exact measure_singleton (0 : Space n)
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae h2)
  have hF_u_int : ∀ᵐ p : ℝ × Space n ∂(μt.prod volume), Integrable (fun u : ℝ => F (p, u)) μt := by
    filter_upwards [hae_ty] with p ⟨ht, hy0⟩
    have hc : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    have h_int := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < ((n : ℝ) + s) / 2 - 1)
      one_pos hc
    simp only [rpow_one] at h_int
    have h_eq : (fun u : ℝ => F (p, u)) = fun u =>
        ((Real.exp (-p.1 * ‖e + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e - p.2‖ ^ 2) - 2 * Real.exp (-p.1)) / p.1) *
          (u ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖p.2‖ ^ 2 * u)) := by
      ext u; simp only [F, schwingerKernel]; dsimp only [e]; ring
    rw [h_eq]
    exact h_int.const_mul _
  have hF_u_val : ∀ᵐ p : ℝ × Space n ∂(μt.prod volume),
      ∫ u : ℝ, F (p, u) ∂μt = Real.Gamma (((n : ℝ) + s) / 2) * frullaniKernel n hn s p := by
    filter_upwards [hae_ty] with p ⟨ht, hy0⟩
    have hy_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hy0
    have hc : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos hy_pos
    have h_eq : (fun u : ℝ => F (p, u)) = fun u =>
        ((Real.exp (-p.1 * ‖e + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e - p.2‖ ^ 2) - 2 * Real.exp (-p.1)) / p.1) *
          (u ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖p.2‖ ^ 2 * u)) := by
      ext u; simp only [F, schwingerKernel]; dsimp only [e]; ring
    rw [h_eq, integral_const_mul, gamma_schwinger hα hc]
    have hrpow : (‖p.2‖ ^ 2) ^ (-(((n : ℝ) + s) / 2)) = ‖p.2‖ ^ (-((n : ℝ) + s)) := by
      rw [← rpow_natCast ‖p.2‖ 2, ← rpow_mul hy_pos.le]
      congr 1; ring
    rw [hrpow, rpow_neg hy_pos.le]
    simp only [frullaniKernel]
    dsimp only [e]
    ring
  have hF_norm_u : ∀ᵐ p : ℝ × Space n ∂(μt.prod volume),
      ∫ u : ℝ, ‖F (p, u)‖ ∂μt = Real.Gamma (((n : ℝ) + s) / 2) * ‖frullaniKernel n hn s p‖ := by
    filter_upwards [hae_ty] with p ⟨ht, hy0⟩
    have hy_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hy0
    have hc : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos hy_pos
    have h_eq : (fun u : ℝ => ‖F (p, u)‖) =ᵐ[μt] fun u =>
        ‖(Real.exp (-p.1 * ‖e + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e - p.2‖ ^ 2) - 2 * Real.exp (-p.1)) / p.1‖ *
          (u ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖p.2‖ ^ 2 * u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_nonneg : 0 ≤ u ^ (((n : ℝ) + s) / 2 - 1) := rpow_nonneg hu.out.le _
      have hexp_pos : 0 < Real.exp (-‖p.2‖ ^ 2 * u) := Real.exp_pos _
      simp only [F, schwingerKernel, Real.norm_eq_abs]
      have h1 : (u ^ (((n : ℝ) + s) / 2 - 1) / p.1) *
          (Real.exp (-p.1 * ‖e0 n hn + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e0 n hn - p.2‖ ^ 2) - 2 * Real.exp (-p.1)) *
          Real.exp (-u * ‖p.2‖ ^ 2) =
          ((Real.exp (-p.1 * ‖e + p.2‖ ^ 2) + Real.exp (-p.1 * ‖e - p.2‖ ^ 2) - 2 * Real.exp (-p.1)) / p.1) *
            (u ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖p.2‖ ^ 2 * u)) := by
        dsimp only [e]; ring
      rw [h1, abs_mul, abs_of_nonneg (mul_nonneg hu_nonneg hexp_pos.le)]
    rw [integral_congr_ae h_eq, integral_const_mul, gamma_schwinger hα hc]
    have hrpow : (‖p.2‖ ^ 2) ^ (-(((n : ℝ) + s) / 2)) = ‖p.2‖ ^ (-((n : ℝ) + s)) := by
      rw [← rpow_natCast ‖p.2‖ 2, ← rpow_mul hy_pos.le]; congr 1; ring
    rw [hrpow, rpow_neg hy_pos.le]
    simp only [frullaniKernel, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht,
      abs_of_nonneg (rpow_nonneg hy_pos.le _)]
    dsimp only [e]
    ring
  have hF_int : Integrable F ((μt.prod volume).prod μt) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨hF_u_int, ?_⟩
    exact (hfr.norm.const_mul (Real.Gamma (((n : ℝ) + s) / 2))).congr
      (hF_norm_u.mono (fun _ h => h.symm))
  let G : (ℝ × ℝ) × Space n → ℝ := fun z => schwingerKernel n hn s z.1.1 z.1.2 z.2
  have hmp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Space n ≃ᵐ ℝ × ℝ × Space n)
      ((μt.prod μt).prod volume) (μt.prod (μt.prod volume)) :=
    measurePreserving_prodAssoc μt μt volume
  have hmp_assoc2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × Space n) × ℝ ≃ᵐ ℝ × Space n × ℝ)
      ((μt.prod volume).prod μt) (μt.prod (volume.prod μt)) :=
    measurePreserving_prodAssoc μt volume μt
  let E_equiv : (ℝ × ℝ) × Space n ≃ᵐ (ℝ × Space n) × ℝ :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm) |>.trans
        MeasurableEquiv.prodAssoc.symm)
  have hmp_swap : MeasurePreserving (Prod.swap : ℝ × Space n → Space n × ℝ)
      (μt.prod volume) (volume.prod μt) :=
    Measure.measurePreserving_swap
  have hmp_E : MeasurePreserving E_equiv ((μt.prod μt).prod volume) ((μt.prod volume).prod μt) := by
    refine ⟨E_equiv.measurable, ?_⟩
    have h_mid : MeasurePreserving (Prod.map id (Prod.swap : ℝ × Space n → Space n × ℝ))
        (μt.prod (μt.prod volume)) (μt.prod (volume.prod μt)) :=
      (MeasurePreserving.id μt).prod hmp_swap
    rw [← hmp_assoc2.symm.map_eq, ← h_mid.map_eq, ← hmp_assoc.map_eq,
      Measure.map_map hmp_assoc2.symm.measurable h_mid.measurable,
      Measure.map_map (hmp_assoc2.symm.measurable.comp h_mid.measurable) hmp_assoc.measurable]
    congr 1
  have hG_eq : G = F ∘ E_equiv := by
    ext ⟨⟨t, u⟩, y⟩
    rfl
  have hG_int : Integrable G ((μt.prod μt).prod volume) := by
    rw [hG_eq]
    exact (hmp_E.integrable_comp_emb E_equiv.measurableEmbedding).mpr hF_int
  have h_integral_eq : ∫ p : ℝ × Space n, frullaniKernel n hn s p ∂(μt.prod volume) =
      (Real.Gamma (((n : ℝ) + s) / 2))⁻¹ *
        ∫ p : ℝ × ℝ, (∫ y : Space n, schwingerKernel n hn s p.1 p.2 y) ∂(μt.prod μt) := by
    have h1 : Real.Gamma (((n : ℝ) + s) / 2) * ∫ p : ℝ × Space n, frullaniKernel n hn s p ∂(μt.prod volume) =
        ∫ z : (ℝ × Space n) × ℝ, F z ∂((μt.prod volume).prod μt) := by
      rw [← integral_const_mul, integral_congr_ae (hF_u_val.mono (fun _ h => h.symm)), ← integral_prod F hF_int]
    have h2 : ∫ z : (ℝ × Space n) × ℝ, F z ∂((μt.prod volume).prod μt) =
        ∫ z : (ℝ × ℝ) × Space n, G z ∂((μt.prod μt).prod volume) := by
      rw [hG_eq]
      exact (hmp_E.integral_comp' F).symm
    have h3 : ∫ z : (ℝ × ℝ) × Space n, G z ∂((μt.prod μt).prod volume) =
        ∫ p : ℝ × ℝ, (∫ y : Space n, schwingerKernel n hn s p.1 p.2 y) ∂(μt.prod μt) :=
      integral_prod G hG_int
    rw [← h3, ← h2, ← h1, inv_mul_cancel_left₀ hΓ_pos.ne']
  have h_y_eval : (fun p : ℝ × ℝ => ∫ y : Space n, schwingerKernel n hn s p.1 p.2 y) =ᵐ[μt.prod μt]
      fun p : ℝ × ℝ => (2 * Real.pi ^ ((n : ℝ) / 2)) * tuKernel n s p.1 p.2 := by
    have hae_tu : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), 0 < p.1 ∧ 0 < p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hae_tu] with ⟨t, u⟩ ⟨ht, hu⟩
    have htu : 0 < t + u := add_pos ht hu
    have he : ‖e‖ = 1 := norm_e0 n hn
    have hc1 : ∀ y : Space n, -t * ‖e + y‖ ^ 2 + (-u * ‖y‖ ^ 2) =
        (-(t + u) * ‖y + (t / (t + u)) • e‖ ^ 2) + (-t * u / (t + u)) := by
      intro y
      rw [norm_add_sq_real e y, norm_add_sq_real y ((t / (t + u)) • e), norm_smul,
        real_inner_smul_right, real_inner_comm y e, he, one_pow,
        Real.norm_of_nonneg (div_pos ht htu).le]
      field_simp
      ring
    have hc2 : ∀ y : Space n, -t * ‖e - y‖ ^ 2 + (-u * ‖y‖ ^ 2) =
        (-(t + u) * ‖y - (t / (t + u)) • e‖ ^ 2) + (-t * u / (t + u)) := by
      intro y
      rw [norm_sub_sq_real e y, norm_sub_sq_real y ((t / (t + u)) • e), norm_smul,
        real_inner_smul_right, real_inner_comm y e, he, one_pow,
        Real.norm_of_nonneg (div_pos ht htu).le]
      field_simp
      ring
    have hg1 : ∫ y : Space n, Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2) =
        Real.exp (-t * u / (t + u)) * (Real.pi / (t + u)) ^ ((n : ℝ) / 2) := by
      have heq : (fun y : Space n => Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) =
          fun y => Real.exp (-t * u / (t + u)) * Real.exp (-(t + u) * ‖y + (t / (t + u)) • e‖ ^ 2) := by
        ext y; rw [← Real.exp_add, ← Real.exp_add, hc1 y, add_comm]
      have h_tr : ∫ a : Space n, Real.exp (-(t + u) * ‖a + (t / (t + u)) • e‖ ^ 2) =
          ∫ a : Space n, Real.exp (-(t + u) * ‖a‖ ^ 2) :=
        integral_add_right_eq_self (fun z : Space n => Real.exp (-(t + u) * ‖z‖ ^ 2))
          ((t / (t + u)) • e)
      rw [heq, integral_const_mul, h_tr, gaussian_integral_space n htu]
    have hg2 : ∫ y : Space n, Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2) =
        Real.exp (-t * u / (t + u)) * (Real.pi / (t + u)) ^ ((n : ℝ) / 2) := by
      have heq : (fun y : Space n => Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) =
          fun y => Real.exp (-t * u / (t + u)) * Real.exp (-(t + u) * ‖y + -((t / (t + u)) • e)‖ ^ 2) := by
        ext y; rw [← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg, hc2 y, add_comm]
      have h_tr : ∫ a : Space n, Real.exp (-(t + u) * ‖a + -((t / (t + u)) • e)‖ ^ 2) =
          ∫ a : Space n, Real.exp (-(t + u) * ‖a‖ ^ 2) :=
        integral_add_right_eq_self (fun z : Space n => Real.exp (-(t + u) * ‖z‖ ^ 2))
          (-((t / (t + u)) • e))
      rw [heq, integral_const_mul, h_tr, gaussian_integral_space n htu]
    have hg3 : ∫ y : Space n, 2 * Real.exp (-t) * Real.exp (-u * ‖y‖ ^ 2) =
        2 * Real.exp (-t) * (Real.pi / u) ^ ((n : ℝ) / 2) := by
      rw [integral_const_mul, gaussian_integral_space n hu]
    have hint_g1 : Integrable (fun y : Space n => Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) := by
      have heq : (fun y : Space n => Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) =
          fun y => Real.exp (-t * u / (t + u)) * Real.exp (-(t + u) * ‖y + (t / (t + u)) • e‖ ^ 2) := by
        ext y; rw [← Real.exp_add, ← Real.exp_add, hc1 y, add_comm]
      rw [heq]
      refine Integrable.const_mul ?_ _
      have h1 : (fun y : Space n => Real.exp (-(t + u) * ‖y‖ ^ 2)) =
          (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(t + u) * (f i) ^ 2)) ∘ (@WithLp.ofLp 2 (Fin n → ℝ)) := by
        ext y
        simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          Finset.mul_sum, ← Real.exp_sum]
      have hint0 : Integrable (fun y : Space n => Real.exp (-(t + u) * ‖y‖ ^ 2)) := by
        rw [h1, (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding]
        exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq htu)
      exact (measurePreserving_add_right volume ((t / (t + u)) • e)).integrable_comp_emb
        (Homeomorph.addRight ((t / (t + u)) • e)).measurableEmbedding |>.mpr hint0
    have hint_g2 : Integrable (fun y : Space n => Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) := by
      have heq : (fun y : Space n => Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)) =
          fun y => Real.exp (-t * u / (t + u)) * Real.exp (-(t + u) * ‖y + -((t / (t + u)) • e)‖ ^ 2) := by
        ext y; rw [← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg, hc2 y, add_comm]
      rw [heq]
      refine Integrable.const_mul ?_ _
      have h1 : (fun y : Space n => Real.exp (-(t + u) * ‖y‖ ^ 2)) =
          (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(t + u) * (f i) ^ 2)) ∘ (@WithLp.ofLp 2 (Fin n → ℝ)) := by
        ext y
        simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          Finset.mul_sum, ← Real.exp_sum]
      have hint0 : Integrable (fun y : Space n => Real.exp (-(t + u) * ‖y‖ ^ 2)) := by
        rw [h1, (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding]
        exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq htu)
      exact (measurePreserving_add_right volume (-((t / (t + u)) • e))).integrable_comp_emb
        (Homeomorph.addRight (-((t / (t + u)) • e))).measurableEmbedding |>.mpr hint0
    have hint_g3 : Integrable (fun y : Space n => 2 * Real.exp (-t) * Real.exp (-u * ‖y‖ ^ 2)) := by
      refine Integrable.const_mul ?_ _
      have h1 : (fun y : Space n => Real.exp (-u * ‖y‖ ^ 2)) =
          (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-u * (f i) ^ 2)) ∘ (@WithLp.ofLp 2 (Fin n → ℝ)) := by
        ext y
        simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          Finset.mul_sum, ← Real.exp_sum]
      rw [h1, (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding]
      exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hu)
    have hsplit_s : (fun y : Space n => schwingerKernel n hn s t u y) = fun y =>
        (u ^ (((n : ℝ) + s) / 2 - 1) / t) *
          (Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2) +
            Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2) -
            2 * Real.exp (-t) * Real.exp (-u * ‖y‖ ^ 2)) := by
      ext y; simp only [schwingerKernel]; ring
    rw [hsplit_s, integral_const_mul]
    let g1 : Space n → ℝ := fun y => Real.exp (-t * ‖e + y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)
    let g2 : Space n → ℝ := fun y => Real.exp (-t * ‖e - y‖ ^ 2) * Real.exp (-u * ‖y‖ ^ 2)
    let g3 : Space n → ℝ := fun y => 2 * Real.exp (-t) * Real.exp (-u * ‖y‖ ^ 2)
    change (u ^ (((n : ℝ) + s) / 2 - 1) / t) * ∫ y : Space n, (g1 y + g2 y - g3 y) =
      (2 * Real.pi ^ ((n : ℝ) / 2)) * tuKernel n s t u
    have h12 : Integrable (fun y : Space n => g1 y + g2 y) := hint_g1.add hint_g2
    have h_int_sub : ∫ y : Space n, g1 y + g2 y - g3 y =
        (∫ y : Space n, g1 y + g2 y) - ∫ y : Space n, g3 y :=
      integral_sub h12 hint_g3
    have h_int_add : ∫ y : Space n, g1 y + g2 y = (∫ y : Space n, g1 y) + ∫ y : Space n, g2 y :=
      integral_add hint_g1 hint_g2
    rw [h_int_sub, h_int_add, hg1, hg2, hg3]
    rw [div_rpow Real.pi_pos.le htu.le, div_rpow Real.pi_pos.le hu.le,
      div_eq_mul_inv (Real.pi ^ ((n : ℝ) / 2)), div_eq_mul_inv (Real.pi ^ ((n : ℝ) / 2)),
      ← rpow_neg htu.le, ← rpow_neg hu.le]
    simp_rw [← neg_div]
    simp only [tuKernel]
    ring
  have h_tu_int : Integrable (fun p : ℝ × ℝ => tuKernel n s p.1 p.2) (μt.prod μt) := by
    have h_int_p := hG_int.integral_prod_left
    have h_int_p' : Integrable (fun p : ℝ × ℝ => (2 * Real.pi ^ ((n : ℝ) / 2)) * tuKernel n s p.1 p.2) (μt.prod μt) :=
      h_int_p.congr h_y_eval
    have hne : 2 * Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have h2 := h_int_p'.const_mul (2 * Real.pi ^ ((n : ℝ) / 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using h2
  refine ⟨h_tu_int, ?_⟩
  rw [h_step1, h_integral_eq, integral_congr_ae h_y_eval, integral_const_mul]
  ring

-- Part 4: Evaluating the 2D (t, u) integral

lemma abs_ratio_rpow_sub_one_le {r w : ℝ} (hw : 1 ≤ w) :
    |(w / (1 + w)) ^ r - 1| ≤ |r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1 * (1 / w) := by
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < 1 + w := by linarith
  set u : ℝ := w / (1 + w)
  have hu_ge : (1 / 2 : ℝ) ≤ u := by
    rw [show u = w / (1 + w) from rfl, le_div_iff₀ hw1]
    linarith
  have hu_le : u ≤ 1 := by
    rw [show u = w / (1 + w) from rfl, div_le_one hw1]
    linarith
  have h1 : ∀ z ∈ uIcc u 1, HasDerivAt (fun x : ℝ => x ^ r) (r * z ^ (r - 1)) z := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) (le_trans (le_min hu_ge (by norm_num)) hz.1)
    exact (hasDerivAt_id z).rpow_const (Or.inl hz_pos.ne') |> fun h => by simpa using h
  have h2 : ∀ z ∈ uIcc u 1, ‖r * z ^ (r - 1)‖ ≤ |r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1 := by
    intro z hz
    have hz_ge : (1 / 2 : ℝ) ≤ z := le_trans (le_min hu_ge (by norm_num)) hz.1
    have hz_le : z ≤ 1 := le_trans hz.2 (max_le hu_le le_rfl)
    have hz_pos : 0 < z := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hz_pos.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    rcases le_or_gt (r - 1) 0 with hr1 | hr1
    · exact le_trans (rpow_le_rpow_of_nonpos (by norm_num) hz_ge hr1) (le_max_left _ _)
    · exact le_trans (rpow_le_one hz_pos.le hz_le hr1.le) (le_max_right _ _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => x ^ r)
    (f' := fun x => r * x ^ (r - 1)) (s := uIcc u 1)
    (fun z hz => (h1 z hz).hasDerivWithinAt) h2 (convex_uIcc u 1) left_mem_uIcc right_mem_uIcc
  simp only [one_rpow, Real.norm_eq_abs] at h
  have hdist : |u - 1| ≤ 1 / w := by
    have : u - 1 = -(1 / (1 + w)) := by simp only [u]; field_simp; ring
    rw [this, abs_neg, abs_of_pos (one_div_pos.mpr hw1)]
    exact one_div_le_one_div_of_le hw0 (by linarith)
  calc |u ^ r - 1| ≤ (|r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1) * |u - 1| := by
        simpa [abs_sub_comm, mul_comm] using h
    _ ≤ (|r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1) * (1 / w) := by gcongr

lemma integrableOn_rpow_mul_ratio_sub_one {p r : ℝ} (hp0 : -1 < p) (hp1 : p < 0)
    (hpr : -1 < p + r) :
    IntegrableOn (fun w : ℝ => w ^ p * ((w / (1 + w)) ^ r - 1)) (Ioi 0) := by
  have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [h_split]
  refine IntegrableOn.union ?_ ?_
  · have h_meas : AEStronglyMeasurable (fun w : ℝ => w ^ p * ((w / (1 + w)) ^ r - 1))
        (volume.restrict (Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (continuousOn_id.rpow_const (fun w hw => Or.inl hw.1.ne')).mul ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine (continuousOn_id.div (continuousOn_const.add continuousOn_id)
        (fun w hw => by dsimp; linarith [hw.1])).rpow_const ?_
      intro w hw
      exact Or.inl (div_pos hw.1 (by dsimp; linarith [hw.1])).ne'
    have h_int1 : IntegrableOn (fun w : ℝ => w ^ p) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hp0
    have h_int2 : IntegrableOn (fun w : ℝ => (2 : ℝ) ^ (-r) * w ^ (p + r)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' hpr).const_mul _
    refine (h_int1.add h_int2).mono' h_meas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun w hw => ?_)
    have hw0 : 0 < w := hw.1
    have hw1 : w ≤ 1 := hw.2
    have h1w : 0 < 1 + w := by linarith
    have hu_pos : 0 < w / (1 + w) := div_pos hw0 h1w
    have hu_le : w / (1 + w) ≤ 1 := (div_le_one h1w).mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hw0.le _)]
    rcases le_or_gt 0 r with hr | hr
    · have hu_r0 : 0 ≤ (w / (1 + w)) ^ r := rpow_nonneg hu_pos.le _
      have hu_r1 : (w / (1 + w)) ^ r ≤ 1 := rpow_le_one hu_pos.le hu_le hr
      have habs : |(w / (1 + w)) ^ r - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc w ^ p * |(w / (1 + w)) ^ r - 1| ≤ w ^ p * 1 := by gcongr
        _ ≤ w ^ p + (2 : ℝ) ^ (-r) * w ^ (p + r) := by
          rw [mul_one]; linarith [show 0 ≤ (2 : ℝ) ^ (-r) * w ^ (p + r) by positivity]
    · have hu_r1 : 1 ≤ (w / (1 + w)) ^ r := one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le hr.le
      have habs : |(w / (1 + w)) ^ r - 1| ≤ (w / (1 + w)) ^ r := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu_r1)]; linarith
      have hu_ge : w / 2 ≤ w / (1 + w) := div_le_div_of_nonneg_left hw0.le h1w (by linarith)
      have hpow_le : (w / (1 + w)) ^ r ≤ (w / 2) ^ r :=
        rpow_le_rpow_of_nonpos (by linarith) hu_ge hr.le
      have hpow_eq : (w / 2) ^ r = (2 : ℝ) ^ (-r) * w ^ r := by
        rw [div_rpow hw0.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num), mul_comm]
      calc w ^ p * |(w / (1 + w)) ^ r - 1| ≤ w ^ p * (w / (1 + w)) ^ r := by gcongr
        _ ≤ w ^ p * ((2 : ℝ) ^ (-r) * w ^ r) := by gcongr; rw [← hpow_eq]; exact hpow_le
        _ = (2 : ℝ) ^ (-r) * w ^ (p + r) := by rw [← mul_assoc, mul_comm (w ^ p), mul_assoc, ← rpow_add hw0]
        _ ≤ w ^ p + (2 : ℝ) ^ (-r) * w ^ (p + r) := by linarith [rpow_pos_of_pos hw0 p]
  · set C : ℝ := |r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1
    have h_dom : IntegrableOn (fun w : ℝ => C * w ^ (p - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
    refine h_dom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (continuousOn_id.rpow_const (fun w hw => Or.inl (lt_trans one_pos hw).ne')).mul ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine (continuousOn_id.div (continuousOn_const.add continuousOn_id)
        (fun w hw => by have hw' : 1 < w := hw; dsimp; linarith)).rpow_const ?_
      intro w hw
      have hw' : 1 < w := hw
      exact Or.inl (div_pos (lt_trans one_pos hw') (by dsimp; linarith)).ne'
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun w hw => ?_)
      have hw1 : 1 ≤ w := hw.le
      have hw0 : 0 < w := lt_trans one_pos hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hw0.le _)]
      calc w ^ p * |(w / (1 + w)) ^ r - 1|
          ≤ w ^ p * (C * (1 / w)) := by gcongr; exact abs_ratio_rpow_sub_one_le hw1
        _ = C * (w ^ p * w ^ (-1 : ℝ)) := by rw [rpow_neg_one, one_div]; ring
        _ = C * w ^ (p - 1) := by rw [← rpow_add hw0, sub_eq_add_neg]

noncomputable def hwKernel (n : ℕ) (s t w : ℝ) : ℝ :=
  t ^ (s / 2 - 1) *
    (Real.exp (-t * (w / (1 + w))) * w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) -
      Real.exp (-t) * w ^ (s / 2 - 1))

lemma integral_2d_tu (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2)
    (hK_int : Integrable (fun p : ℝ × ℝ => tuKernel n s p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi 0)))) :
    ∫ p : ℝ × ℝ, tuKernel n s p.1 p.2
      ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi 0))) =
      Real.Gamma (s / 2) *
        ∫ w in Ioi (0 : ℝ), (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) := by
  have := nontrivial_space n hn
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have h1 : ∫ p : ℝ × ℝ, tuKernel n s p.1 p.2 ∂(μt.prod μt) =
      ∫ t : ℝ, (∫ u : ℝ, tuKernel n s t u ∂μt) ∂μt :=
    integral_prod (fun p : ℝ × ℝ => tuKernel n s p.1 p.2) hK_int
  have h_sub_u : ∀ t ∈ Ioi (0 : ℝ),
      ∫ u : ℝ, tuKernel n s t u ∂μt = ∫ w : ℝ, hwKernel n s t w ∂μt := by
    intro t ht
    have ht0 : 0 < t := ht.out
    have h_mul := integral_comp_mul_left_Ioi (fun u => tuKernel n s t u) 0 ht0
    rw [mul_zero, smul_eq_mul] at h_mul
    have h_eq : ∫ u : ℝ, tuKernel n s t u ∂μt = t * ∫ w : ℝ, tuKernel n s t (t * w) ∂μt := by
      change ∫ u in Ioi 0, tuKernel n s t u = t * ∫ w in Ioi 0, tuKernel n s t (t * w)
      rw [h_mul, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    rw [h_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    have htw : t + t * w = t * (1 + w) := by ring
    have hfrac : -t * (t * w) / (t + t * w) = -t * (w / (1 + w)) := by
      rw [htw]; field_simp [ht0.ne']
    simp only [tuKernel, hwKernel]
    rw [hfrac, htw, mul_rpow ht0.le hw0.le, mul_rpow ht0.le h1w.le, mul_rpow ht0.le hw0.le]
    have ht_pow1 : t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-(n : ℝ) / 2) = t ^ (s / 2 - 1) := by
      rw [← rpow_add ht0]; congr 1; ring
    have hw_pow1 : w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(n : ℝ) / 2) = w ^ (s / 2 - 1) := by
      rw [← rpow_add hw0]; congr 1; ring
    calc t * ((t ^ (((n : ℝ) + s) / 2 - 1) * w ^ (((n : ℝ) + s) / 2 - 1) / t) *
          (Real.exp (-t * (w / (1 + w))) * (t ^ (-(n : ℝ) / 2) * (1 + w) ^ (-(n : ℝ) / 2)) -
            Real.exp (-t) * (t ^ (-(n : ℝ) / 2) * w ^ (-(n : ℝ) / 2))))
        = (t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-(n : ℝ) / 2)) *
            (Real.exp (-t * (w / (1 + w))) * w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) -
              Real.exp (-t) * (w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(n : ℝ) / 2))) := by
          field_simp [ht0.ne']
      _ = t ^ (s / 2 - 1) *
            (Real.exp (-t * (w / (1 + w))) * w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) -
              Real.exp (-t) * w ^ (s / 2 - 1)) := by
          rw [ht_pow1, hw_pow1]
  have h2 : ∫ t : ℝ, (∫ u : ℝ, tuKernel n s t u ∂μt) ∂μt =
      ∫ t : ℝ, (∫ w : ℝ, hwKernel n s t w ∂μt) ∂μt :=
    setIntegral_congr_fun measurableSet_Ioi h_sub_u
  -- Now prove Integrable (uncurry (hwKernel n s)) (μt.prod μt)
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => hwKernel n s p.1 p.2) (μt.prod μt) := by
    apply Measurable.aestronglyMeasurable
    refine (measurable_fst.pow_const _).mul (Measurable.sub ?_ ?_)
    · refine ((measurable_fst.neg.mul (measurable_snd.div (measurable_const.add measurable_snd))).exp.mul
        (measurable_snd.pow_const _)).mul ((measurable_const.add measurable_snd).pow_const _)
    · exact measurable_fst.neg.exp.mul (measurable_snd.pow_const _)
  have hH_t_int : ∀ᵐ w : ℝ ∂μt, Integrable (fun t : ℝ => hwKernel n s t w) μt := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    have ha : 0 < w / (1 + w) := div_pos hw0 h1w
    have ht1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos ha
      simpa only [rpow_one] using this
    have ht2 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-1 * t)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos one_pos
      simpa only [rpow_one] using this
    have heq : (fun t : ℝ => hwKernel n s t w) = fun t =>
        (w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)) *
          (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t)) -
          w ^ (s / 2 - 1) * (t ^ (s / 2 - 1) * Real.exp (-1 * t)) := by
      ext t; simp only [hwKernel]; ring_nf
    rw [heq]
    exact (ht1.const_mul _).sub (ht2.const_mul _)
  have hH_t_val : ∀ᵐ w : ℝ ∂μt,
      ∫ t : ℝ, hwKernel n s t w ∂μt =
        Real.Gamma (s / 2) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    have ha : 0 < w / (1 + w) := div_pos hw0 h1w
    have ht1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos ha
      simpa only [rpow_one] using this
    have ht2 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-1 * t)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos one_pos
      simpa only [rpow_one] using this
    have heq : (fun t : ℝ => hwKernel n s t w) = fun t =>
        (w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)) *
          (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t)) -
          w ^ (s / 2 - 1) * (t ^ (s / 2 - 1) * Real.exp (-1 * t)) := by
      ext t; simp only [hwKernel]; ring_nf
    rw [heq, integral_sub (ht1.const_mul _) (ht2.const_mul _), integral_const_mul, integral_const_mul,
      gamma_schwinger (by linarith) ha, gamma_schwinger (by linarith) one_pos, one_rpow, one_mul]
    have hpow : (w / (1 + w)) ^ (-(s / 2)) = w ^ (-(s / 2)) * (1 + w) ^ (s / 2) := by
      rw [div_rpow hw0.le h1w.le, div_eq_mul_inv, ← rpow_neg h1w.le, neg_neg]
    rw [hpow]
    have hw_exp : w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(s / 2)) = w ^ ((n : ℝ) / 2 - 1) := by
      rw [← rpow_add hw0]; congr 1; ring
    have h1w_exp : (1 + w) ^ (-(n : ℝ) / 2) * (1 + w) ^ (s / 2) = (1 + w) ^ ((s - n) / 2) := by
      rw [← rpow_add h1w]; congr 1; ring
    calc (w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)) *
          (w ^ (-(s / 2)) * (1 + w) ^ (s / 2) * Real.Gamma (s / 2)) -
          w ^ (s / 2 - 1) * Real.Gamma (s / 2)
        = Real.Gamma (s / 2) * ((w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(s / 2))) *
            ((1 + w) ^ (-(n : ℝ) / 2) * (1 + w) ^ (s / 2)) - w ^ (s / 2 - 1)) := by ring
      _ = Real.Gamma (s / 2) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) := by
          rw [hw_exp, h1w_exp]
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hint_diff1 : IntegrableOn (fun w : ℝ =>
      w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_ratio_sub_one (p := s / 2 - 1) (r := ((n : ℝ) - s) / 2)
      (by linarith) (by linarith) (by linarith)
    refine h1.congr_fun (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    dsimp only
    rw [div_rpow hw0.le h1w.le, mul_sub, mul_one, mul_div_assoc', ← rpow_add hw0,
      div_eq_mul_inv, ← rpow_neg h1w.le]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hint_diff2 : IntegrableOn (fun w : ℝ =>
      w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) - w ^ (s / 2 - 1)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_ratio_sub_one (p := s / 2 - 1) (r := (n : ℝ) / 2)
      (by linarith) (by linarith) (by linarith)
    refine h1.congr_fun (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    dsimp only
    rw [div_rpow hw0.le h1w.le, mul_sub, mul_one, mul_div_assoc', ← rpow_add hw0,
      div_eq_mul_inv, ← rpow_neg h1w.le]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hH_norm_int : Integrable (fun w : ℝ => ∫ t : ℝ, ‖hwKernel n s t w‖ ∂μt) μt := by
    have h_dom : IntegrableOn (fun w : ℝ => Real.Gamma (s / 2) *
        (|w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)| +
          2 * |w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) - w ^ (s / 2 - 1)|)) (Ioi 0) :=
      (hint_diff1.norm.add (hint_diff2.norm.const_mul 2)).const_mul _
    refine h_dom.mono' ?_ ?_
    · change AEStronglyMeasurable (fun w : ℝ => ∫ t : ℝ, ‖hwKernel n s t w‖ ∂μt) μt
      exact hH_meas.prod_swap.norm.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_t_int] with w hw hw_int
      have hw0 : 0 < w := hw.out
      have h1w : 0 < 1 + w := by linarith
      have ha : 0 < w / (1 + w) := div_pos hw0 h1w
      have ha1 : w / (1 + w) ≤ 1 := (div_le_one h1w).mpr (by linarith)
      set A : ℝ := w ^ (((n : ℝ) + s) / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)
      set B : ℝ := w ^ (s / 2 - 1)
      have hA_nonneg : 0 ≤ A := by positivity
      have ht1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t)) (Ioi 0) := by
        have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos ha
        simpa only [rpow_one] using this
      have ht2 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-1 * t)) (Ioi 0) := by
        have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s / 2 - 1) one_pos one_pos
        simpa only [rpow_one] using this
      have h_dom_t : IntegrableOn (fun t : ℝ =>
          A * (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t) - t ^ (s / 2 - 1) * Real.exp (-1 * t)) +
            |A - B| * (t ^ (s / 2 - 1) * Real.exp (-1 * t))) (Ioi 0) :=
        ((ht1.sub ht2).const_mul A).add (ht2.const_mul |A - B|)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      calc ∫ t : ℝ, ‖hwKernel n s t w‖ ∂μt
          ≤ ∫ t : ℝ, (A * (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t) -
                t ^ (s / 2 - 1) * Real.exp (-1 * t)) +
              |A - B| * (t ^ (s / 2 - 1) * Real.exp (-1 * t))) ∂μt := by
            refine setIntegral_mono_on hw_int.norm h_dom_t measurableSet_Ioi (fun t ht => ?_)
            have ht0 : 0 < t := ht.out
            have hexp_diff : 0 ≤ Real.exp (-t * (w / (1 + w))) - Real.exp (-t) := by
              rw [sub_nonneg, Real.exp_le_exp]
              nlinarith
            have hsplit : hwKernel n s t w =
                t ^ (s / 2 - 1) * (A * (Real.exp (-t * (w / (1 + w))) - Real.exp (-t)) +
                  (A - B) * Real.exp (-t)) := by
              simp only [hwKernel, A, B]; ring
            rw [Real.norm_eq_abs, hsplit, abs_mul, abs_of_nonneg (rpow_nonneg ht0.le _)]
            calc t ^ (s / 2 - 1) * |A * (Real.exp (-t * (w / (1 + w))) - Real.exp (-t)) +
                    (A - B) * Real.exp (-t)|
                ≤ t ^ (s / 2 - 1) * (|A * (Real.exp (-t * (w / (1 + w))) - Real.exp (-t))| +
                    |(A - B) * Real.exp (-t)|) := by
                  gcongr; exact abs_add_le _ _
              _ = A * (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t) -
                    t ^ (s / 2 - 1) * Real.exp (-1 * t)) +
                  |A - B| * (t ^ (s / 2 - 1) * Real.exp (-1 * t)) := by
                  rw [abs_mul, abs_of_nonneg hA_nonneg, abs_of_nonneg hexp_diff,
                    abs_mul, abs_of_pos (Real.exp_pos (-t))]
                  ring_nf
        _ = A * (Real.Gamma (s / 2) * (w / (1 + w)) ^ (-(s / 2)) - Real.Gamma (s / 2)) +
              |A - B| * Real.Gamma (s / 2) := by
            let f1 : ℝ → ℝ := fun t => A * (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t) -
                t ^ (s / 2 - 1) * Real.exp (-1 * t))
            let f2 : ℝ → ℝ := fun t => |A - B| * (t ^ (s / 2 - 1) * Real.exp (-1 * t))
            have hf1 : Integrable f1 μt := (ht1.sub ht2).const_mul A
            have hf2 : Integrable f2 μt := ht2.const_mul |A - B|
            have hi1 : ∫ t : ℝ, f1 t ∂μt =
                A * (Real.Gamma (s / 2) * (w / (1 + w)) ^ (-(s / 2)) - Real.Gamma (s / 2)) := by
              change ∫ t : ℝ, A * (t ^ (s / 2 - 1) * Real.exp (-(w / (1 + w)) * t) -
                  t ^ (s / 2 - 1) * Real.exp (-1 * t)) ∂μt = _
              rw [integral_const_mul, integral_sub ht1 ht2,
                gamma_schwinger (by linarith) ha, gamma_schwinger (by linarith) one_pos,
                one_rpow, one_mul, mul_comm ((w / (1 + w)) ^ (-(s / 2)))]
            have hi2 : ∫ t : ℝ, f2 t ∂μt = |A - B| * Real.Gamma (s / 2) := by
              change ∫ t : ℝ, |A - B| * (t ^ (s / 2 - 1) * Real.exp (-1 * t)) ∂μt = _
              rw [integral_const_mul, gamma_schwinger (by linarith) one_pos, one_rpow, one_mul]
            change ∫ t : ℝ, f1 t + f2 t ∂μt = _
            rw [integral_add hf1 hf2, hi1, hi2]
        _ = Real.Gamma (s / 2) * ((w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - B) -
              (A - B) + |A - B|) := by
            have hpow : (w / (1 + w)) ^ (-(s / 2)) = w ^ (-(s / 2)) * (1 + w) ^ (s / 2) := by
              rw [div_rpow hw0.le h1w.le, div_eq_mul_inv, ← rpow_neg h1w.le, neg_neg]
            have hA_val : A * (w / (1 + w)) ^ (-(s / 2)) =
                w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) := by
              rw [hpow]
              have hw_exp : w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(s / 2)) = w ^ ((n : ℝ) / 2 - 1) := by
                rw [← rpow_add hw0]; congr 1; ring
              have h1w_exp : (1 + w) ^ (-(n : ℝ) / 2) * (1 + w) ^ (s / 2) = (1 + w) ^ ((s - n) / 2) := by
                rw [← rpow_add h1w]; congr 1; ring
              calc A * (w ^ (-(s / 2)) * (1 + w) ^ (s / 2))
                  = (w ^ (((n : ℝ) + s) / 2 - 1) * w ^ (-(s / 2))) *
                      ((1 + w) ^ (-(n : ℝ) / 2) * (1 + w) ^ (s / 2)) := by simp only [A]; ring
                _ = w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) := by rw [hw_exp, h1w_exp]
            calc A * (Real.Gamma (s / 2) * (w / (1 + w)) ^ (-(s / 2)) - Real.Gamma (s / 2)) +
                  |A - B| * Real.Gamma (s / 2)
                = Real.Gamma (s / 2) * (A * (w / (1 + w)) ^ (-(s / 2)) - A + |A - B|) := by ring
              _ = Real.Gamma (s / 2) * ((w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - B) -
                    (A - B) + |A - B|) := by rw [hA_val]; ring
        _ ≤ Real.Gamma (s / 2) * (|w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - B| + 2 * |A - B|) := by
            have hΓ_nonneg : 0 ≤ Real.Gamma (s / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
            apply mul_le_mul_of_nonneg_left _ hΓ_nonneg
            have h1 := le_abs_self (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - B)
            have h2 := neg_le_abs (A - B)
            linarith [abs_nonneg (A - B)]
  have hH_int : Integrable (fun p : ℝ × ℝ => hwKernel n s p.1 p.2) (μt.prod μt) :=
    (integrable_prod_iff' hH_meas).mpr ⟨hH_t_int, hH_norm_int⟩
  rw [h1, h2, integral_integral_swap hH_int, integral_congr_ae hH_t_val, integral_const_mul]

-- Part 5: 1D Beta integral, integration by parts, and final assembly

lemma beta_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun w : ℝ => w ^ (a - 1) * (1 + w) ^ (-(a + b))) (Ioi 0) ∧
    ∫ w in Ioi (0 : ℝ), w ^ (a - 1) * (1 + w) ^ (-(a + b)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  set μ0 : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hab : 0 < a + b := add_pos ha hb
  have hΓab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos hab
  let f : ℝ × ℝ → ℝ := fun p => p.1 ^ (a - 1) * p.2 ^ (a + b - 1) * Real.exp (-p.2) * Real.exp (-p.2 * p.1)
  have hf_meas : AEStronglyMeasurable f (μ0.prod μ0) := by
    apply Measurable.aestronglyMeasurable
    refine (((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
      measurable_snd.neg.exp).mul (measurable_snd.neg.mul measurable_fst).exp
  have hf_w_int : ∀ᵐ t : ℝ ∂μ0, Integrable (fun w : ℝ => f (w, t)) μ0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht.out
    have h_int := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1) one_pos ht0
    simp only [rpow_one] at h_int
    have heq : (fun w : ℝ => f (w, t)) = fun w =>
        (t ^ (a + b - 1) * Real.exp (-t)) * (w ^ (a - 1) * Real.exp (-t * w)) := by
      ext w; simp only [f]; ring
    rw [heq]
    exact h_int.const_mul _
  have hf_w_val : ∀ᵐ t : ℝ ∂μ0,
      ∫ w : ℝ, f (w, t) ∂μ0 = Real.Gamma a * (t ^ (b - 1) * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht.out
    have heq : (fun w : ℝ => f (w, t)) = fun w =>
        (t ^ (a + b - 1) * Real.exp (-t)) * (w ^ (a - 1) * Real.exp (-t * w)) := by
      ext w; simp only [f]; ring
    rw [heq, integral_const_mul, gamma_schwinger ha ht0]
    have hpow : t ^ (a + b - 1) * t ^ (-a) = t ^ (b - 1) := by
      rw [← rpow_add ht0]; congr 1; ring
    calc t ^ (a + b - 1) * Real.exp (-t) * (t ^ (-a) * Real.Gamma a)
        = Real.Gamma a * (t ^ (a + b - 1) * t ^ (-a) * Real.exp (-t)) := by ring
      _ = Real.Gamma a * (t ^ (b - 1) * Real.exp (-t)) := by rw [hpow]
  have hf_norm_w : Integrable (fun t : ℝ => ∫ w : ℝ, ‖f (w, t)‖ ∂μ0) μ0 := by
    have h_int_t : Integrable (fun t : ℝ => Real.Gamma a * (t ^ (b - 1) * Real.exp (-t))) μ0 := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < b - 1) one_pos one_pos
      simp only [rpow_one, neg_one_mul] at this
      exact (this.congr_fun (fun t _ => by simp only) measurableSet_Ioi).const_mul _
    refine h_int_t.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hf_w_val] with t ht hval
    have ht0 : 0 < t := ht.out
    have heq : (fun w : ℝ => ‖f (w, t)‖) =ᵐ[μ0] fun w => f (w, t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := hw.out
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    rw [integral_congr_ae heq, hval]
  have hf_int : Integrable f (μ0.prod μ0) :=
    (integrable_prod_iff' hf_meas).mpr ⟨hf_w_int, hf_norm_w⟩
  have hf_t_int : ∀ᵐ w : ℝ ∂μ0, Integrable (fun t : ℝ => f (w, t)) μ0 := hf_int.prod_right_ae
  have hf_t_val : ∀ᵐ w : ℝ ∂μ0,
      ∫ t : ℝ, f (w, t) ∂μ0 = Real.Gamma (a + b) * (w ^ (a - 1) * (1 + w) ^ (-(a + b))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    have heq : (fun t : ℝ => f (w, t)) = fun t =>
        w ^ (a - 1) * (t ^ (a + b - 1) * Real.exp (-(1 + w) * t)) := by
      ext t; simp only [f]
      rw [show -(1 + w) * t = -t + (-t * w) by ring, Real.exp_add]
      ring
    rw [heq, integral_const_mul, gamma_schwinger hab h1w]
    ring
  have hint_prod := hf_int.integral_prod_left
  have hint_w : IntegrableOn (fun w : ℝ => w ^ (a - 1) * (1 + w) ^ (-(a + b))) (Ioi 0) := by
    have h1 : Integrable (fun w : ℝ => Real.Gamma (a + b) * (w ^ (a - 1) * (1 + w) ^ (-(a + b)))) μ0 :=
      hint_prod.congr hf_t_val
    have h2 := h1.const_mul (Real.Gamma (a + b))⁻¹
    change Integrable (fun w : ℝ => w ^ (a - 1) * (1 + w) ^ (-(a + b))) μ0
    simpa only [← mul_assoc, inv_mul_cancel₀ hΓab.ne', one_mul] using h2
  refine ⟨hint_w, ?_⟩
  have hswap := (integral_prod f hf_int).symm.trans (integral_prod_symm f hf_int)
  rw [integral_congr_ae hf_t_val, integral_const_mul] at hswap
  have h_rhs : ∫ t : ℝ, (∫ w : ℝ, f (w, t) ∂μ0) ∂μ0 = Real.Gamma a * Real.Gamma b := by
    rw [integral_congr_ae hf_w_val, integral_const_mul]
    have h_g := gamma_schwinger hb one_pos
    simp only [one_rpow, one_mul, neg_one_mul] at h_g
    rw [h_g]
  rw [← hswap] at h_rhs
  rw [eq_div_iff hΓab.ne', mul_comm, h_rhs]

lemma integral_w_eq (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2) :
    ∫ w in Ioi (0 : ℝ), (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) =
      ((s - n) / s) * ∫ w in Ioi (0 : ℝ), w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1) := by
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbeta := beta_Ioi (a := (n : ℝ) / 2) (b := 1 - s / 2) (by positivity) (by linarith)
  have hint2 : IntegrableOn (fun w : ℝ => w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1)) (Ioi 0) := by
    refine hbeta.1.congr_fun (fun w _ => ?_) measurableSet_Ioi
    ring_nf
  have hint1 : IntegrableOn (fun w : ℝ =>
      w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_ratio_sub_one (p := s / 2 - 1) (r := ((n : ℝ) - s) / 2)
      (by linarith) (by linarith) (by linarith)
    refine h1.congr_fun (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw.out
    have h1w : 0 < 1 + w := by linarith
    dsimp only
    rw [div_rpow hw0.le h1w.le, mul_sub, mul_one, mul_div_assoc', ← rpow_add hw0,
      div_eq_mul_inv, ← rpow_neg h1w.le]
    congr 2
    · congr 1; ring
    · congr 1; ring
  let G : ℝ → ℝ := fun w => (2 / s) * (w ^ ((n : ℝ) / 2) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2))
  have h_ibp : ∀ R : ℝ, 0 ≤ R →
      (∫ w in (0 : ℝ)..R, (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1))) +
        ((n - s) / s) * (∫ w in (0 : ℝ)..R, w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1)) =
      G R := by
    intro R hR
    have hcont : ContinuousOn G (Icc 0 R) := by
      refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · refine (continuousOn_id.rpow_const (fun w hw => Or.inr (by positivity))).mul ?_
        exact (continuousOn_const.add continuousOn_id).rpow_const
          (fun w hw => Or.inl (by dsimp; linarith [hw.1]))
      · exact continuousOn_id.rpow_const (fun w hw => Or.inr (by linarith))
    have hderiv : ∀ w ∈ Ioo 0 R, HasDerivAt G
        ((w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) +
          ((n - s) / s) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1))) w := by
      intro w hw
      have hw0 : 0 < w := hw.1
      have h1w : 0 < 1 + w := by linarith
      have d1 : HasDerivAt (fun x => x ^ ((n : ℝ) / 2)) (((n : ℝ) / 2) * w ^ ((n : ℝ) / 2 - 1)) w := by
        simpa using (hasDerivAt_id w).rpow_const (Or.inl hw0.ne')
      have d2 : HasDerivAt (fun x => (1 + x) ^ ((s - n) / 2))
          (((s - n) / 2) * (1 + w) ^ ((s - n) / 2 - 1)) w := by
        have d_add : HasDerivAt (fun x : ℝ => 1 + x) 1 w := by
          simpa using (hasDerivAt_id w).const_add 1
        simpa using d_add.rpow_const (Or.inl h1w.ne')
      have d3 : HasDerivAt (fun x => x ^ (s / 2)) ((s / 2) * w ^ (s / 2 - 1)) w := by
        simpa using (hasDerivAt_id w).rpow_const (Or.inl hw0.ne')
      have dG := ((d1.mul d2).sub d3).const_mul (2 / s)
      have h_id : (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) +
            ((n - s) / s) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1)) =
          (2 / s) * (((n : ℝ) / 2 * w ^ ((n : ℝ) / 2 - 1)) * (1 + w) ^ ((s - n) / 2) +
            w ^ ((n : ℝ) / 2) * (((s - n) / 2) * (1 + w) ^ ((s - n) / 2 - 1)) -
            (s / 2) * w ^ (s / 2 - 1)) := by
        have hw_split : w ^ ((n : ℝ) / 2) = w ^ ((n : ℝ) / 2 - 1) * ((1 + w) - 1) := by
          have : w ^ ((n : ℝ) / 2) = w ^ ((n : ℝ) / 2 - 1) * w ^ (1 : ℝ) := by
            rw [← rpow_add hw0]; congr 1; ring
          rw [this, rpow_one]
          ring
        have h1w_split : (1 + w) ^ ((s - n) / 2) = (1 + w) ^ ((s - n) / 2 - 1) * (1 + w) := by
          have : (1 + w) ^ ((s - n) / 2) = (1 + w) ^ ((s - n) / 2 - 1) * (1 + w) ^ (1 : ℝ) := by
            rw [← rpow_add h1w]; congr 1; ring
          rw [this, rpow_one]
        calc (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) +
              ((n - s) / s) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1))
            = (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) +
                ((n - s) / s) * w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1) := by ring
          _ = (2 / s) * (((n : ℝ) / 2 * w ^ ((n : ℝ) / 2 - 1)) * (1 + w) ^ ((s - n) / 2) +
                (w ^ ((n : ℝ) / 2 - 1) * ((1 + w) - 1)) * (((s - n) / 2) * (1 + w) ^ ((s - n) / 2 - 1)) -
                (s / 2) * w ^ (s / 2 - 1)) := by
              rw [h1w_split]; field_simp; ring
          _ = (2 / s) * (((n : ℝ) / 2 * w ^ ((n : ℝ) / 2 - 1)) * (1 + w) ^ ((s - n) / 2) +
                w ^ ((n : ℝ) / 2) * (((s - n) / 2) * (1 + w) ^ ((s - n) / 2 - 1)) -
                (s / 2) * w ^ (s / 2 - 1)) := by
              rw [← hw_split]
      rw [h_id]
      exact dG
    have hi1 : IntervalIntegrable (fun w : ℝ =>
        w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr (hint1.mono_set Ioo_subset_Ioi_self)
    have hi2 : IntervalIntegrable (fun w : ℝ =>
        ((n - s) / s) * (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1))) volume 0 R :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr
        (hint2.mono_set Ioo_subset_Ioi_self)).const_mul _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hderiv (hi1.add hi2)
    have hG0 : G 0 = 0 := by
      simp [G, zero_rpow (by positivity : (n : ℝ) / 2 ≠ 0), zero_rpow (by positivity : s / 2 ≠ 0)]
    rw [hG0, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    set r : ℝ := ((n : ℝ) - s) / 2
    set C : ℝ := (2 / s) * (|r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1)
    have h_bd : ∀ᶠ R : ℝ in atTop, ‖G R‖ ≤ C * R ^ (s / 2 - 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
      have h1R : 0 < 1 + R := by linarith
      have h_eq : G R = (2 / s) * R ^ (s / 2) * ((R / (1 + R)) ^ r - 1) := by
        have hpow : R ^ (s / 2) * ((R / (1 + R)) ^ r - 1) =
            R ^ ((n : ℝ) / 2) * (1 + R) ^ ((s - n) / 2) - R ^ (s / 2) := by
          simp only [r]
          rw [div_rpow hR0.le h1R.le, mul_sub, mul_one, mul_div_assoc', ← rpow_add hR0,
            div_eq_mul_inv, ← rpow_neg h1R.le]
          congr 2
          · congr 1; ring
          · congr 1; ring
        simp only [G, mul_assoc, hpow]
      rw [h_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / s),
        abs_of_pos (rpow_pos_of_pos hR0 _)]
      have h_rpow := abs_ratio_rpow_sub_one_le (r := r) hR
      calc (2 / s) * R ^ (s / 2) * |(R / (1 + R)) ^ r - 1|
          ≤ (2 / s) * R ^ (s / 2) * ((|r| * max ((1 / 2 : ℝ) ^ (r - 1)) 1) * (1 / R)) := by gcongr
        _ = C * (R ^ (s / 2) * R ^ (-1 : ℝ)) := by rw [rpow_neg_one, one_div]; simp only [C]; ring
        _ = C * R ^ (s / 2 - 1) := by rw [← rpow_add hR0, sub_eq_add_neg]
    have h_tendsto_rhs : Tendsto (fun R : ℝ => C * R ^ (s / 2 - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s / 2)).const_mul C |>.congr
        (fun R => by congr 2; ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_tendsto_rhs (Eventually.of_forall (fun _ => norm_nonneg _)) h_bd)
  have ht1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint1 tendsto_id
  have ht2 := (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint2 tendsto_id).const_mul ((n - s) / s)
  have hsum := ht1.add ht2
  have hev : (fun R : ℝ =>
      (∫ w in (0 : ℝ)..R, (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1))) +
        ((n - s) / s) * (∫ w in (0 : ℝ)..R, w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1))) =ᶠ[atTop] G := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact h_ibp R hR
  have hzero : (∫ w in Ioi (0 : ℝ), (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1))) +
      ((n - s) / s) * ∫ w in Ioi (0 : ℝ), w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1) = 0 :=
    tendsto_nhds_unique (hsum.congr' hev) hG_lim
  calc ∫ w in Ioi (0 : ℝ), (w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2) - w ^ (s / 2 - 1))
      = -(((n : ℝ) - s) / s *
          ∫ w in Ioi (0 : ℝ), w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1)) :=
        eq_neg_of_add_eq_zero_left hzero
    _ = ((s - n) / s) *
          ∫ w in Ioi (0 : ℝ), w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1) := by ring

lemma symKernel_value (n : ℕ) (hn : 0 < n) (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2)
    (x : Space n) (hx : x ≠ 0) :
    normalization n s * ∫ y : Space n, symKernel n s x y = coefficient n s / ‖x‖ ^ s := by
  rw [integral_symKernel_eq_rpow_mul n hn s x hx]
  have h2d := integral_symKernel_e0_eq_2d n hn s hs0 hs2
  rw [h2d.2, integral_2d_tu n hn s hs0 hs2 h2d.1,
    integral_w_eq n hn s hs0 hs2]
  have hbeta := beta_Ioi (a := (n : ℝ) / 2) (b := 1 - s / 2) (by positivity) (by linarith)
  have hbeta_eq : ∫ w in Set.Ioi (0 : ℝ), w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1) =
      Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 - s / 2) / Real.Gamma (((n : ℝ) + 2 - s) / 2) := by
    have h1 := hbeta.2
    have heq_f : EqOn (fun w : ℝ => w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ ((s - n) / 2 - 1))
        (fun w : ℝ => w ^ ((n : ℝ) / 2 - 1) * (1 + w) ^ (-((n : ℝ) / 2 + (1 - s / 2)))) (Set.Ioi 0) := by
      intro w _
      ring_nf
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_f, h1]
    congr 2; ring
  rw [hbeta_eq]
  have hΓ_ns_pos : 0 < Real.Gamma (((n : ℝ) + s) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  by_cases h11 : n = 1 ∧ s = 1
  · rcases h11 with ⟨rfl, rfl⟩
    simp [coefficient]
  · have h_ns_ne : ((n : ℝ) - s) / 2 ≠ 0 := by
      intro h
      apply h11
      have hns : (n : ℝ) = s := by linarith
      have hn1 : n = 1 := by
        have hlt : (n : ℝ) < 2 := by linarith
        have hge : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact_mod_cast (by
          have : n < 2 := by exact_mod_cast hlt
          omega : n = 1)
      exact ⟨hn1, by rw [hn1] at hns; simpa using hns.symm⟩
    have hΓ_n2s : Real.Gamma (((n : ℝ) + 2 - s) / 2) = (((n : ℝ) - s) / 2) * Real.Gamma (((n : ℝ) - s) / 2) := by
      rw [show ((n : ℝ) + 2 - s) / 2 = ((n : ℝ) - s) / 2 + 1 by ring,
        Real.Gamma_add_one (s := ((n : ℝ) - s) / 2) h_ns_ne]
    have hΓ_ns_ne : Real.Gamma (((n : ℝ) - s) / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne h_ns_ne with hlt | hgt
      · have hadd := Real.Gamma_add_one (s := ((n : ℝ) - s) / 2) h_ns_ne
        have hpos : 0 < Real.Gamma (((n : ℝ) - s) / 2 + 1) := by
          apply Real.Gamma_pos_of_pos
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [hadd] at hpos
        intro hz
        rw [hz, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      · exact (Real.Gamma_pos_of_pos hgt).ne'
    have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
    simp only [normalization, coefficient, hΓ_n2s]
    have h_n_sub_s : -s + (n : ℝ) ≠ 0 := by intro h; apply h_ns_ne; linarith
    have h_s_sub_n : s - (n : ℝ) ≠ 0 := by intro h; apply h_ns_ne; linarith
    have hΓ_ns_pos_ne : Real.Gamma (((n : ℝ) + s) / 2) ≠ 0 := hΓ_ns_pos.ne'
    have hg1 : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hn_sub : (n : ℝ) - s ≠ 0 := by intro h; apply h_ns_ne; linarith
    rw [Real.rpow_neg (norm_nonneg x)]
    have hxs : ‖x‖ ^ s ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) s).ne'
    set g1 := Real.Gamma (1 - s / 2)
    set g2 := Real.Gamma (((n : ℝ) - s) / 2)
    set g3 := Real.Gamma (((n : ℝ) + s) / 2)
    set g4 := Real.Gamma ((n : ℝ) / 2)
    set g5 := Real.Gamma (s / 2)
    set pn := Real.pi ^ ((n : ℝ) / 2)
    set p2 := (2 : ℝ) ^ (s - 1)
    set X := ‖x‖ ^ s
    rw [show s - (n : ℝ) = -((n : ℝ) - s) by ring]
    field_simp

-- Duality: second differences

noncomputable def sd {n : ℕ} (u : Space n → ℝ) (x y : Space n) : ℝ :=
  u x - (u (x + y) + u (x - y)) / 2

noncomputable def L (n : ℕ) (x : Space n) : ℝ := Real.log ‖x‖

lemma symKernel_eq_sd (n : ℕ) (s : ℝ) (x y : Space n) :
    symKernel n s x y = sd (L n) x y / ‖y‖ ^ ((n : ℝ) + s) := by
  simp only [symKernel, sd, L]
  ring

lemma L_measurable (n : ℕ) : Measurable (L n) :=
  Real.measurable_log.comp continuous_norm.measurable

lemma abs_L_le {n : ℕ} (x : Space n) {δ : ℝ} (hδ : 0 < δ) :
    |L n x| ≤ 2 * ‖x‖ ^ (-1 / 2 : ℝ) + (1 / δ) * ‖x‖ ^ δ := by
  have h1 : 0 ≤ 2 * ‖x‖ ^ (-1 / 2 : ℝ) := by positivity
  have h2 : 0 ≤ (1 / δ) * ‖x‖ ^ δ := by positivity
  rcases (norm_nonneg x).eq_or_lt with h | h
  · simp only [L, ← h, Real.log_zero, abs_zero]
    rw [← h] at h1 h2
    exact add_nonneg h1 h2
  · rcases le_total ‖x‖ 1 with h' | h'
    · have := abs_log_le_rpow_neg_half h h'
      simp only [L]; linarith
    · have := log_le_rpow_div h' hδ
      simp only [L]; rw [abs_of_nonneg (Real.log_nonneg h')]; linarith

lemma integrableOn_L_ball (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (L n) (Metric.ball (0 : Space n) R) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := (integrableOn_norm_rpow_ball n hn (a := -1 / 2) (by linarith) hR).const_mul 2
  have h2 := (integrableOn_norm_rpow_ball n hn (a := 1) (by linarith) hR).const_mul (1 / 1)
  refine (h1.add h2).mono' (L_measurable n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact abs_L_le x one_pos

lemma locallyIntegrable_of_ball {n : ℕ} {f : Space n → ℝ}
    (h : ∀ R : ℝ, 0 < R → IntegrableOn f (Metric.ball (0 : Space n) R)) :
    LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  exact (h R hR).mono_set hKR

lemma L_locInt (n : ℕ) (hn : 0 < n) : LocallyIntegrable (L n) :=
  locallyIntegrable_of_ball fun _ hR => integrableOn_L_ball n hn hR

lemma mul_L_shift_integrable (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) (y : Space n) :
    Integrable (fun x => L n x * φ (x + y)) := by
  have hs' : HasCompactSupport (fun x => φ (x + y)) := hs.comp_homeomorph (Homeomorph.addRight y)
  have := (L_locInt n hn).integrable_smul_left_of_hasCompactSupport
    (hc.comp (continuous_id.add continuous_const) : Continuous fun x => φ (x + y)) hs'
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, Function.comp]
  exact mul_comm _ _

lemma mul_L_shift' (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) (y : Space n) :
    Integrable (fun x => φ x * L n (x + y)) ∧
      ∫ x, φ x * L n (x + y) = ∫ x, L n x * φ (x - y) := by
  have h := mul_L_shift_integrable n hn hc hs (-y)
  have he : (fun x => φ x * L n (x + y)) = fun x => (fun z => L n z * φ (z + -y)) (x + y) := by
    ext x; simp [mul_comm]
  rw [he]
  refine ⟨h.comp_add_right y, ?_⟩
  rw [integral_add_right_eq_self (fun z => L n z * φ (z + -y)) y]
  simp only [sub_eq_add_neg]

lemma dual (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) (y : Space n) :
    Integrable (fun x => L n x * sd φ x y) ∧ Integrable (fun x => φ x * sd (L n) x y) ∧
      ∫ x, L n x * sd φ x y = ∫ x, φ x * sd (L n) x y := by
  have a0 : Integrable (fun x => L n x * φ x) := by
    simpa using mul_L_shift_integrable n hn hc hs 0
  have a1 := mul_L_shift_integrable n hn hc hs y
  have a2 : Integrable (fun x => L n x * φ (x - y)) := by
    simpa only [sub_eq_add_neg] using mul_L_shift_integrable n hn hc hs (-y)
  have b0 : Integrable (fun x => φ x * L n x) := by simpa only [mul_comm] using a0
  obtain ⟨b1, e1⟩ := mul_L_shift' n hn hc hs y
  obtain ⟨b2, e2⟩ := mul_L_shift' n hn hc hs (-y)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at b2 e2
  have hA : (fun x => L n x * sd φ x y) =
      fun x => L n x * φ x - (L n x * φ (x + y) + L n x * φ (x - y)) / 2 := by
    ext x; simp only [sd]; ring
  have hB : (fun x => φ x * sd (L n) x y) =
      fun x => φ x * L n x - (φ x * L n (x + y) + φ x * L n (x - y)) / 2 := by
    ext x; simp only [sd]; ring
  have a12 : Integrable (fun x => (L n x * φ (x + y) + L n x * φ (x - y)) / 2) :=
    (a1.add a2).div_const 2
  have b12 : Integrable (fun x => (φ x * L n (x + y) + φ x * L n (x - y)) / 2) :=
    (b1.add b2).div_const 2
  refine ⟨by rw [hA]; exact a0.sub a12, by rw [hB]; exact b0.sub b12, ?_⟩
  rw [hA, hB, integral_sub a0 a12, integral_sub b0 b12, integral_div, integral_div,
    integral_add a1 a2, integral_add b1 b2, e1, e2]
  have : ∫ x, L n x * φ x = ∫ x, φ x * L n x := by simp only [mul_comm]
  rw [this]; ring

lemma sd_le {n : ℕ} {φ : Space n → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |sd φ x y| ≤ C * ‖y‖ ^ 2 := by
  have hf : ContDiff ℝ 1 (fderiv ℝ φ) := h.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv ℝ) hf one_ne_zero
  refine ⟨K, K.2, fun x y => ?_⟩
  have hd : Differentiable ℝ φ := h.differentiable two_ne_zero
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • y) + φ (x - t • y))
      (fderiv ℝ φ (x + t • y) y + fderiv ℝ φ (x - t • y) (-y)) t := by
    intro t
    have e : HasDerivAt (fun t : ℝ => t • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    exact ((hd _).hasFDerivAt.comp_hasDerivAt t (e.const_add x)).add
      ((hd _).hasFDerivAt.comp_hasDerivAt t (e.const_sub x))
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := 2 * K * ‖y‖ ^ 2)
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t ht => by
      have e : fderiv ℝ φ (x + t • y) y + fderiv ℝ φ (x - t • y) (-y) =
          (fderiv ℝ φ (x + t • y) - fderiv ℝ φ (x - t • y)) y := by
        simp [sub_eq_add_neg]
      rw [e]
      have l := hK.dist_le_mul (x + t • y) (x - t • y)
      rw [dist_eq_norm, dist_eq_norm] at l
      have e2 : x + t • y - (x - t • y) = (2 * t) • y := by module
      rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at l
      have hKn : (0 : ℝ) ≤ K := K.2
      calc _ ≤ ‖fderiv ℝ φ (x + t • y) - fderiv ℝ φ (x - t • y)‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (2 * t * ‖y‖)) * ‖y‖ := by gcongr
        _ ≤ (K * (2 * 1 * ‖y‖)) * ‖y‖ := by gcongr; exact ht.2.le
        _ = _ := by ring)
  simp only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at h2
  have e3 : sd φ x y = -(φ (x + y) + φ (x - y) - (φ x + φ x)) / 2 := by simp only [sd]; ring
  rw [e3, abs_div, abs_neg, abs_two]
  linarith

lemma shift_bound (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space n, 1 ≤ ‖y‖ → ∫ x, |L n x * φ (x + y)| ≤ C * ‖y‖ ^ δ := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hKR⟩ := hs.isCompact.isBounded.subset_ball_lt 0 0
  set w : Space n → ℝ := (Metric.ball (0 : Space n) 1).indicator (fun z => |L n z|) with hw
  have hwi : Integrable w :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_L_ball n hn one_pos).abs
  have hw0 : ∀ z, 0 ≤ w z := fun z => indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hW : 0 ≤ ∫ z, w z := integral_nonneg fun z => hw0 z
  have hφi : Integrable (fun x => |φ x|) := (hc.integrable_of_hasCompactSupport hs).abs
  refine ⟨M * (∫ z, w z) + (1 / δ) * (R + 1) ^ δ * ∫ x, |φ x|, ?_, fun y hy => ?_⟩
  · have : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg (φ x)
    positivity
  have hyδ : 1 ≤ ‖y‖ ^ δ := Real.one_le_rpow hy hδ.le
  have e : ∫ x, |L n x * φ (x + y)| = ∫ x, |L n (x - y) * φ x| := by
    rw [← integral_sub_right_eq_self (fun x => |L n x * φ (x + y)|) y]
    simp
  rw [e]
  have hbi : Integrable (fun x => M * w (x - y) + (1 / δ) * (R + 1) ^ δ * ‖y‖ ^ δ * |φ x|) :=
    ((hwi.comp_sub_right y).const_mul M).add (hφi.const_mul _)
  have hle : ∀ x, |L n (x - y) * φ x| ≤ M * w (x - y) + (1 / δ) * (R + 1) ^ δ * ‖y‖ ^ δ * |φ x| := by
    intro x
    rw [abs_mul]
    by_cases hx : φ x = 0
    · rw [hx, abs_zero, mul_zero, mul_zero, add_zero]
      exact mul_nonneg hM0 (hw0 _)
    have hxR : ‖x‖ < R := by
      have := hKR (subset_tsupport φ hx)
      simpa using this
    by_cases hz : ‖x - y‖ < 1
    · have : w (x - y) = |L n (x - y)| := indicator_of_mem (by simpa using hz) _
      rw [this]
      have h1 : |φ x| ≤ M := hM x
      have h2 : 0 ≤ (1 / δ) * (R + 1) ^ δ * ‖y‖ ^ δ * |φ x| := by positivity
      nlinarith [abs_nonneg (L n (x - y))]
    · push Not at hz
      have h1 : |L n (x - y)| ≤ (1 / δ) * ‖x - y‖ ^ δ := by
        simp only [L]; rw [abs_of_nonneg (Real.log_nonneg hz)]
        exact log_le_rpow_div hz hδ
      have h2 : ‖x - y‖ ≤ (R + 1) * ‖y‖ := by
        have := norm_sub_le x y
        nlinarith
      have h3 : ‖x - y‖ ^ δ ≤ (R + 1) ^ δ * ‖y‖ ^ δ := by
        rw [← Real.mul_rpow (by positivity) (norm_nonneg y)]
        exact Real.rpow_le_rpow (norm_nonneg _) h2 hδ.le
      have h4 : 0 ≤ M * w (x - y) := mul_nonneg hM0 (hw0 _)
      calc |L n (x - y)| * |φ x| ≤ ((1 / δ) * ((R + 1) ^ δ * ‖y‖ ^ δ)) * |φ x| := by
            gcongr; exact h1.trans (by gcongr)
        _ ≤ _ := by linarith
  calc ∫ x, |L n (x - y) * φ x|
      ≤ ∫ x, (M * w (x - y) + (1 / δ) * (R + 1) ^ δ * ‖y‖ ^ δ * |φ x|) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hbi (ae_of_all _ hle)
    _ = M * (∫ z, w z) + (1 / δ) * (R + 1) ^ δ * ‖y‖ ^ δ * ∫ x, |φ x| := by
        rw [integral_add ((hwi.comp_sub_right y).const_mul M) (hφi.const_mul _),
          integral_const_mul, integral_const_mul, integral_sub_right_eq_self w y]
    _ ≤ _ := by
        have := mul_nonneg hM0 hW
        nlinarith

noncomputable def bd {n : ℕ} (δ : ℝ) (y : Space n) : ℝ :=
  if ‖y‖ ≤ 1 then ‖y‖ ^ (2 : ℝ) else ‖y‖ ^ δ

lemma bd_nonneg {n : ℕ} (δ : ℝ) (y : Space n) : 0 ≤ bd δ y := by
  unfold bd; split_ifs <;> positivity

lemma B_bound (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (h : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space n, ∫ x, |L n x * sd φ x y| ≤ C * bd δ y := by
  have hc := h.continuous
  obtain ⟨C0, hC0, h0⟩ := sd_le h hs
  obtain ⟨C1, hC1, h1⟩ := shift_bound n hn hc hs hδ
  obtain ⟨R, hR, hKR⟩ := hs.isCompact.isBounded.subset_ball_lt 0 0
  have hout : ∀ z : Space n, R ≤ ‖z‖ → φ z = 0 := by
    intro z hz
    by_contra hne
    have := hKR (subset_tsupport φ hne)
    simp at this; linarith
  set A := ∫ x in Metric.ball (0 : Space n) (R + 1), |L n x| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  set B := ∫ x, |L n x * φ x| with hB
  have hB0 : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C0 * A + (B + 2 * C1), by positivity, fun y => ?_⟩
  unfold bd
  split_ifs with hy
  · have hle : ∀ x, |L n x * sd φ x y| ≤
        (Metric.ball (0 : Space n) (R + 1)).indicator (fun x => C0 * ‖y‖ ^ 2 * |L n x|) x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Space n) (R + 1)
      · rw [indicator_of_mem hx, abs_mul, mul_comm]
        gcongr
        exact h0 x y
      · rw [indicator_of_notMem hx]
        have hx' : R + 1 ≤ ‖x‖ := by simpa using hx
        have e1 := hout x (by linarith)
        have e2 := hout (x + y) (by
          have := norm_sub_le (x + y) y
          rw [add_sub_cancel_right] at this; linarith)
        have e3 := hout (x - y) (by
          have := norm_add_le (x - y) y
          rw [sub_add_cancel] at this; linarith)
        simp [sd, e1, e2, e3]
    have hi : Integrable ((Metric.ball (0 : Space n) (R + 1)).indicator
        (fun x => C0 * ‖y‖ ^ 2 * |L n x|)) :=
      (integrable_indicator_iff measurableSet_ball).2
        ((integrableOn_L_ball n hn (by linarith)).abs.const_mul _)
    have := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (L n x * sd φ x y)) hi
      (ae_of_all _ hle)
    rw [integral_indicator measurableSet_ball, integral_const_mul] at this
    rw [Real.rpow_two]
    have h3 : 0 ≤ (B + 2 * C1) * ‖y‖ ^ 2 := by positivity
    linarith
  · push Not at hy
    have hyδ : 1 ≤ ‖y‖ ^ δ := Real.one_le_rpow hy.le hδ.le
    have a0 : Integrable (fun x => |L n x * φ x|) := by
      simpa using (mul_L_shift_integrable n hn hc hs 0).abs
    have a1 := (mul_L_shift_integrable n hn hc hs y).abs
    have a2 := (mul_L_shift_integrable n hn hc hs (-y)).abs
    have k1 := h1 y hy.le
    have k2 := h1 (-y) (by rw [norm_neg]; exact hy.le)
    rw [norm_neg] at k2
    have hle : ∀ x, |L n x * sd φ x y| ≤
        |L n x * φ x| + (|L n x * φ (x + y)| + |L n x * φ (x + -y)|) := by
      intro x
      have e : L n x * sd φ x y = L n x * φ x + (-(L n x * φ (x + y)) / 2 +
        -(L n x * φ (x + -y)) / 2) := by simp only [sd, sub_eq_add_neg]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
      rw [abs_div, abs_div, abs_neg, abs_neg, abs_two]
      have := abs_nonneg (L n x * φ (x + y))
      have := abs_nonneg (L n x * φ (x + -y))
      linarith
    have a12 : Integrable (fun x => |L n x * φ (x + y)| + |L n x * φ (x + -y)|) := a1.add a2
    have := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (L n x * sd φ x y))
      (a0.add a12) (ae_of_all _ hle)
    refine this.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add a0 a12, integral_add a1 a2]
    have h3 : 0 ≤ C0 * A * ‖y‖ ^ δ := by positivity
    have h4 : 0 ≤ C1 * ‖y‖ ^ δ := by positivity
    nlinarith

-- Fubini

lemma ae_ne_zero' (n : ℕ) (hn : 0 < n) : ∀ᵐ x : Space n, x ≠ 0 := by
  have := nontrivial_space n hn
  simp only [ae_iff, not_not]
  exact measure_singleton (0 : Space n)

lemma bd_measurable (n : ℕ) (δ : ℝ) : Measurable (bd δ : Space n → ℝ) := by
  unfold bd
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    (continuous_norm.measurable.pow_const _) (continuous_norm.measurable.pow_const _)

lemma bd_integrable (n : ℕ) (hn : 0 < n) {s δ : ℝ} (hδs : δ < s) (hs2 : s < 2) :
    Integrable (fun y : Space n => bd δ y / ‖y‖ ^ ((n : ℝ) + s)) := by
  have m1 : MeasurableSet {y : Space n | ‖y‖ ≤ 1} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have m2 : MeasurableSet {y : Space n | 1 < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have i1 : IntegrableOn (fun y : Space n => ‖y‖ ^ (2 - ((n : ℝ) + s))) {y : Space n | ‖y‖ ≤ 1} :=
    (integrableOn_norm_rpow_ball n hn (R := 2) (by linarith) two_pos).mono_set (fun y hy => by
      have hy' : ‖y‖ ≤ 1 := hy
      simp only [Metric.mem_ball, dist_zero_right]; linarith)
  have i2 : IntegrableOn (fun y : Space n => ‖y‖ ^ (δ - ((n : ℝ) + s))) {y : Space n | 1 < ‖y‖} :=
    integrableOn_norm_rpow_Ioi n hn (by linarith) one_pos
  refine (((integrable_indicator_iff m1).2 i1).add ((integrable_indicator_iff m2).2 i2)).congr ?_
  filter_upwards [ae_ne_zero' n hn] with y hy
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  simp only [Pi.add_apply, bd]
  by_cases h : ‖y‖ ≤ 1
  · rw [indicator_of_mem (show y ∈ {y : Space n | ‖y‖ ≤ 1} from h),
      indicator_of_notMem (show y ∉ {y : Space n | 1 < ‖y‖} from not_lt.mpr h), if_pos h,
      add_zero, Real.rpow_sub hy0]
  · rw [indicator_of_notMem (show y ∉ {y : Space n | ‖y‖ ≤ 1} from h),
      indicator_of_mem (show y ∈ {y : Space n | 1 < ‖y‖} from not_le.mp h), if_neg h,
      zero_add, Real.rpow_sub hy0]

lemma sd_meas {n : ℕ} {u : Space n → ℝ} (hu : Measurable u) :
    Measurable (fun p : Space n × Space n => sd u p.1 p.2) := by
  unfold sd
  exact (hu.comp measurable_fst).sub (((hu.comp (measurable_fst.add measurable_snd)).add
    (hu.comp (measurable_fst.sub measurable_snd))).div_const 2)

lemma F1 (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (h : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (fun p : Space n × Space n => L n p.1 * sd φ p.1 p.2 / ‖p.2‖ ^ ((n : ℝ) + s))
      (volume.prod volume) := by
  have hm : Measurable (fun p : Space n × Space n =>
      L n p.1 * sd φ p.1 p.2 / ‖p.2‖ ^ ((n : ℝ) + s)) :=
    (((L_measurable n).comp measurable_fst).mul (sd_meas h.continuous.measurable)).div
      ((continuous_norm.measurable.comp measurable_snd).pow_const _)
  obtain ⟨C, hC, hB⟩ := B_bound n hn h hs (δ := s / 2) (by linarith)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y => (dual n hn h.continuous hs y).1.div_const (‖y‖ ^ ((n : ℝ) + s)), ?_⟩
  refine ((bd_integrable n hn (δ := s / 2) (by linarith) hs2).const_mul C).mono'
    hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hp : 0 ≤ ‖y‖ ^ ((n : ℝ) + s) := by positivity
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg hp]
  rw [integral_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hB y) hp

lemma swap1 (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (h : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫ x, L n x * fractionalLaplacian n s φ x =
      normalization n s * ∫ y, (∫ x, φ x * sd (L n) x y) / ‖y‖ ^ ((n : ℝ) + s) := by
  have e : ∀ x, L n x * fractionalLaplacian n s φ x =
      normalization n s * ∫ y, L n x * sd φ x y / ‖y‖ ^ ((n : ℝ) + s) := by
    intro x
    unfold fractionalLaplacian
    rw [mul_left_comm, ← integral_const_mul]
    simp only [sd, mul_div_assoc]
  simp only [e]
  rw [integral_const_mul]
  have := integral_integral_swap
    (f := fun x y => L n x * sd φ x y / ‖y‖ ^ ((n : ℝ) + s)) (F1 n hn h hs hs0 hs2)
  rw [this]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [integral_div, (dual n hn h.continuous hs y).2.2]

lemma F2 (n : ℕ) (hn : 0 < n) {ψ : Space n → ℝ} (hψ : Measurable ψ)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hi : Integrable (fun x => ψ x / ‖x‖ ^ s)) :
    normalization n s * ∫ y, (∫ x, ψ x * sd (L n) x y) / ‖y‖ ^ ((n : ℝ) + s) =
      coefficient n s * ∫ x, ψ x / ‖x‖ ^ s := by
  have hm : Measurable (fun p : Space n × Space n => ψ p.1 * symKernel n s p.1 p.2) := by
    simp only [symKernel_eq_sd]
    exact (hψ.comp measurable_fst).mul ((sd_meas (L_measurable n)).div
      ((continuous_norm.measurable.comp measurable_snd).pow_const _))
  have hF : Integrable (fun p : Space n × Space n => ψ p.1 * symKernel n s p.1 p.2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_ne_zero' n hn] with x hx
      exact (symKernel_integrable n hn s hs0 hs2 x hx).const_mul _
    · refine (hi.norm.const_mul (∫ y, |symKernel n s (e0 n hn) y|)).congr ?_
      filter_upwards [ae_ne_zero' n hn] with x hx
      simp only [norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul, integral_abs_symKernel_eq n hn s x hx, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ s), Real.rpow_neg (norm_nonneg x)]
      ring
  have e1 : ∫ y, (∫ x, ψ x * sd (L n) x y) / ‖y‖ ^ ((n : ℝ) + s) =
      ∫ y, ∫ x, ψ x * symKernel n s x y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [symKernel_eq_sd, ← mul_div_assoc]
    rw [integral_div]
  rw [e1, ← integral_integral_swap (f := fun x y => ψ x * symKernel n s x y) hF,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero' n hn] with x hx
  rw [integral_const_mul, mul_left_comm, symKernel_value n hn s hs0 hs2 x hx]
  ring

lemma div_integrable (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) {s : ℝ} (hsn : s < n) :
    Integrable (fun x => φ x / ‖x‖ ^ s) := by
  have hl : LocallyIntegrable (fun x : Space n => ‖x‖ ^ (-s)) :=
    locallyIntegrable_of_ball fun R hR => integrableOn_norm_rpow_ball n hn (by linarith) hR
  refine (hl.integrable_smul_left_of_hasCompactSupport hc hs).congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]

lemma part2 (n : ℕ) (hn : 0 < n) {φ : Space n → ℝ} (h : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hsn : s < n) :
    ∫ x, L n x * fractionalLaplacian n s φ x = coefficient n s * ∫ x, φ x / ‖x‖ ^ s := by
  rw [swap1 n hn h hs hs0 hs2, F2 n hn h.continuous.measurable hs0 hs2
    (div_integrable n hn h.continuous hs hsn)]

-- One dimension

noncomputable def T1 : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

lemma int_T (g : Space 1 → ℝ) : ∫ x, g x = ∫ t, g (T1 t) :=
  (T1.measurePreserving.integral_comp T1.toHomeomorph.measurableEmbedding g).symm

lemma sdL_ball (n : ℕ) (hn : 0 < n) (y : Space n) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => sd (L n) x y) (Metric.ball (0 : Space n) R) := by
  have hc : Continuous (fun x : Space n => max 0 (min 1 (R + 1 - ‖x‖))) := by fun_prop
  have hs : HasCompactSupport (fun x : Space n => max 0 (min 1 (R + 1 - ‖x‖))) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R + 1)) fun x hx => ?_
    have : R + 1 < ‖x‖ := by simpa using hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine (dual n hn hc hs y).2.1.integrableOn.congr_fun (fun x hx => ?_) measurableSet_ball
  have : ‖x‖ < R := by simpa using hx
  simp only
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]

lemma sdL_far {n : ℕ} (x y : Space n) (hy0 : 0 < ‖y‖) (hx1 : 2 * ‖y‖ ≤ ‖x‖) :
    ‖sd (L n) x y‖ ≤ 50 * ‖y‖ ^ 2 * ‖x‖ ^ (-2 : ℝ) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have h := abs_sym_log_diff_le x y (norm_pos_iff.mp hx0) (by linarith)
  have e : sd (L n) x y = (2 * Real.log ‖x‖ - Real.log ‖x + y‖ - Real.log ‖x - y‖) / 2 := by
    simp only [sd, L]; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_two, Real.rpow_neg hx0.le, Real.rpow_two]
  have h' : 100 / ‖x‖ ^ 2 * ‖y‖ ^ 2 = 2 * (50 * ‖y‖ ^ 2 * (‖x‖ ^ 2)⁻¹) := by
    rw [div_eq_mul_inv]; ring
  rw [h'] at h
  linarith

lemma sdL_integrable' (n : ℕ) (hn : 0 < n) (hn2 : (n : ℝ) < 2) (y : Space n) :
    Integrable (fun x => sd (L n) x y) := by
  by_cases hy : y = 0
  · have : (fun x : Space n => sd (L n) x y) = fun _ => 0 := by
      ext x; simp only [sd, hy, add_zero, sub_zero]; ring
    rw [this]; exact integrable_zero _ _ _
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have i0 : IntegrableOn (fun x : Space n => ‖x‖ ^ (-2 : ℝ)) {x : Space n | ‖y‖ < ‖x‖} :=
    integrableOn_norm_rpow_Ioi n hn (by linarith) hy0
  have i1 : IntegrableOn (fun x : Space n => ‖x‖ ^ (-2 : ℝ))
      (Metric.ball (0 : Space n) (2 * ‖y‖))ᶜ := i0.mono_set (fun x hx => by
    have : 2 * ‖y‖ ≤ ‖x‖ := by simpa using hx
    change ‖y‖ < ‖x‖; linarith)
  have hm : Measurable (fun x => sd (L n) x y) := by
    unfold sd
    exact (L_measurable n).sub ((((L_measurable n).comp (measurable_add_const y)).add
      ((L_measurable n).comp (measurable_sub_const y))).div_const 2)
  have i2 : IntegrableOn (fun x => sd (L n) x y) (Metric.ball (0 : Space n) (2 * ‖y‖))ᶜ := by
    refine Integrable.mono' (Integrable.const_mul i1 (50 * ‖y‖ ^ 2)) hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun x hx => ?_)
    exact sdL_far x y hy0 (by simpa using hx)
  have i3 := (sdL_ball n hn y (R := 2 * ‖y‖) (by linarith)).union i2
  rwa [union_compl_self, integrableOn_univ] at i3

lemma sdL_integrable (y : Space 1) : Integrable (fun x => sd (L 1) x y) :=
  sdL_integrable' 1 one_pos (by norm_num) y

lemma real_zero (a : ℝ)
    (hi : Integrable (fun t : ℝ => Real.log t - (Real.log (t + a) + Real.log (t - a)) / 2)) :
    ∫ t : ℝ, (Real.log t - (Real.log (t + a) + Real.log (t - a)) / 2) = 0 := by
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique h1 ?_
  have k : ∀ b : ℝ, Tendsto (fun R : ℝ => (R + b) * Real.log (1 + b / R)) atTop (𝓝 b) := by
    intro b
    have k1 := Real.tendsto_mul_log_one_add_div_atTop b
    have k2 : Tendsto (fun R : ℝ => Real.log (1 + b / R)) atTop (𝓝 0) := by
      have : Tendsto (fun R : ℝ => 1 + b / R) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at this
      simpa using this.log one_ne_zero
    have := k1.add (k2.const_mul b)
    rw [mul_zero, add_zero] at this
    refine this.congr fun R => ?_
    ring
  have k3 := ((k a).add (k (-a))).neg
  rw [add_neg_cancel, neg_zero] at k3
  refine k3.congr' ?_
  filter_upwards [eventually_gt_atTop |a|] with R hR
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg a) hR
  have ha1 := (abs_lt.mp hR).1
  have ha2 := (abs_lt.mp hR).2
  have i0 : IntervalIntegrable Real.log volume (-R) R := intervalIntegral.intervalIntegrable_log'
  have i1 : IntervalIntegrable (fun t => Real.log (t + a)) volume (-R) R := by
    have : IntervalIntegrable Real.log volume (-R + a) (R + a) :=
      intervalIntegral.intervalIntegrable_log'
    simpa using this.comp_add_right a
  have i2 : IntervalIntegrable (fun t => Real.log (t - a)) volume (-R) R := by
    have : IntervalIntegrable Real.log volume (-R - a) (R - a) :=
      intervalIntegral.intervalIntegrable_log'
    simpa using this.comp_sub_right a
  simp only [id]
  rw [intervalIntegral.integral_sub i0 ((i1.add i2).div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_comp_add_right (fun t => Real.log t),
    intervalIntegral.integral_comp_sub_right (fun t => Real.log t),
    integral_log, integral_log, integral_log]
  have l1 : Real.log (1 + a / R) = Real.log (R + a) - Real.log R := by
    rw [← Real.log_div (by linarith) hR0.ne']; congr 1; field_simp
  have l2 : Real.log (1 + -a / R) = Real.log (R - a) - Real.log R := by
    rw [← Real.log_div (by linarith) hR0.ne']; congr 1; field_simp; ring
  have l3 : Real.log (-R) = Real.log R := Real.log_neg_eq_log R
  have l4 : Real.log (-R + a) = Real.log (R - a) := by
    rw [← Real.log_neg_eq_log]; congr 1; ring
  have l5 : Real.log (-R - a) = Real.log (R + a) := by
    rw [← Real.log_neg_eq_log]; congr 1; ring
  rw [l1, l2, l3, l4, l5]
  ring

lemma sdL_integral (y : Space 1) : ∫ x, sd (L 1) x y = 0 := by
  obtain ⟨a, rfl⟩ := T1.surjective y
  have e : ∀ t, sd (L 1) (T1 t) (T1 a) =
      Real.log t - (Real.log (t + a) + Real.log (t - a)) / 2 := by
    intro t
    simp only [sd, L, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      Real.log_abs]
  have hi := (T1.measurePreserving.integrable_comp_emb T1.toHomeomorph.measurableEmbedding).2
    (sdL_integrable (T1 a))
  rw [int_T]
  simp only [e]
  refine real_zero a (hi.congr (ae_of_all _ fun t => ?_))
  exact e t

lemma lip0 {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |φ x - φ 0| ≤ K * ‖x‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs h two_ne_zero
  refine ⟨K, K.2, fun x => ?_⟩
  have := hK.dist_le_mul x 0
  rwa [Real.dist_eq, dist_zero_right] at this

lemma part3_gt {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫ x, L 1 x * fractionalLaplacian 1 s φ x =
      coefficient 1 s * ∫ x, (φ x - φ 0) / ‖x‖ ^ s := by
  have hs0 : 0 < s := by linarith
  have hm : Measurable (fun x => φ x - φ 0) := h.continuous.measurable.sub_const _
  have hi : Integrable (fun x => (φ x - φ 0) / ‖x‖ ^ s) := by
    obtain ⟨K, hK, hKb⟩ := lip0 h hs
    obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous h.continuous
    have hmm : Measurable (fun x : Space 1 => (φ x - φ 0) / ‖x‖ ^ s) :=
      hm.div (continuous_norm.measurable.pow_const _)
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space 1) 1), integrableOn_union]
    constructor
    · refine ((integrableOn_norm_rpow_ball 1 one_pos (a := 1 - s) (R := 1)
        (by norm_num; linarith) one_pos).const_mul K).mono' hmm.aestronglyMeasurable ?_
      refine (ae_restrict_of_ae (ae_ne_zero' 1 one_pos)).mono fun x hx => ?_
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hp : 0 < ‖x‖ ^ s := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, Real.rpow_sub hx0, Real.rpow_one,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hKb x) hp.le
    · have i0 : IntegrableOn (fun x : Space 1 => ‖x‖ ^ (-s)) {x : Space 1 | 1 / 2 < ‖x‖} :=
        integrableOn_norm_rpow_Ioi 1 one_pos (by norm_num; linarith) (by norm_num)
      have i1 : IntegrableOn (fun x : Space 1 => ‖x‖ ^ (-s))
          (Metric.ball (0 : Space 1) 1)ᶜ := i0.mono_set (fun x hx => by
        have : 1 ≤ ‖x‖ := by simpa using hx
        change 1 / 2 < ‖x‖; linarith)
      refine (Integrable.const_mul i1 (M + M)).mono' hmm.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      · have hp : 0 ≤ ‖x‖ ^ s := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hp, Real.rpow_neg (norm_nonneg x),
          ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hp
        exact (abs_sub _ _).trans (add_le_add (hM x) (hM 0))
  rw [swap1 1 one_pos h hs hs0 hs2, ← F2 1 one_pos hm hs0 hs2 hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [sub_mul]
  rw [integral_sub (dual 1 one_pos h.continuous hs y).2.1 ((sdL_integrable y).const_mul _),
    integral_const_mul, sdL_integral, mul_zero, sub_zero]

-- The critical order in dimension one

lemma ball_vol : (volume : Measure (Space 1)).real (Metric.ball 0 1) = 2 := by
  have h := T1.measurePreserving.measureReal_preimage
    (measurableSet_ball (x := (0 : Space 1)) (ε := 1)).nullMeasurableSet
  rw [← h]
  have e : T1 ⁻¹' (Metric.ball (0 : Space 1) 1) = Metric.ball (0 : ℝ) 1 := by
    ext t; simp
  rw [e, measureReal_def, Real.volume_ball]
  norm_num

lemma ball_int {s : ℝ} (hs1 : s < 1) :
    ∫ x, (Metric.ball (0 : Space 1) 1).indicator (fun x => 1 / ‖x‖ ^ s) x = 2 / (1 - s) := by
  have := nontrivial_space 1 one_pos
  have e : (Metric.ball (0 : Space 1) 1).indicator (fun x => 1 / ‖x‖ ^ s) =
      fun x => (Iio (1 : ℝ)).indicator (fun r => r ^ (-s)) ‖x‖ := by
    ext x
    by_cases hx : ‖x‖ < 1
    · rw [indicator_of_mem (by simpa using hx), indicator_of_mem (mem_Iio.mpr hx),
        Real.rpow_neg (norm_nonneg x), one_div]
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx)]
  rw [e, integral_fun_norm_addHaar volume, finrank_space, ball_vol]
  simp only [Nat.sub_self, pow_zero, one_smul]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith)]
  rw [smul_eq_mul, show -s + 1 = 1 - s by ring]
  ring

lemma Q_bound {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∃ W : ℝ, ∀ s : ℝ, 0 < s → s < 1 →
      |(∫ x, φ x / ‖x‖ ^ s) - φ 0 * (2 / (1 - s))| ≤ W := by
  obtain ⟨K, hK, hKb⟩ := lip0 h hs
  have hφi : Integrable (fun x => |φ x|) := (h.continuous.integrable_of_hasCompactSupport hs).abs
  have hci : Integrable ((Metric.ball (0 : Space 1) 1).indicator (fun _ => K)) :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  refine ⟨∫ x, ((Metric.ball (0 : Space 1) 1).indicator (fun _ => K) x + |φ x|),
    fun s hs0 hs1 => ?_⟩
  have i1 := div_integrable 1 one_pos h.continuous hs (s := s) (by simpa using hs1)
  have i2 : Integrable ((Metric.ball (0 : Space 1) 1).indicator (fun x => 1 / ‖x‖ ^ s)) := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    refine (integrableOn_norm_rpow_ball 1 one_pos (a := -s) (by norm_num; linarith)
      one_pos).congr_fun (fun x _ => ?_) measurableSet_ball
    simp only [Real.rpow_neg (norm_nonneg x), one_div]
  rw [← ball_int hs1, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hci.add hφi) ?_
  filter_upwards [ae_ne_zero' 1 one_pos] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : 0 < ‖x‖ ^ s := by positivity
  by_cases hb : ‖x‖ < 1
  · have hb' : x ∈ Metric.ball (0 : Space 1) 1 := by simpa using hb
    rw [indicator_of_mem hb', indicator_of_mem hb', Real.norm_eq_abs,
      show φ x / ‖x‖ ^ s - φ 0 * (1 / ‖x‖ ^ s) = (φ x - φ 0) / ‖x‖ ^ s by ring, abs_div,
      abs_of_pos hp]
    have h1 : ‖x‖ ≤ ‖x‖ ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hb.le hs1.le
    have h2 : |φ x - φ 0| / ‖x‖ ^ s ≤ K := by
      rw [div_le_iff₀ hp]
      exact (hKb x).trans (by gcongr)
    linarith [abs_nonneg (φ x)]
  · have hb' : x ∉ Metric.ball (0 : Space 1) 1 := by simpa using hb
    rw [indicator_of_notMem hb', indicator_of_notMem hb', mul_zero, sub_zero, zero_add,
      Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) (Real.one_le_rpow (not_lt.mp hb) hs0.le)

lemma Gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma Gamma_comp {f : ℝ → ℝ} (hf : Continuous f) (h1 : 0 < f 1) :
    Tendsto (fun s => Real.Gamma (f s)) (𝓝[<] 1) (𝓝 (Real.Gamma (f 1))) :=
  ((Gamma_cont h1).tendsto.comp hf.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

lemma two_pow_tendsto :
    Tendsto (fun s : ℝ => (2 : ℝ) ^ (s - 1)) (𝓝[<] 1) (𝓝 ((2 : ℝ) ^ ((1 : ℝ) - 1))) := by
  have : Continuous (fun s : ℝ => (2 : ℝ) ^ (s - 1)) :=
    (Real.continuous_const_rpow two_ne_zero).comp (continuous_id.sub continuous_const)
  exact (this.tendsto 1).mono_left nhdsWithin_le_nhds

lemma normalization_tendsto :
    Tendsto (fun s => normalization 1 s) (𝓝[<] 1) (𝓝 (normalization 1 1)) := by
  unfold normalization
  have a1 : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have a2 := Gamma_comp (f := fun s => (((1 : ℕ) : ℝ) + s) / 2) (by fun_prop) (by norm_num)
  have a3 := Gamma_comp (f := fun s => 1 - s / 2) (by fun_prop) (by norm_num)
  refine ((a1.mul two_pow_tendsto).mul a2).div (a3.const_mul _) ?_
  have : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

lemma coefficient_eq {s : ℝ} (hs1 : s < 1) :
    coefficient 1 s = -((2 : ℝ) ^ (s - 1) * Real.Gamma (1 / 2) * Real.Gamma (s / 2) /
      Real.Gamma ((3 - s) / 2)) * ((1 - s) / 2) := by
  have hne : (1 - s) / 2 ≠ 0 := by
    have : 0 < 1 - s := by linarith
    positivity
  have h1 : Real.Gamma ((3 - s) / 2) = (1 - s) / 2 * Real.Gamma ((1 - s) / 2) := by
    rw [← Real.Gamma_add_one hne]; congr 1; ring
  have h2 : Real.Gamma ((1 - s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : 1 - s ≠ 0 := by linarith
  simp only [coefficient, Nat.cast_one]
  rw [h1]
  field_simp

lemma rhs_tendsto {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun s => coefficient 1 s * ∫ x, φ x / ‖x‖ ^ s) (𝓝[<] 1) (𝓝 (-(Real.pi * φ 0))) := by
  obtain ⟨W, hW⟩ := Q_bound h hs
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  have q : Tendsto (fun s : ℝ => (1 - s) / 2 * ∫ x, φ x / ‖x‖ ^ s) (𝓝[<] 1) (𝓝 (φ 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun s : ℝ => (1 - s) / 2 * W) (𝓝[<] 1) (𝓝 0) := by
      have c : Continuous (fun s : ℝ => (1 - s) / 2 * W) := by fun_prop
      have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [hIoo] with s hs'
    have h1 : 0 < 1 - s := by linarith [hs'.2]
    have e : (1 - s) / 2 * (∫ x, φ x / ‖x‖ ^ s) - φ 0 =
        (1 - s) / 2 * ((∫ x, φ x / ‖x‖ ^ s) - φ 0 * (2 / (1 - s))) := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 - s) / 2)]
    exact mul_le_mul_of_nonneg_left (hW s hs'.1 hs'.2) (by positivity)
  have a2 := Gamma_comp (f := fun s => s / 2) (by fun_prop) (by norm_num)
  have a3 := Gamma_comp (f := fun s => (3 - s) / 2) (by fun_prop) (by norm_num)
  have hg : Real.Gamma ((3 - 1) / 2) = 1 := by norm_num
  have p := (((two_pow_tendsto.mul_const (Real.Gamma (1 / 2))).mul a2).div a3
    (by rw [hg]; exact one_ne_zero)).neg.mul q
  have e : -((2 : ℝ) ^ ((1 : ℝ) - 1) * Real.Gamma (1 / 2) * Real.Gamma (1 / 2) /
      Real.Gamma ((3 - 1) / 2)) * φ 0 = -(Real.pi * φ 0) := by
    rw [hg, sub_self, Real.rpow_zero, Real.Gamma_one_half_eq, one_mul,
      Real.mul_self_sqrt Real.pi_pos.le]
    ring
  rw [← e]
  refine p.congr' ?_
  filter_upwards [hIoo] with s hs'
  rw [coefficient_eq hs'.2]
  simp only [Pi.div_apply]
  ring

lemma lhs_tendsto {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun s : ℝ => normalization 1 s *
        ∫ y, (∫ x, φ x * sd (L 1) x y) / ‖y‖ ^ (((1 : ℕ) : ℝ) + s)) (𝓝[<] 1)
      (𝓝 (normalization 1 1 *
        ∫ y, (∫ x, φ x * sd (L 1) x y) / ‖y‖ ^ (((1 : ℕ) : ℝ) + 1))) := by
  refine normalization_tendsto.mul ?_
  obtain ⟨C, hC, hB⟩ := B_bound 1 one_pos h hs (δ := 1 / 2) (by norm_num)
  have hH : ∀ y, |∫ x, φ x * sd (L 1) x y| ≤ C * bd (1 / 2) y := fun y => by
    rw [← (dual 1 one_pos h.continuous hs y).2.2]
    exact (abs_integral_le_integral_abs).trans (hB y)
  have hIoo : Ioo (3 / 4 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hbi : Integrable (fun y : Space 1 =>
      C * (bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 3 / 4) + bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 1))) :=
    ((bd_integrable 1 one_pos (by norm_num) (by norm_num)).add
      (bd_integrable 1 one_pos (by norm_num) (by norm_num))).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbi ?_
  · filter_upwards [hIoo] with s hs'
    have := (F1 1 one_pos h hs (s := s) (by linarith [hs'.1]) (by linarith [hs'.2])).integral_prod_right
    refine this.aestronglyMeasurable.congr (ae_of_all _ fun y => ?_)
    simp only
    rw [integral_div, (dual 1 one_pos h.continuous hs y).2.2]
  · filter_upwards [hIoo] with s hs'
    filter_upwards [ae_ne_zero' 1 one_pos] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have p0 : 0 < ‖y‖ ^ (((1 : ℕ) : ℝ) + s) := by positivity
    have p1 : 0 < ‖y‖ ^ (((1 : ℕ) : ℝ) + 3 / 4) := by positivity
    have p2 : 0 < ‖y‖ ^ (((1 : ℕ) : ℝ) + 1) := by positivity
    have b0 := bd_nonneg (1 / 2) y
    rw [Real.norm_eq_abs, abs_div, abs_of_pos p0]
    have k : bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + s) ≤
        bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 3 / 4) + bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 1) := by
      rcases le_total ‖y‖ 1 with h1 | h1
      · have := div_le_div_of_nonneg_left b0 p2 (Real.rpow_le_rpow_of_exponent_ge hy0 h1
          (by linarith [hs'.2] : ((1 : ℕ) : ℝ) + s ≤ ((1 : ℕ) : ℝ) + 1))
        have : 0 ≤ bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 3 / 4) := by positivity
        linarith
      · have := div_le_div_of_nonneg_left b0 p1 (Real.rpow_le_rpow_of_exponent_le h1
          (by linarith [hs'.1] : ((1 : ℕ) : ℝ) + 3 / 4 ≤ ((1 : ℕ) : ℝ) + s))
        have : 0 ≤ bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + 1) := by positivity
        linarith
    calc _ ≤ (C * bd (1 / 2) y) / ‖y‖ ^ (((1 : ℕ) : ℝ) + s) :=
          div_le_div_of_nonneg_right (hH y) p0.le
      _ = C * (bd (1 / 2) y / ‖y‖ ^ (((1 : ℕ) : ℝ) + s)) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left k hC
  · filter_upwards [ae_ne_zero' 1 one_pos] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have c : Continuous (fun s : ℝ => ‖y‖ ^ (((1 : ℕ) : ℝ) + s)) :=
      (Real.continuous_const_rpow hy0.ne').comp (continuous_const.add continuous_id)
    exact ((tendsto_const_nhds.div (c.tendsto 1) (by positivity))).mono_left nhdsWithin_le_nhds

lemma part3_eq {φ : Space 1 → ℝ} (h : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∫ x, L 1 x * fractionalLaplacian 1 1 φ x = -(Real.pi * φ 0) := by
  rw [swap1 1 one_pos h hs one_pos one_lt_two]
  refine tendsto_nhds_unique (lhs_tendsto h hs) ((rhs_tendsto h hs).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with s hs'
  rw [← part2 1 one_pos h hs hs'.1 (by linarith [hs'.2]) (by simpa using hs'.2),
    swap1 1 one_pos h hs hs'.1 (by linarith [hs'.2])]

lemma fL_transfer (φ : ℝ → ℝ) (s t : ℝ) :
    fractionalLaplacian 1 s φ t = fractionalLaplacian 1 s (fun x => φ (T1.symm x)) (T1 t) := by
  unfold fractionalLaplacian
  rw [int_T]
  simp only [← map_add, ← map_sub, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map]

lemma lhs_transfer (φ : ℝ → ℝ) (s : ℝ) :
    ∫ t, Real.log |t| * fractionalLaplacian 1 s φ t =
      ∫ x, L 1 x * fractionalLaplacian 1 s (fun x => φ (T1.symm x)) x := by
  rw [int_T]
  simp only [fL_transfer φ s, L, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

end OMA.P_mo_397681

theorem OMA.solution : type_of% @OMA.S_mo_397681.main := by
  refine ⟨fun n s hn hs0 hs2 x hx => ?_, fun n s hn hs0 hs2 hsn φ hφ hc => ?_,
    fun s hs1 hs2 φ hφ hc => ?_⟩
  · rw [← OMA.P_mo_397681.symKernel_value n hn s hs0 hs2 x hx]
    simp only [OMA.P_mo_397681.symKernel_eq_sd]
    rfl
  · exact OMA.P_mo_397681.part2 n hn (mod_cast contDiff_infty.mp hφ 2) hc hs0 hs2 hsn
  · have h2 : ContDiff ℝ 2 (fun x => φ (OMA.P_mo_397681.T1.symm x)) :=
      (show ContDiff ℝ 2 φ from mod_cast contDiff_infty.mp hφ 2).comp OMA.P_mo_397681.T1.symm.contDiff
    have hc2 : HasCompactSupport (fun x => φ (OMA.P_mo_397681.T1.symm x)) :=
      hc.comp_homeomorph OMA.P_mo_397681.T1.symm.toHomeomorph
    rw [OMA.P_mo_397681.lhs_transfer]
    split_ifs with h1
    · subst h1
      rw [OMA.P_mo_397681.part3_eq h2 hc2, map_zero]
    · rw [OMA.P_mo_397681.part3_gt h2 hc2 (lt_of_le_of_ne hs1 (Ne.symm h1)) hs2,
        OMA.P_mo_397681.int_T]
      simp only [LinearIsometryEquiv.symm_apply_apply, map_zero, LinearIsometryEquiv.norm_map,
        Real.norm_eq_abs]
