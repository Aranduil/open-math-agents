import OMAReductions.R_erdos_970_R2
import Mathlib
set_option maxHeartbeats 800000 in
section
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/

-- Step erdos-970.R1.H1.R1.H1: hypothesis H1 of reduction erdos-970.R1.H1.R1
-- Credit: @ptc-prover-bot
-- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0): the statement is the
-- input ErdosPrimeInputs.StrongChebyshev.theta_strong of OAI.Erdos970.
-- The effective prime number theorem below (zero-free region, explicit formula, de-smoothing) is adapted from
-- @nil-commits, Arithmetica4 (https://github.com/nil-commits/Arithmetica4, commit
-- 023f6441c22a9ca0db1670e351e8ac44f00555ea, Apache-2.0), via open-math-agents PR #4947 and the hilbert-db
-- module HilbertDB.EffectivePNT; comments removed, proofs unchanged.
noncomputable section
open Complex DirichletCharacter Filter Topology
open scoped ArithmeticFunction.vonMangoldt
namespace HilbertDB.RHDirect
theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n
theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
end HilbertDB.RHDirect
end
noncomputable section
open Complex DirichletCharacter Finset HilbertDB.RHDirect
open scoped ArithmeticFunction.vonMangoldt
namespace HilbertDB.RHDirect.Stage2DirichletAP
theorem isUnit_zmod_of_coprime {q a : ℕ} (hcop : Nat.Coprime a q) :
    IsUnit (a : ZMod q) :=
  (ZMod.isUnit_iff_coprime a q).mpr hcop
theorem principal_char_apply_nat {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases hcop : Nat.Coprime n q
  · simp [hcop, MulChar.one_apply (isUnit_zmod_of_coprime hcop)]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    simp [hcop, MulChar.map_nonunit _ hnu]
end HilbertDB.RHDirect.Stage2DirichletAP
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace HilbertDB.RHDirect.Stage3RealAnalyticLandau
theorem dirSeriesSummable_iff_real {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg hpos.le,
      div_eq_mul_inv]
def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]
theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm
theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring
theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring
theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring
theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt
theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS
theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring
theorem chebyshevPsi_eq_mathlib_psi (x : ℝ) :
    chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi Chebyshev.psi
  have hset : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp
theorem chebyshevPsi_le_six_mul {t : ℝ} (ht : 1 ≤ t) :
    chebyshevPsi t ≤ 6 * t := by
  rw [chebyshevPsi_eq_mathlib_psi]
  have h := Chebyshev.psi_le ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl4 : Real.log 4 ≤ 1.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h2 : 2 * Real.sqrt t * Real.log t ≤ 4 * t := by
    calc 2 * Real.sqrt t * Real.log t
        ≤ 2 * Real.sqrt t * (2 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * (Real.sqrt t * Real.sqrt t) := by ring
      _ = 4 * t := by rw [hsq]
  nlinarith
end HilbertDB.RHDirect.Stage3RealAnalyticLandau
end
noncomputable section
open Complex DirichletCharacter Finset HilbertDB.RHDirect
open scoped ArithmeticFunction.vonMangoldt
namespace HilbertDB.RHDirect.Stage3ZeroFreeRegion
def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s
def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]
theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (HilbertDB.RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm
theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (HilbertDB.RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm
lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring
theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring
lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre
lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]
theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp
theorem negLogDerivL_one_re_le_negLogDerivZeta_re {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine real_tsum_nonneg_of_complex (Summable.sub hsumZ hsum1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using hdiff
theorem three_four_one_zeta_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := three_four_one_negLogDerivL_re_nonneg χ hσ t
  have h2 := negLogDerivL_one_re_le_negLogDerivZeta_re (q := q) hσ
  linarith
theorem three_four_one_zeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := three_four_one_zeta_negLogDerivL_re_nonneg (1 : DirichletCharacter ℂ 1) hσ t
  have hL : ∀ s : ℂ, negLogDerivL (1 : DirichletCharacter ℂ 1) s = negLogDerivZeta s := fun s => by
    unfold negLogDerivL negLogDerivZeta
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [one_pow, hL, hL] at h
  exact h
end HilbertDB.RHDirect.Stage3ZeroFreeRegion
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace HilbertDB.RHDirect.Stage4ExplicitFormula
theorem integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [h1, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']
theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine (h2.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]
def cesaro1Integrand (y c t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
    (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
def perronKernel1Full (y c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaro1Integrand y c t
lemma norm_sq_vertical_eq (c t : ℝ) :
    ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]
lemma norm_cesaro1Integrand_le_inv_sq_add_sq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖cesaro1Integrand y c t‖ ≤ y ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
  unfold cesaro1Integrand
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  rw [hre]
  have hle : ‖(c : ℂ) + I * (t : ℂ)‖ ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    have hsq : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 := by
      have h1 : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := norm_sq_vertical_eq c t
      have h2 : ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        have : (c : ℂ) + 1 + I * (t : ℂ) = ((c + 1 : ℝ) : ℂ) + I * (t : ℂ) := by push_cast; ring
        rw [this, norm_sq_vertical_eq]
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + I * (t : ℂ)), norm_nonneg ((c : ℂ) + 1 + I * (t : ℂ))]
  have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hprod : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    calc c ^ 2 + t ^ 2 = ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + I * (t : ℂ)‖ := by
          rw [← sq, norm_sq_vertical_eq]
      _ ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hden_pos hprod
theorem continuous_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (cesaro1Integrand y c) := by
  unfold cesaro1Integrand
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) := by
    have hEq : (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) =
        fun t : ℝ => cexp (Complex.log (y : ℂ) * ((c : ℂ) + I * (t : ℂ))) :=
      funext fun t => Complex.cpow_def_of_ne_zero hyC _
    rw [hEq]; fun_prop
  refine hpow.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
theorem integrable_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (cesaro1Integrand y c) :=
  ((integrable_inv_sq_add_sq hc).const_mul (y ^ c)).mono'
    (continuous_cesaro1Integrand hy hc).aestronglyMeasurable
    (Eventually.of_forall (norm_cesaro1Integrand_le_inv_sq_add_sq hy hc))
set_option maxHeartbeats 2000000 in
theorem perronKernel1Full_eq_max {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    perronKernel1Full y c = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  let h : ℝ → ℂ := fun u =>
    ((Real.exp (-c * max u 0) - Real.exp (-(c + 1) * max u 0) : ℝ) : ℂ)
  have hh_cont : Continuous h := by
    dsimp only [h]; fun_prop
  have hh_le_zero : ∀ u ≤ (0 : ℝ), h u = 0 := by
    intro u hu
    simp [h, max_eq_right hu]
  have hh_pos : ∀ u : ℝ, 0 < u →
      h u = cexp (-(c : ℂ) * (u : ℂ)) - cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ)) := by
    intro u hu
    simp only [h, max_eq_left hu.le, Complex.ofReal_sub, Complex.ofReal_exp]
    push_cast
    rfl
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun u hu => (hh_le_zero u hu).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (fun u : ℝ => cexp (-(c : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp [hc]) 0
      have hi2 : IntegrableOn (fun u : ℝ => cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      exact (hi1.sub hi2).congr_fun (fun u hu => (hh_pos u hu).symm) measurableSet_Ioi
  have hf_eq : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
           ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have hsplit : ∫ u : ℝ, cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u =
        (∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) +
        (∫ u in Ioi (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
      have hint_all : Integrable (fun u : ℝ =>
          cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
        refine hh_int.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
        · exact ((by fun_prop : Continuous fun u : ℝ =>
            cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I)).smul hh_cont).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [hsplit]
    have hleft : ∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      rw [hh_le_zero u hu, smul_zero]
    rw [hleft, zero_add]
    set a₁ : ℂ := -((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    set a₂ : ℂ := -((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    have ha₁ : a₁.re < 0 := by simp [a₁, hc]
    have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
    have hcongr : Set.EqOn
        (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u)
        (fun u : ℝ => cexp (a₁ * (u : ℂ)) - cexp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [smul_eq_mul, hh_pos u hu, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have hinner : inner ℝ u ξ = u * ξ := by simp [mul_comm]
      rw [hinner]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_exp_mul_complex_Ioi ha₁ 0) (integrableOn_exp_mul_complex_Ioi ha₂ 0),
      integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne₁ : (c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hne₂ : (c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    dsimp only [a₁, a₂]
    field_simp [hne₁, hne₂]
    ring
  have hfh_int : Integrable (FourierTransform.fourier h) := by
    have hfun : FourierTransform.fourier h = fun ξ : ℝ =>
        1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
             ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hf_eq
    rw [hfun]
    have hdom : Integrable (fun ξ : ℝ => (c ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      (integrable_inv_sq_add_sq hc).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (fun ξ : ℝ =>
          1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
               ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))) := by
        refine continuous_const.div (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc (2 * Real.pi * ξ)
      simpa [cesaro1Integrand, Complex.one_cpow] using h0
  have hinv := hh_int.fourierInv_fourier_eq hfh_int (hh_cont.continuousAt (x := Real.log y))
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
      FourierTransform.fourier h ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    have hrew : (fun ξ : ℝ =>
        cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
          FourierTransform.fourier h ξ) =
        fun ξ : ℝ => (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi * ξ) := by
      funext ξ
      rw [hf_eq ξ, smul_eq_mul, mul_one_div]
      have hinner : inner ℝ ξ (Real.log y) = Real.log y * ξ := rfl
      rw [hinner]
      congr 2
      push_cast; ring
    rw [hrew]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi)
    rw [hcomp]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr h2pi), Complex.real_smul, Complex.ofReal_inv]
  rw [hsub] at hinv
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hmul := congrArg ((y : ℂ) ^ (c : ℂ) * ·) hinv
  have hLHS : (y : ℂ) ^ (c : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) =
      perronKernel1Full y c := by
    unfold perronKernel1Full
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    unfold cesaro1Integrand
    rw [mul_div_assoc', Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.ofReal_log hy.le, ← Complex.exp_add]
    congr 2; ring
  have hRHS : (y : ℂ) ^ (c : ℂ) * h (Real.log y) = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hy.le]
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hmax : max (1 - 1 / y) 0 = 1 - 1 / y := by
        rw [max_eq_left]
        have : 1 / y ≤ 1 := (div_le_one hy).mpr hy1
        linarith
      rw [hmax]
      dsimp only [h]
      rw [max_eq_left hlog_nn, ← Complex.ofReal_mul]
      congr 1
      have h1 : y ^ c * Real.exp (-c * Real.log y) = 1 := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -c * Real.log y = 0 := by ring
        rw [this, Real.exp_zero]
      have h2 : y ^ c * Real.exp (-(c + 1) * Real.log y) = 1 / y := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -(c + 1) * Real.log y = -Real.log y := by ring
        rw [this, Real.exp_neg, Real.exp_log hy, one_div]
      rw [mul_sub, h1, h2]
    · push Not at hy1
      have hlog_np : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
      have hmax : max (1 - 1 / y) 0 = 0 := by
        rw [max_eq_right]
        have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1.le
        linarith
      rw [hmax, hh_le_zero (Real.log y) hlog_np, mul_zero, Complex.ofReal_zero]
  rw [hLHS, hRHS] at hmul
  exact hmul
lemma integral_diff_Icc_tail {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, f t) - (∫ t : ℝ, f t) =
      -((∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)) := by
  have h1 : (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) = ∫ t in Iic T, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioc_eq_Iic (by linarith)]
  have h2 : (∫ t in Iic T, f t) + (∫ t in Ioi T, f t) = ∫ t : ℝ, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  linear_combination h1 + h2
lemma integral_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 2)⁻¹ = 1 / T := by
  have hcongr : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  have hpow : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  field_simp [hT.ne']
  ring
lemma integral_Iic_neg_eq_Ioi (g : ℝ → ℝ) (T : ℝ) :
    ∫ t in Iic (-T), g (-t) = ∫ t in Ioi T, g t := by
  rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self _ volume,
    ← MeasureTheory.integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : T ≤ t
  · have h1 : -t ∈ Iic (-T) := by simp [ht]
    have h2 : t ∈ Ici T := ht
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : -t ∉ Iic (-T) := by simp [ht]
    have h2 : t ∉ Ici T := ht
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
lemma chebyshevPsi_nonneg (x : ℝ) : 0 ≤ HilbertDB.RHDirect.chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
theorem chebyshevPsi_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    HilbertDB.RHDirect.chebyshevPsi x ≤ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi : HilbertDB.RHDirect.chebyshevPsi x = Chebyshev.psi x := by
    unfold HilbertDB.RHDirect.chebyshevPsi Chebyshev.psi
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
  rw [hpsi]
  have h1 := Chebyshev.psi_le hx
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h3 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith
set_option maxHeartbeats 2000000 in
theorem tsum_vonMangoldt_mul_rpow_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) ≤ 6 * c / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hsumm : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [div_nonneg (by positivity : 0 ≤ 6 * c) (by linarith : 0 ≤ c - 1)]
  · push Not at hN
    set M : ℕ := N - 1
    have hM1 : 1 ≤ M := by omega
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hrange : ∑ n ∈ Finset.range N, Λ n * (n : ℝ) ^ (-c) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      have hsub : Finset.range N = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      simp
    rw [hrange]
    have hab := Stage3RealAnalyticLandau.abel_summation_dirichlet (fun n => (Λ n : ℂ)) hMR (c : ℂ)
    have hre := congrArg Complex.re hab
    have hLHS : (∑ n ∈ Finset.Icc 1 ⌊(M : ℝ)⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-(c : ℂ))).re =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      rw [Nat.floor_natCast, Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hpow : (n : ℂ) ^ (-(c : ℂ)) = (((n : ℝ) ^ (-c) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]; simp
      rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hstep : ∀ t : ℝ, Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t =
        (HilbertDB.RHDirect.chebyshevPsi t : ℂ) := fun t => by
      unfold Stage3RealAnalyticLandau.stepSum HilbertDB.RHDirect.chebyshevPsi
      rw [Complex.ofReal_sum]
      have hsub : Finset.range (⌊t⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]; simp
    have hMpow : ((M : ℝ) : ℂ) ^ (-(c : ℂ)) = (((M : ℝ) ^ (-c) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith)]; simp
    have hint_re : (∫ t in (1 : ℝ)..(M : ℝ),
        Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1)).re =
        ∫ t in (1 : ℝ)..(M : ℝ), HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1) := by
      have hcongr : Set.EqOn
          (fun t : ℝ => Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1))
          (fun t : ℝ => ((HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1) : ℝ) : ℂ)) (Set.uIcc 1 M) := by
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le hMR] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [hstep t, Complex.ofReal_mul]
        congr 1
        rw [Complex.ofReal_cpow ht0.le]; simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hLHS, hstep M, hMpow, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_ofReal_mul, hint_re] at hre
    rw [hre]
    have hpsiM : HilbertDB.RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) ≤ 6 * (M : ℝ) ^ (1 - c) := by
      have h1 : HilbertDB.RHDirect.chebyshevPsi M ≤ 6 * (M : ℝ) := chebyshevPsi_le_six_mul hMR
      have hpow : (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 - c) := by
        calc (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-c) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ (1 + -c) := (Real.rpow_add (by linarith) _ _).symm
          _ = (M : ℝ) ^ (1 - c) := by rw [sub_eq_add_neg]
      calc HilbertDB.RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c)
          ≤ (6 * (M : ℝ)) * (M : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
        _ = 6 * ((M : ℝ) * (M : ℝ) ^ (-c)) := by ring
        _ = 6 * (M : ℝ) ^ (1 - c) := by rw [hpow]
    have hint_le : ∫ t in (1 : ℝ)..(M : ℝ), HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) := by
      have hint1 : IntervalIntegrable (fun t : ℝ => HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1))
          volume (1 : ℝ) M := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hMR).mpr ?_
        refine Integrable.mono'
          (integrableOn_const (C := 6 * (M : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hm : Measurable HilbertDB.RHDirect.chebyshevPsi := by
            have h : HilbertDB.RHDirect.chebyshevPsi =
                (fun k : ℕ => ∑ n ∈ Finset.range (k + 1), Λ n) ∘ Nat.floor := rfl
            rw [h]; exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
          exact (hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
          have ht1 : 1 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          have hpow_le : t ^ (-c - 1) ≤ 1 := by
            calc t ^ (-c - 1) ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
              _ = 1 := Real.rpow_zero t
          rw [Real.norm_of_nonneg (mul_nonneg (chebyshevPsi_nonneg t)
            (Real.rpow_nonneg ht0.le _))]
          calc HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1)
              ≤ HilbertDB.RHDirect.chebyshevPsi t * 1 :=
                mul_le_mul_of_nonneg_left hpow_le (chebyshevPsi_nonneg t)
            _ = HilbertDB.RHDirect.chebyshevPsi t := mul_one _
            _ ≤ 6 * t := chebyshevPsi_le_six_mul ht1
            _ ≤ 6 * (M : ℝ) := by linarith [ht.2]
      have hint2 : IntervalIntegrable (fun t : ℝ => 6 * t ^ (-c)) volume (1 : ℝ) M := by
        have hc_cont : ContinuousOn (fun t : ℝ => 6 * t ^ (-c)) (Set.uIcc 1 M) := by
          rw [Set.uIcc_of_le hMR]
          exact continuousOn_const.mul
            (continuousOn_id.rpow_const fun t ht => Or.inl (by simp; linarith [ht.1]))
        exact hc_cont.intervalIntegrable
      refine intervalIntegral.integral_mono_on hMR hint1 hint2 fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hpow : t * t ^ (-c - 1) = t ^ (-c) := by
        calc t * t ^ (-c - 1) = t ^ (1 : ℝ) * t ^ (-c - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (-c - 1)) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (-c) := by congr 1; ring
      calc HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1)
          ≤ (6 * t) * t ^ (-c - 1) :=
            mul_le_mul_of_nonneg_right (chebyshevPsi_le_six_mul ht.1) (Real.rpow_nonneg ht0.le _)
        _ = 6 * (t * t ^ (-c - 1)) := by ring
        _ = 6 * t ^ (-c) := by rw [hpow]
    have hint_eval : ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) =
        6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h => by
          rw [Set.uIcc_of_le hMR] at h; linarith [h.1]⟩)]
      rw [Real.one_rpow]
      have heq : -c + 1 = 1 - c := by ring
      rw [heq]
      field_simp [show c - 1 ≠ 0 by linarith, show 1 - c ≠ 0 by linarith]
      ring
    have hstep1 : HilbertDB.RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) +
        c * ∫ t in (1 : ℝ)..(M : ℝ), HilbertDB.RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) := by
      linarith [mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) hc0.le]
    have hstep2 : 6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) =
        6 * c / (c - 1) - 6 * (M : ℝ) ^ (1 - c) / (c - 1) := by
      field_simp [show c - 1 ≠ 0 by linarith]
      ring
    have hnn : 0 ≤ 6 * (M : ℝ) ^ (1 - c) / (c - 1) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
    linarith
def psi1Char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℂ) * χ n * ((max (x - (n : ℝ)) 0 : ℝ) : ℂ)
def truncatedPerronPsi1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T,
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
lemma psi1Char_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)))
      (psi1Char χ x) := by
  have hEq : ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if n = 0 then (0 : ℂ)
       else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ))) = psi1Char χ x := by
    unfold psi1Char
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [if_neg hn0, ← Complex.ofReal_mul]
      congr 2
      rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne', mul_zero]
  rw [← hEq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa using hn
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hlt : x < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2; linarith
  have hmax : max (1 - (n : ℝ) / x) 0 = 0 :=
    max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hlt.le)
  rw [hmax]; simp
lemma norm_negLogDerivL_le_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ ≤
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) := by
  have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
  rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
  have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsumL.norm).trans (hsumL.norm.tsum_le_tsum (fun n => ?_) hsumR)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hre, Real.rpow_neg hnR.le, div_eq_mul_inv]
    calc ‖χ (n : ZMod q)‖ * Λ n * ((n : ℝ) ^ c)⁻¹
        ≤ 1 * Λ n * ((n : ℝ) ^ c)⁻¹ := by
          gcongr; exact χ.norm_le_one _
      _ = Λ n * ((n : ℝ) ^ c)⁻¹ := by ring
set_option maxHeartbeats 2000000 in
theorem psi1Char_eq_perron_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    psi1Char χ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
            (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
            (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
  have hc0 : 0 < c := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else (Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (integrable_cesaro1Integrand (div_pos hx hnR) hc0).const_mul _
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  have hF_sum_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsumR.mul_left (x ^ (c + 1) * (Real.pi / c)))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖(Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t‖
          ≤ ∫ t : ℝ, (Λ n * x * (x / (n : ℝ)) ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_inv_sq_add_sq hc0).const_mul _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hx.le]
            calc Λ n * ‖χ n‖ * x * ‖cesaro1Integrand (x / (n : ℝ)) c t‖
                ≤ Λ n * 1 * x * ((x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹) := by
                  gcongr
                  · exact χ.norm_le_one _
                  · exact norm_cesaro1Integrand_le_inv_sq_add_sq (div_pos hx hnR) hc0 t
              _ = Λ n * x * (x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹ := by ring
        _ = (Λ n * x * (x / (n : ℝ)) ^ c) * (Real.pi / c) := by
            rw [integral_const_mul, integral_inv_sq_add_sq hc0]
        _ = x ^ (c + 1) * (Real.pi / c) * (Λ n * (n : ℝ) ^ (-c)) := by
            rw [Real.div_rpow hx.le hnR.le, Real.rpow_add hx, Real.rpow_one,
              Real.rpow_neg hnR.le, div_eq_mul_inv]
            ring
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have htsum_t : ∀ t : ℝ, ∑' n : ℕ, F n t =
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    intro t
    have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
    rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
    set W : ℂ := (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
    have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
      χ.LSeriesSummable_twist_vonMangoldt hs
    have h1 := (hsumL.hasSum.mul_right W).tsum_eq
    rw [mul_div_assoc]
    change ∑' n : ℕ, F n t = (∑' n : ℕ, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((c : ℂ) + I * (t : ℂ)) n) * W
    rw [← h1]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      unfold cesaro1Integrand
      have hpow1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) := by
        have hxnC : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hnR).ne'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
        rw [Complex.cpow_def_of_ne_zero hxnC, Complex.cpow_def_of_ne_zero hxC,
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub, ← Complex.ofReal_log (div_pos hx hnR).le,
          Real.log_div hx.ne' hnR.ne', ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hnR.le]
        congr 1; push_cast; ring
      have hpow2 : (x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) := by
        have hadd : (c : ℂ) + 1 + I * (t : ℂ) = 1 + ((c : ℂ) + I * (t : ℂ)) := by ring
        rw [hadd, Complex.cpow_add 1 ((c : ℂ) + I * (t : ℂ)) hxC, Complex.cpow_one]
      rw [hpow1]
      dsimp only [W]
      calc (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) *
              ((x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))))
          = χ (n : ZMod q) * (Λ n : ℂ) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) *
              (((x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) := by ring
        _ = _ := by rw [hpow2]
  simp_rw [htsum_t] at hswap
  have hmul := hswap.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [integral_const_mul, mul_left_comm]
      change (Λ n : ℂ) * χ n * (x : ℂ) * perronKernel1Full (x / (n : ℝ)) c = _
      rw [perronKernel1Full_eq_max (div_pos hx hnR) hc0]
      have hdiv : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp [hx.ne', hnR.ne']
      rw [hdiv]
      ring
  have hsum1 := hmul.congr_fun fun n => (hterm_eq n).symm
  exact (psi1Char_hasSum χ hx).unique hsum1
set_option maxHeartbeats 2000000 in
theorem norm_psi1Char_sub_truncatedPerron_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    ‖psi1Char χ x - truncatedPerronPsi1 χ x c T‖ ≤
      (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
  have hc0 : 0 < c := by linarith
  set f : ℝ → ℂ := fun t =>
    Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
      (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
  set S : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hS_le : S ≤ 6 * c / (c - 1) := tsum_vonMangoldt_mul_rpow_le hc
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcont : Continuous f := by
      dsimp only [f]
      have hL : Continuous (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))) := by
        unfold Stage3ZeroFreeRegion.negLogDerivL
        have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} := by
          intro s hs
          have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
          exact (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs1)).differentiableWithinAt
        have hcontL : ContinuousOn (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} :=
          hdiff.continuousOn
        have hcontL' : ContinuousOn (deriv (DirichletCharacter.LFunction χ)) {s : ℂ | 1 < s.re} :=
          (hdiff.deriv hopen).continuousOn
        have hmap : Continuous (fun t : ℝ => (c : ℂ) + I * (t : ℂ)) := by fun_prop
        have hmem : ∀ t : ℝ, ((c : ℂ) + I * (t : ℂ)) ∈ {s : ℂ | 1 < s.re} := fun t => by simp [hc]
        refine (hcontL'.comp_continuous hmap hmem).neg.div (hcontL.comp_continuous hmap hmem) fun t => ?_
        have hs1 : (c : ℂ) + I * (t : ℂ) ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) (by simp [hc.le])
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hpow : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) := by
        have hEq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * ((c : ℂ) + 1 + I * (t : ℂ))) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (hL.mul hpow).div (by fun_prop) fun t => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact hcont.aestronglyMeasurable
  have hf_norm_all : ∀ t : ℝ, ‖f t‖ ≤ (S * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    dsimp only [f]
    have hre : ((c : ℂ) + 1 + I * (t : ℂ)).re = c + 1 := by simp
    have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc0 t
    have hden : ‖(1 : ℂ) / (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))‖ ≤
        (c ^ 2 + t ^ 2)⁻¹ := by
      simpa [cesaro1Integrand, Complex.one_cpow] using h0
    rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    have hden' : x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖ ≤
        x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
      simpa [norm_div, norm_one, one_div] using hden
    calc ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ *
            (x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖)
        ≤ S * (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul (norm_negLogDerivL_le_tsum χ hc t) hden' (by positivity) hS_nn
      _ = S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have hf_int : Integrable f :=
    ((integrable_inv_sq_add_sq hc0).const_mul (S * x ^ (c + 1))).mono' hf_meas
      (Eventually.of_forall hf_norm_all)
  have hf_norm_t : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ S * x ^ (c + 1) / t ^ 2 := by
    intro t ht
    have h1 := hf_norm_all t
    have h2 : (c ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg c])
    calc ‖f t‖ ≤ S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := h1
      _ ≤ S * x ^ (c + 1) * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = S * x ^ (c + 1) / t ^ 2 := by rw [div_eq_mul_inv]
  rw [psi1Char_eq_perron_integral χ hx hc]
  unfold truncatedPerronPsi1
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f t)‖ ≤ _
  rw [← mul_sub, ← neg_sub (∫ t in (-T)..T, f t), integral_diff_Icc_tail hf_int hT, neg_neg,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_sq : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ioi T) := by
    have h1 : IntegrableOn (fun t : ℝ => (S * x ^ (c + 1)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul (S * x ^ (c + 1))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hpos_tail : ‖∫ t in Ioi T, f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq measurableSet_Ioi fun t ht =>
            hf_norm_t t (hT.trans ht).ne'
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  have hint_sq_neg : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Iic (-T)) := by
    have h1 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ici T) :=
      hint_sq.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
    have h2 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Neg.neg ⁻¹' Ici T) := h1.comp_neg
    have hset : Neg.neg ⁻¹' Ici T = Iic (-T) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rwa [hset] at h2
  have hneg_tail : ‖∫ t in Iic (-T), f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Iic (-T), f t‖ ≤ ∫ t in Iic (-T), ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Iic (-T), S * x ^ (c + 1) / (-t) ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq_neg measurableSet_Iic fun t ht => by
            have ht0 : t ≠ 0 := by linarith [Set.mem_Iic.mp ht]
            simpa [neg_sq] using hf_norm_t t ht0
      _ = ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          integral_Iic_neg_eq_Ioi (fun u => S * x ^ (c + 1) / u ^ 2) T
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (S * x ^ (c + 1) / T)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = S * x ^ (c + 1) / (Real.pi * T) := by field_simp [Real.pi_ne_zero, hT.ne']
    _ ≤ (6 * c / (c - 1)) * x ^ (c + 1) / (Real.pi * T) := by gcongr
    _ = (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
        field_simp [Real.pi_ne_zero, hT.ne', show c - 1 ≠ 0 by linarith]
end HilbertDB.RHDirect.Stage4ExplicitFormula
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace HilbertDB.RHDirect.Stage5ZetaZeroFree
theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]
theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith
lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy
set_option maxHeartbeats 2000000 in
theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf
  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      he_conj, Complex.conj_conj]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (Complex.continuous_conj.comp_continuousOn hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont_f.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos
def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith
theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]
theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring
theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring
theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring
theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring
lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)
set_option maxHeartbeats 2000000 in
theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      ·
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      ·
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL
set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep
theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]
lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]
set_option maxHeartbeats 2000000 in
theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith
theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith
theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith
def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)
lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)
lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]
lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le
lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp
lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      ·
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    ·
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected
theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩
lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs hs1
  have hzeta : riemannZeta s =
      1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    linear_combination hem
  have htail := norm_eulerMaclaurin_tail_le le_rfl hs
  rw [Real.one_rpow] at htail
  rw [hzeta]
  calc ‖1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖1 / (s - 1) + 1‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖1 / (s - 1)‖ + ‖(1 : ℂ)‖) + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ (1 / ‖s - 1‖ + 1) + ‖s‖ * (1 / s.re) := by
        rw [norm_div, norm_one]; gcongr
    _ = 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by ring
theorem norm_riemannZeta_strip_le {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * (|s.im| + 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_im, abs_zero] at him; linarith
  have hbd := norm_riemannZeta_le_of_re_pos hs0 hs1
  have hsub_ge : 1 ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hinv_le : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith)).mpr hsub_ge
  have hnorm_s : ‖s‖ ≤ |s.im| + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have hdiv_le : ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    rw [div_le_iff₀ hs0]
    nlinarith [abs_nonneg s.im]
  linarith
theorem riemannZeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  rw [hzeta_real, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]
lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]
theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine norm_LSeries_le_riemannZeta_real (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact norm_LSeries_le_riemannZeta_real norm_moebius_le_one hσ t
  exact ⟨h1, h2, (riemannZeta_real_bounds hσ).2.2⟩
set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans ht)
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (fractNat_lt_one t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  obtain ⟨hz_im, hz_ge, _⟩ := riemannZeta_real_bounds hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith
theorem norm_negLogDerivZeta_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤
      (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ∧
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine ⟨?_, negLogDerivZeta_real_le hσ⟩
  rw [Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hs,
    Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
  have hsumt := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  unfold LSeries
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
lemma numerical_dlvp_closing : 87 + 40 * Real.log (48000 : ℝ) < 1000 := by
  have hpow : (48000 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
  have hlog : Real.log (48000 : ℝ) ≤ 16 * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 48000) hpow
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith
set_option maxHeartbeats 2000000 in
theorem riemannZeta_zeroFree_large_im {s : ℂ} (him : 4 ≤ |s.im|)
    (hre : 1 - 1 / (14000 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hz
  set γ : ℝ := s.im
  set β : ℝ := s.re
  set L : ℝ := Real.log (|γ| + 2)
  have hL_gt1 : 1 < L := by
    have h6 : Real.exp 1 < |γ| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h6)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  set δ : ℝ := 1 / (2000 * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ_gt : 7 / 8 < β := by
    have h1 : 1 / (14000 * L) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le : σ ≤ 5 / 4 := by linarith
  set s₁ : ℂ := (σ : ℂ) + I * (γ : ℂ)
  have hs₁_re : s₁.re = σ := by simp [s₁]
  have hs₁_im : s₁.im = γ := by simp [s₁]
  have hs₁_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₁ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := Complex.abs_im_le_norm (1 - s₁)
    rw [Complex.sub_im, Complex.one_im, hs₁_im] at him_diff
    have hge4 : 4 ≤ |0 - γ| := by simpa [abs_neg] using him
    linarith
  have hs₁_nz : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re]; linarith)
  set M₁ : ℝ := 12 * (|γ| + 2) / δ
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₁_bd : ∀ z ∈ Metric.closedBall s₁ (1 / 2), ‖riemannZeta z‖ ≤ M₁ * ‖riemannZeta s₁‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm (z - s₁)).trans hz))
    have him_diff := (abs_le.mp ((Complex.abs_im_le_norm (z - s₁)).trans hz))
    rw [Complex.sub_re, hs₁_re] at hre_diff
    rw [Complex.sub_im, hs₁_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have hz_im_lo : 1 ≤ |z.im| := by
      have : |γ| - 1 / 2 ≤ |z.im| := by
        have htri : |γ| ≤ |z.im| + |z.im - γ| := by
          have := abs_sub_le γ z.im 0
          linarith [abs_sub_comm γ z.im, show |γ - 0| = |γ| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [(abs_le.mpr him_diff)]
      linarith
    have hz_im_hi : |z.im| ≤ |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |γ| + |z.im - γ| := by
        simpa [add_sub_cancel] using abs_add_le γ (z.im - γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 6 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₁ : ‖1 / riemannZeta s₁‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 γ
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₁‖ ≤ M₁ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₁ = riemannZeta z * (1 / riemannZeta s₁) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₁‖
          ≤ (6 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M₁ := by dsimp only [M₁]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₁_nz)).mp h1
  have hs₁_zeros : ∀ ρ ∈ Metric.closedBall s₁ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₁.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re] at hgt; linarith) hρ0
  have hs_mem : s ∈ Metric.closedBall s₁ (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - s₁ = (((β - σ : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hlandau₁ := landau_negLogDeriv_le_one_zero (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM₁_ge1 hs₁_an hs₁_nz hs₁_bd hs₁_zeros hs_mem hz
  have hs₁_sub_s : s₁ - s = (((σ - β : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
  have hre_inv : (1 / (s₁ - s)).re = 1 / (σ - β) := by
    rw [hs₁_sub_s, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre_err : (s₁ - s).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [hs₁_sub_s, Complex.ofReal_re, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hle : σ - β ≤ 1 / 4 := by dsimp only [σ]; linarith
    linarith
  have hbound₁ : (Stage3ZeroFreeRegion.negLogDerivZeta s₁).re ≤
      8 * Real.log M₁ + 1 - 1 / (σ - β) := by
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    rw [hre_inv] at hlandau₁
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at hlandau₁
    linarith
  set s₂ : ℂ := (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ)
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₂ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := Complex.abs_im_le_norm (1 - s₂)
    rw [Complex.sub_im, Complex.one_im, hs₂_im] at him_diff
    have hge8 : 8 ≤ |0 - 2 * γ| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos two_pos]; linarith
    linarith
  have hs₂_nz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  set M₂ : ℝ := 24 * (|γ| + 2) / δ
  have hM₂_ge1 : 1 ≤ M₂ := by
    dsimp only [M₂]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₂_bd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖riemannZeta z‖ ≤ M₂ * ‖riemannZeta s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz))
    have him_diff := (abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz))
    rw [Complex.sub_re, hs₂_re] at hre_diff
    rw [Complex.sub_im, hs₂_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
    have hz_im_lo : 1 ≤ |z.im| := by
      have htri : |2 * γ| ≤ |z.im| + |z.im - 2 * γ| := by
        have := abs_sub_le (2 * γ) z.im 0
        linarith [abs_sub_comm (2 * γ) z.im, show |2 * γ - 0| = |2 * γ| by simp,
          show |z.im - 0| = |z.im| by simp]
      linarith [(abs_le.mpr him_diff)]
    have hz_im_hi : |z.im| ≤ 2 * |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 12 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₂ : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₂‖ ≤ M₂ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₂ = riemannZeta z * (1 / riemannZeta s₂) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₂‖
          ≤ (12 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₂ (norm_nonneg _) (by positivity)
        _ = M₂ := by dsimp only [M₂]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp h1
  have hs₂_zeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re] at hgt; linarith) hρ0
  have hbound₂ : (Stage3ZeroFreeRegion.negLogDerivZeta s₂).re ≤ 8 * Real.log M₂ := by
    have h := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
      (by norm_num) (by norm_num) hM₂_ge1 hs₂_an hs₂_nz hs₂_bd hs₂_zeros
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at h
    exact h
  have hbound₀ : (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hσ_sub] at h
  have h341 := Stage3ZeroFreeRegion.three_four_one_zeta_re_nonneg hσ1 γ
  have h2it : (σ : ℂ) + 2 * I * (γ : ℂ) = s₂ := by dsimp only [s₂]; push_cast; ring
  rw [h2it] at h341
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    dsimp only [M₁, M₂]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg γ]) hδ_pos.le
  have hlogM₁ : Real.log M₁ ≤ Real.log M₂ := Real.log_le_log (by linarith) hM₁_le_M₂
  have hlogM₂ : Real.log M₂ ≤ Real.log (48000 : ℝ) + 2 * L := by
    have hL_le : L ≤ |γ| + 2 := (Real.log_le_sub_one_of_pos (by linarith [abs_nonneg γ])).trans (by linarith)
    have hM₂_le : M₂ ≤ 48000 * (|γ| + 2) ^ 2 := by
      have hM₂_eq : M₂ = 48000 * (|γ| + 2) * L := by
        dsimp only [M₂, δ]; field_simp [hL_pos.ne']; ring
      rw [hM₂_eq]
      nlinarith [abs_nonneg γ]
    calc Real.log M₂ ≤ Real.log (48000 * (|γ| + 2) ^ 2) := Real.log_le_log (by linarith) hM₂_le
      _ = Real.log (48000 : ℝ) + Real.log ((|γ| + 2) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log (48000 : ℝ) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have herr_strict : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ < 1 / (2 * δ) := by
    have h1000 : 1000 * L = 1 / (2 * δ) := by
      dsimp only [δ]; field_simp [hL_pos.ne']; ring
    have hcomb : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ ≤ (87 + 40 * Real.log (48000 : ℝ)) * L := by
      nlinarith [hlogM₁, hlogM₂, hL_gt1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 48000)]
    have h2 : (87 + 40 * Real.log (48000 : ℝ)) * L < 1000 * L :=
      mul_lt_mul_of_pos_right numerical_dlvp_closing hL_pos
    linarith
  have hineq_strict : 4 / (σ - β) < 7 / (2 * δ) := by
    have h1 : 4 / (σ - β) < 3 / δ + 1 / (2 * δ) := by
      have h4 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have h3 : 3 * (1 / δ) = 3 / δ := by ring
      linarith
    have h2 : 3 / δ + 1 / (2 * δ) = 7 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
    linarith
  have hσβ_pos : 0 < σ - β := by linarith
  have hmul_strict : 8 * δ < 7 * (σ - β) := by
    have h := (div_lt_div_iff₀ hσβ_pos (by positivity : (0 : ℝ) < 2 * δ)).mp hineq_strict
    linarith
  have hβ_strict : β < 1 - δ / 7 := by dsimp only [σ] at hmul_strict; linarith
  have hδ7 : δ / 7 = 1 / (14000 * L) := by
    dsimp only [δ]; field_simp [hL_pos.ne']; ring
  linarith
theorem riemannZeta_zeroFree_bounded_im :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℂ, |s.im| ≤ 4 → 1 - ε₀ ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ 4}
  have hK_comp : IsCompact K := by
    have hsub : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-4 : ℝ) 4) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by
          apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hfin : (K ∩ riemannZetaZeros).Finite := hK_comp.inter_riemannZetaZeros_finite
  set F : Finset ℂ := hfin.toFinset
  have hall_pos : ∀ z ∈ F, 0 < 1 - z.re := by
    intro z hz
    have hmem : z ∈ K ∩ riemannZetaZeros := hfin.mem_toFinset.mp hz
    have hz0 : riemannZeta z = 0 := mem_riemannZetaZeros.mp hmem.2
    have hlt : z.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz0
    linarith
  by_cases hF : F.Nonempty
  · set m : ℝ := F.inf' hF (fun z => 1 - z.re)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hF).mpr hall_pos
    refine ⟨min (1 / 4) (m / 2), by positivity, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith [min_le_left (1 / 4 : ℝ) (m / 2)], hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    have hm_le : m ≤ 1 - s.re := Finset.inf'_le (fun z => 1 - z.re) hsF
    linarith [min_le_right (1 / 4 : ℝ) (m / 2)]
  · refine ⟨1 / 4, by norm_num, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith, hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    exact hF ⟨s, hsF⟩
theorem riemannZeta_deLaValleePoussin_zeroFree :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, 1 - c / Real.log (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  obtain ⟨ε₀, hε₀, hbdd⟩ := riemannZeta_zeroFree_bounded_im
  set c : ℝ := min (1 / 14000) (ε₀ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun s hre hs1 => ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlog_pos : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2 hlog_ge
  by_cases him : 4 ≤ |s.im|
  · refine riemannZeta_zeroFree_large_im him ?_
    have hc1 : c ≤ 1 / 14000 := min_le_left _ _
    have hdiv : c / Real.log (|s.im| + 2) ≤ 1 / (14000 * Real.log (|s.im| + 2)) := by
      have h1 := div_le_div_of_nonneg_right hc1 hlog_pos.le
      linarith [show (1 / 14000 : ℝ) / Real.log (|s.im| + 2) =
          1 / (14000 * Real.log (|s.im| + 2)) by ring]
    linarith
  · push Not at him
    refine hbdd s him.le ?_ hs1
    have hc2 : c ≤ ε₀ * Real.log 2 := min_le_right _ _
    have hdiv : c / Real.log (|s.im| + 2) ≤ ε₀ := by
      rw [div_le_iff₀ hlog_pos]
      exact hc2.trans (mul_le_mul_of_nonneg_left hlog_ge hε₀.le)
    linarith
end HilbertDB.RHDirect.Stage5ZetaZeroFree
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace HilbertDB.RHDirect.Stage6EffectivePNT
def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
def negLogDerivZetaReg (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z
theorem zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]
theorem zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring
theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)
theorem negLogDerivZetaReg_eq_sub_pole {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    negLogDerivZetaReg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold negLogDerivZetaReg
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring
theorem isOpen_re_pos_zetaReg_ne_zero :
    IsOpen {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousOn zetaReg {z : ℂ | 0 < z.re} := differentiableOn_zetaReg.continuousOn
  have hset : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} =
      {z : ℂ | 0 < z.re} ∩ zetaReg ⁻¹' ({(0 : ℂ)}ᶜ) := by
    ext z; simp
  rw [hset]
  exact hcont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
theorem differentiableOn_negLogDerivZetaReg :
    DifferentiableOn ℂ negLogDerivZetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU := isOpen_re_pos_zetaReg_ne_zero
  have hsub : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} ⊆ {z : ℂ | 0 < z.re} := fun _ hz => hz.1
  have hdiff : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} :=
    differentiableOn_zetaReg.mono hsub
  unfold negLogDerivZetaReg
  exact (hdiff.deriv hU).neg.div hdiff fun _ hz => hz.2
set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_zeroFree_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₁ * (Real.log (|s.im| + 2)) ^ 2 := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  set c : ℝ := min c₀ (1 / 4) with hc_def
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hc_le_qtr : c ≤ 1 / 4 := min_le_right _ _
  set c₁ : ℝ := c / 16 with hc₁_def
  have hc₁_pos : 0 < c₁ := by positivity
  set C_right : ℝ := 1 / c₁ + 1
  set C_left : ℝ := (16 / c) * (Real.log (112 / c) + 2)
  have h112_gt1 : (1 : ℝ) < 112 / c := by
    rw [one_lt_div hc_pos]; linarith
  have hC_left_pos : 0 < C_left := by
    have hlog_pos : 0 < Real.log (112 / c) := Real.log_pos h112_gt1
    positivity
  set C₁ : ℝ := max C_right C_left
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_left_pos (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, C₁, hC₁_pos, fun s hre_lo hre_hi him => ?_⟩
  set t : ℝ := s.im
  set L : ℝ := Real.log (|t| + 2) with hL_def
  have ht2_ge3 : (3 : ℝ) ≤ |t| + 2 := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith
  have hL_gt1 : 1 < L := by
    have h3 : Real.exp 1 < |t| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h3)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  by_cases hright : 1 + c₁ / L ≤ s.re
  ·
    have hs_re_gt1 : 1 < s.re := by
      have : 0 < c₁ / L := div_pos hc₁_pos hL_pos
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (t : ℂ) := by
      apply Complex.ext <;> simp [t]
    have hbd := Stage5ZetaZeroFree.norm_negLogDerivZeta_of_one_lt_re hs_re_gt1 t
    have hnorm_le : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 1 := by
      have h1 := hbd.1.trans hbd.2
      unfold Stage3ZeroFreeRegion.negLogDerivZeta at h1
      rwa [← hs_eq] at h1
    have hinv_le : 1 / (s.re - 1) ≤ L / c₁ := by
      rw [div_le_div_iff₀ (by linarith) hc₁_pos, one_mul]
      have h1 : c₁ / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h2
      linarith
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    have hC_right_le : C_right ≤ C₁ := le_max_left _ _
    calc ‖-deriv riemannZeta s / riemannZeta s‖
        ≤ 1 / (s.re - 1) + 1 := hnorm_le
      _ ≤ (1 / c₁) * L + 1 := by linarith [show L / c₁ = (1 / c₁) * L by ring]
      _ ≤ (1 / c₁) * L ^ 2 + 1 * L ^ 2 := by
          have h1 : (1 / c₁) * L ≤ (1 / c₁) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_L2 (by positivity)
          linarith
      _ = C_right * L ^ 2 := by dsimp only [C_right]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right hC_right_le (sq_nonneg L)
  ·
    push Not at hright
    set η : ℝ := c / (8 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have hR_open_pos : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (t : ℂ) with hs₀_def
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    have hball_ne1 : ∀ z ∈ Metric.ball s₀ R_open, z ≠ 1 := by
      intro z hz h1
      subst h1
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_diff := (Complex.abs_im_le_norm ((1 : ℂ) - s₀)).trans_lt hz
      rw [Complex.sub_im, Complex.one_im, hs₀_im, zero_sub, abs_neg] at him_diff
      have hR_lt : R_open < 1 := by dsimp only [R_open]; linarith
      linarith
    have hball_nz : ∀ z ∈ Metric.ball s₀ R_open, riemannZeta z ≠ 0 := by
      intro z hz
      have hz1 : z ≠ 1 := hball_ne1 z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz.le)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz.le)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have hz_im_le : |z.im| ≤ |t| + 1 / 2 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        have hR_le_half : R_open ≤ 1 / 2 := by dsimp only [R_open]; linarith
        linarith [abs_le.mpr him_diff]
      have hlog_le : Real.log (|z.im| + 2) ≤ 2 * L := by
        have hsq : |z.im| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith [abs_nonneg z.im]) hsq
        rw [Real.log_pow] at h1
        simpa [L] using h1
      have hlogz_pos : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv_ge : c / (2 * L) ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c / (2 * L) ≤ c / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_pos.le hlogz_pos hlog_le
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_le_c₀ hlogz_pos.le
      have h4η : 4 * η = c / (2 * L) := by dsimp only [η]; ring
      have hz_re_ge : 1 - c₀ / Real.log (|z.im| + 2) ≤ z.re := by
        dsimp only [R_open] at hre_diff
        linarith
      exact hzf₀ z hz_re_ge hz1
    have hball_diff : DifferentiableOn ℂ riemannZeta (Metric.ball s₀ R_open) := fun z hz =>
      (differentiableAt_riemannZeta (hball_ne1 z hz)).differentiableWithinAt
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      Stage5ZetaZeroFree.exists_holomorphic_log_ball hR_open_pos hball_diff hball_nz
    have hcb_sub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have hLog_diff_cb : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (hcb_sub hz)).differentiableAt.differentiableWithinAt
    set M : ℝ := (Real.log (112 / c) + 2) * L with hM_def
    have hLog_re_le : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M := by
      intro z hz
      have hz_ball : z ∈ Metric.ball s₀ R_open := hcb_sub hz
      have hz1 : z ≠ 1 := hball_ne1 z hz_ball
      have hznz : riemannZeta z ≠ 0 := hball_nz z hz_ball
      have hs₀_nz : riemannZeta s₀ ≠ 0 := hball_nz s₀ (Metric.mem_ball_self hR_open_pos)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have hR_le_8 : R ≤ 1 / 8 := by dsimp only [R]; linarith
      have hz_re_lo : 1 / 2 ≤ z.re := by linarith
      have hz_re_hi : z.re ≤ 2 := by linarith
      have hz_im_lo : 1 / 2 ≤ |z.im| := by
        have htri : |t| ≤ |z.im| + |z.im - t| := by
          have := abs_sub_le t z.im 0
          linarith [abs_sub_comm t z.im, show |t - 0| = |t| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [abs_le.mpr him_diff]
      have hz_im_hi : |z.im| ≤ |t| + 1 / 8 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        linarith [abs_le.mpr him_diff]
      have hz_bd : ‖riemannZeta z‖ ≤ 7 * (|t| + 2) := by
        have h1 := Stage5ZetaZeroFree.norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re) hz1
        have hsub_ge : 1 / 2 ≤ ‖z - 1‖ := by
          have := Complex.abs_im_le_norm (z - 1)
          simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        have hinv_le : 1 / ‖z - 1‖ ≤ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < ‖z - 1‖)]; linarith
        have hnorm_z : ‖z‖ ≤ 2 * (|t| + 2) := by
          have := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos (by linarith : 0 < z.re)] at this
          linarith
        have hdiv_le : ‖z‖ / z.re ≤ 4 * (|t| + 2) := by
          rw [div_le_iff₀ (by linarith : 0 < z.re)]
          nlinarith
        linarith
      have hinv_s₀ : ‖1 / riemannZeta s₀‖ ≤ 16 * L / c := by
        have h := Stage5ZetaZeroFree.norm_riemannZeta_and_inv_of_one_lt_re (by linarith : 1 < 1 + η) t
        have h1 := h.2.1.trans h.2.2
        have hsub : (1 + η) - 1 = η := by ring
        rw [hsub] at h1
        have hs₀_eq' : ((1 + η : ℝ) : ℂ) + I * (t : ℂ) = s₀ := rfl
        rw [hs₀_eq'] at h1
        have h2 : (1 + η) / η ≤ 2 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
        have h3 : 2 / η = 16 * L / c := by dsimp only [η]; field_simp [hc_pos.ne', hL_pos.ne']; ring
        linarith
      have hratio_le : ‖riemannZeta z / riemannZeta s₀‖ ≤ (112 / c) * (|t| + 2) ^ 2 := by
        have hL_le_t2 : L ≤ |t| + 2 :=
          (Real.log_le_sub_one_of_pos ht2_pos).trans (by linarith)
        rw [show riemannZeta z / riemannZeta s₀ = riemannZeta z * (1 / riemannZeta s₀) by ring,
          norm_mul]
        calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₀‖
            ≤ (7 * (|t| + 2)) * (16 * L / c) :=
              mul_le_mul hz_bd hinv_s₀ (norm_nonneg _) (by positivity)
          _ = (112 / c) * ((|t| + 2) * L) := by ring
          _ ≤ (112 / c) * ((|t| + 2) * (|t| + 2)) := by
              gcongr
          _ = (112 / c) * (|t| + 2) ^ 2 := by ring
      have hre_eq : (Log z).re = Real.log ‖riemannZeta z / riemannZeta s₀‖ := by
        have hexp : Real.exp (Log z).re = ‖riemannZeta z / riemannZeta s₀‖ := by
          rw [← Complex.norm_exp, hLog_exp z hz_ball]
        rw [← hexp, Real.log_exp]
      have hratio_pos : 0 < ‖riemannZeta z / riemannZeta s₀‖ :=
        norm_pos_iff.mpr (div_ne_zero hznz hs₀_nz)
      rw [hre_eq]
      calc Real.log ‖riemannZeta z / riemannZeta s₀‖
          ≤ Real.log ((112 / c) * (|t| + 2) ^ 2) := Real.log_le_log hratio_pos hratio_le
        _ = Real.log (112 / c) + Real.log ((|t| + 2) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (112 / c) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ (Real.log (112 / c) + 2) * L := by
            nlinarith [Real.log_pos h112_gt1]
    have hs_dist : ‖s - s₀‖ ≤ r := by
      have hdiff : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        Complex.ext (by simp [s₀]) (by simp [s₀, t])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hc₁_eq : c₁ / L = η / 2 := by dsimp only [c₁, η]; ring
      dsimp only [r]
      constructor <;> linarith
    have hbc := Stage5ZetaZeroFree.borelCaratheodory_deriv_le hR_pos hrR hLog_diff_cb hLog_re_le hs_dist
    have hs_ball : s ∈ Metric.ball s₀ R_open :=
      hcb_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs_dist.trans hrR.le))
    rw [(hLog_d s hs_ball).deriv, hLog0, Complex.zero_re, sub_zero] at hbc
    have hcoeff : 2 * R / (R - r) ^ 2 = 16 * L / c := by
      dsimp only [R, r, η]
      field_simp [hc_pos.ne', hL_pos.ne']
      ring
    rw [hcoeff] at hbc
    have hneg_norm : ‖-deriv riemannZeta s / riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := by
      rw [neg_div, norm_neg]
    rw [hneg_norm]
    calc ‖deriv riemannZeta s / riemannZeta s‖
        ≤ (16 * L / c) * M := hbc
      _ = C_left * L ^ 2 := by dsimp only [C_left, M]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)
theorem negLogDerivZeta_sub_pole_bounded_near_one :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 →
        zetaReg s ≠ 0 ∧ ‖negLogDerivZetaReg s‖ ≤ C₂) ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → s ≠ 1 →
        ‖(-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)‖ ≤ C₂) := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c₂ : ℝ := min (1 / 4) (c₀ / (2 * Real.log 3)) with hc₂_def
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_le_qtr : c₂ ≤ 1 / 4 := min_le_left _ _
  have hc₂_le_log : c₂ ≤ c₀ / (2 * Real.log 3) := min_le_right _ _
  set K : Set ℂ := {z : ℂ | 1 - c₂ ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_comp : IsCompact K := by
    have hsub : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 - c₂) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_sub : K ⊆ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
    intro z hz
    have hz_re : 0 < z.re := by linarith [hz.1]
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      refine mul_ne_zero (sub_ne_zero.mpr hz1) ?_
      have hlog_le : Real.log (|z.im| + 2) ≤ Real.log 3 :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith [hz.2.2])
      have hlog_pos : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv : c₂ ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c₂ ≤ c₀ / (2 * Real.log 3) := hc₂_le_log
          _ ≤ c₀ / Real.log 3 := div_le_div_of_nonneg_left hc₀_pos.le hlog3_pos (by linarith)
          _ ≤ c₀ / Real.log (|z.im| + 2) := div_le_div_of_nonneg_left hc₀_pos.le hlog_pos hlog_le
      exact hzf₀ z (by linarith [hz.1]) hz1
  have hcont_K : ContinuousOn negLogDerivZetaReg K :=
    (differentiableOn_negLogDerivZetaReg.mono hK_sub).continuousOn
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_K
  set C₂ : ℝ := max M 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₂, hc₂_pos, C₂, hC₂_pos, ?_, ?_⟩
  · intro s hlo hhi him
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    exact ⟨(hK_sub hsK).2, (hM s hsK).trans (le_max_left _ _)⟩
  · intro s hlo hhi him hs1
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    have hs_re : 0 < s.re := (hK_sub hsK).1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := (hK_sub hsK).2
      rw [zetaReg_eq_mul_riemannZeta hs_re hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    rw [← negLogDerivZetaReg_eq_sub_pole hs_re hs1 hsnz]
    exact (hM s hsK).trans (le_max_left _ _)
def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0
theorem psi1_nonneg (x : ℝ) : 0 ≤ psi1 x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)
theorem psi1_eq_psi1Char_one (x : ℝ) :
    (psi1 x : ℂ) = Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x := by
  unfold psi1 Stage4ExplicitFormula.psi1Char
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Stage2DirichletAP.principal_char_apply_nat (q := 1) n]
  simp
lemma negLogDerivL_one_eq_negLogDerivZeta (s : ℂ) :
    Stage3ZeroFreeRegion.negLogDerivL (1 : DirichletCharacter ℂ 1) s =
      Stage3ZeroFreeRegion.negLogDerivZeta s := by
  unfold Stage3ZeroFreeRegion.negLogDerivL Stage3ZeroFreeRegion.negLogDerivZeta
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL]
set_option maxHeartbeats 2000000 in
theorem integral_boundary_rect_inv_sub_one {σ c T : ℝ} (hσ : σ < 1) (hc : 1 < c) (hT : 0 < T) :
    ((∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I := by
  set a : ℝ := c - 1
  set b : ℝ := 1 - σ
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have hright : I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * I * (Real.arctan (T / a) : ℂ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_r : ℝ → ℂ := fun t =>
      ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / a) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_r (I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := by
          simpa using (hasDerivAt_id t).div_const a
        refine (hlin.arctan).congr_deriv ?_
        field_simp [ha.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hca : (c : ℂ) + (t : ℂ) * I - 1 = (a : ℂ) + (t : ℂ) * I := by
        dsimp only [a]; push_cast; ring
      rw [hca]
      have hne1 : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination ((t : ℂ) * (a : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_r]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / a = -(T / a) := neg_div a T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  have hleft : I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      -(2 * I * (Real.arctan (T / b) : ℂ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_l : ℝ → ℂ := fun t =>
      ((Real.log (b ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / b) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_l (I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < b ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (b ^ 2 + u ^ 2) / 2) (t / (b ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (b ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / b)) (b / (b ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / b) (1 / b) t := by
          simpa using (hasDerivAt_id t).div_const b
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hb.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hσb : (σ : ℂ) + (t : ℂ) * I - 1 = -(b : ℂ) + (t : ℂ) * I := by
        dsimp only [b]; push_cast; ring
      rw [hσb]
      have hne1 : -(b : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← sub_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination (-(t : ℂ) * (b : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_l]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / b = -(T / b) := neg_div b T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  have hhoriz : (∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) := by
    have hcont_bot : ContinuousOn (fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    have hcont_top : ContinuousOn (fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    rw [← intervalIntegral.integral_sub hcont_bot.intervalIntegrable hcont_top.intervalIntegrable]
    set F_h : ℝ → ℂ := fun u => 2 * I * (Real.arctan ((u - 1) / T) : ℂ)
    have hderiv : ∀ u ∈ Set.uIcc σ c,
        HasDerivAt F_h (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) u := by
      intro u _
      have hden_pos : 0 < (u - 1) ^ 2 + T ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.arctan ((x - 1) / T))
          (T / ((u - 1) ^ 2 + T ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => (x - 1) / T) (1 / T) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).div_const T
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hT.ne', hden_pos.ne']
        ring
      refine (h1.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
      have hne1 : (u : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hne2 : (u : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1) * ((u : ℂ) + (T : ℂ) * I - 1) =
          ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
        push_cast
        linear_combination -((T : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv hne1 hne2, hprod]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_bot.sub hcont_top).intervalIntegrable]
    dsimp only [F_h]
    have hσ1 : (σ - 1) / T = -(b / T) := by dsimp only [b]; ring
    have hc1 : (c - 1) / T = a / T := rfl
    rw [hc1, hσ1, Real.arctan_neg]
    push_cast; ring
  rw [hhoriz, hright, hleft]
  have hpi_a : Real.arctan (T / a) + Real.arctan (a / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT ha)
    rw [inv_div] at h
    linarith
  have hpi_b : Real.arctan (T / b) + Real.arctan (b / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT hb)
    rw [inv_div] at h
    linarith
  have hpiC : ((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
      ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ)) = (Real.pi : ℂ) := by
    norm_cast
    linarith
  calc 2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) +
          2 * I * (Real.arctan (T / a) : ℂ) - -(2 * I * (Real.arctan (T / b) : ℂ))
      = 2 * I * (((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
          ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ))) := by ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hpiC]
    _ = 2 * Real.pi * I := by ring
set_option maxHeartbeats 2000000 in
theorem perron_contour_shift_psi1 {x σ c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hc1 : 1 < c) (hT : 0 < T)
    (hzf : ∀ z : ℂ, σ ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0) :
    let F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T -
        ((x : ℂ) ^ 2 / 2) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  intro F
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set W : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
  have hW_one : W 1 = (x : ℂ) ^ 2 / 2 := by
    dsimp only [W]
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    ring
  have hW_diff : DifferentiableOn ℂ W {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs_re : 0 < s.re := hs
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
      have hEq : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
          fun z : ℂ => cexp (Complex.log (x : ℂ) * (z + 1)) :=
        funext fun z => Complex.cpow_def_of_ne_zero hxC _
      rw [hEq]; fun_prop
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (hpow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero hs0 hs1)).differentiableWithinAt
  set H₁ : ℂ → ℂ := fun s => negLogDerivZetaReg s * W s + dslope W 1 s
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ zetaReg s ≠ 0}
  have hrect_sub : Set.uIcc σ c ×ℂ Set.uIcc (-T) T ⊆ U := by
    intro z hz
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : σ ≤ c),
      Set.uIcc_of_le (by linarith : -T ≤ T)] at hz
    have hz_re : 0 < z.re := lt_of_lt_of_le hσ0 hz.1.1
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1)
        (hzf z hz.1.1 hz.1.2 (abs_le.mpr hz.2) hz1)
  have hH₁_diff : DifferentiableOn ℂ H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
    have hds_diff : DifferentiableOn ℂ (dslope W 1) {s : ℂ | 0 < s.re} :=
      (Complex.differentiableOn_dslope
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr hW_diff
    have h1 : DifferentiableOn ℂ H₁ U :=
      (differentiableOn_negLogDerivZetaReg.mul (hW_diff.mono fun _ h => h.1)).add
        (hds_diff.mono fun _ h => h.1)
    exact h1.mono hrect_sub
  set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = σ := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H₁ z₀ w₀
    (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hH₁_diff)
  simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
  have hdecomp : ∀ s ∈ U, s ≠ 1 → F s = H₁ s + ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹ := by
    intro s hs hs1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := hs.2
      rw [zetaReg_eq_mul_riemannZeta hs.1 hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    have hreg_eq := negLogDerivZetaReg_eq_sub_pole hs.1 hs1 hsnz
    dsimp only [F, H₁, Stage3ZeroFreeRegion.negLogDerivZeta]
    rw [hreg_eq, dslope_of_ne W hs1, slope_def_field, hW_one]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [W]
    field_simp [hsub_ne]
    ring
  have hH₁_cont : ContinuousOn H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := hH₁_diff.continuousOn
  have hbot_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
  have htop_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + (T : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
  have hright_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((c : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
  have hleft_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
  have hbot_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have htop_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have hright_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  have hleft_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  have hbot_F : ∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hbot_H₁ hbot_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have htop_F : ∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + (T : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add htop_H₁ htop_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have hright_F : ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((c : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hright_H₁ hright_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  have hleft_F : ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((σ : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hleft_H₁ hleft_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  have hres := integral_boundary_rect_inv_sub_one hσ1 hc1 hT
  have hrect_F :
      ((∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I))) +
      I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
      (2 * Real.pi * I) * ((x : ℂ) ^ 2 / 2) := by
    rw [hbot_F, htop_F, hright_F, hleft_F]
    simp only [smul_eq_mul] at hcauchy hres
    linear_combination hcauchy + ((x : ℂ) ^ 2 / 2) * hres
  have htrunc_eq :
      Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) := by
    unfold Stage4ExplicitFormula.truncatedPerronPsi1
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F]
    rw [negLogDerivL_one_eq_negLogDerivZeta, mul_comm I (t : ℂ)]
    have hadd : (c : ℂ) + 1 + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by ring
    rw [hadd]
  rw [htrunc_eq]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact mul_ne_zero h2pi_ne hI_ne
  apply mul_left_cancel₀ h2piI_ne
  have h2pi_cast : (2 * Real.pi * I : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = I := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, mul_comm _ I, mul_assoc, mul_inv_cancel₀ h2pi_ne, mul_one]
  calc (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2)
      = I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (2 * Real.pi * I : ℂ) * ((x : ℂ) ^ 2 / 2) := by
        rw [mul_sub, ← mul_assoc, h2pi_cast]
    _ = I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
        linear_combination hrect_F
    _ = (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
        rw [mul_sub, mul_add, ← mul_assoc, h2pi_cast, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ h2piI_ne, one_mul, one_mul]
lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr h1
lemma sq_mul_exp_neg_two_le_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-2 * u) ≤ 1 := by
  have h1 := mul_exp_neg_le_one u
  have h2 : u ^ 2 * Real.exp (-2 * u) = (u * Real.exp (-u)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h2]
  nlinarith [mul_nonneg hu (Real.exp_pos (-u)).le]
set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := negLogDerivZeta_zeroFree_bound
  obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂, hbd₂'⟩ := negLogDerivZeta_sub_pole_bounded_near_one
  obtain ⟨c₀, hc₀, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_star : ℝ := min (min c₀ c₁) (min (c₂ * Real.log 2) (1 / 4)) with hc_star_def
  have hc_star_pos : 0 < c_star := by positivity
  have hc_star_le_c₀ : c_star ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_star_le_c₁ : c_star ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_star_le_c₂ : c_star ≤ c₂ * Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_star_le_qtr : c_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set α : ℝ := Real.sqrt (c_star / 2) with hα_def
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = c_star / 2 := Real.sq_sqrt (by positivity)
  set c_fin : ℝ := α / 2 with hc_fin_def
  have hc_fin_pos : 0 < c_fin := by positivity
  set x₀ : ℝ := max 2 (Real.exp (1 / α ^ 2)) with hx₀_def
  have hx₀_ge2 : 2 ≤ x₀ := le_max_left _ _
  set K_left : ℝ := C₁ + 2 * (C₂ + 1 / c_star)
  have hK_left_pos : 0 < K_left := by positivity
  set K_large : ℝ :=
    (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) * (16 / α ^ 2)
  have hK_large_pos : 0 < K_large := by positivity
  have hlarge : ∀ x : ℝ, x₀ ≤ x →
      |psi1 x - x ^ 2 / 2| ≤ K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
    intro x hx
    have hx2 : 2 ≤ x := hx₀_ge2.trans hx
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have hLx_ge_log2 : Real.log 2 ≤ Lx := Real.log_le_log (by norm_num) hx2
    have hLx_pos : 0 < Lx := hlog2_pos.trans_le hLx_ge_log2
    have hLx_ge_inv : 1 / α ^ 2 ≤ Lx := by
      have hexp : Real.exp (1 / α ^ 2) ≤ x := (le_max_right _ _).trans hx
      exact (Real.log_exp (1 / α ^ 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)
    have hα_sqrt_ge1 : 1 ≤ α * Real.sqrt Lx := by
      have hsq : 1 ^ 2 ≤ (α * Real.sqrt Lx) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hLx_pos.le, one_pow]
        have h := mul_le_mul_of_nonneg_left hLx_ge_inv (sq_nonneg α)
        rwa [mul_one_div_cancel (sq_pos_of_pos hα_pos).ne'] at h
      nlinarith [mul_nonneg hα_pos.le (Real.sqrt_nonneg Lx)]
    set T : ℝ := Real.exp (α * Real.sqrt Lx) with hT_def
    have hT_pos : 0 < T := Real.exp_pos _
    have hT_ge_e : Real.exp 1 ≤ T := Real.exp_le_exp.mpr hα_sqrt_ge1
    have hT_ge2 : 2 ≤ T := by linarith [Real.exp_one_gt_d9]
    have hlogT : Real.log T = α * Real.sqrt Lx := Real.log_exp _
    set LT : ℝ := Real.log (T + 2) with hLT_def
    have hLT_ge1 : 1 ≤ LT := by
      have h : Real.exp 1 ≤ T + 2 := by linarith
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h)
    have hLT_pos : 0 < LT := zero_lt_one.trans_le hLT_ge1
    have hLT_le : LT ≤ 2 * (α * Real.sqrt Lx) := by
      have hle2T : T + 2 ≤ 2 * T := by linarith
      have h1 : LT ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hle2T
      rw [Real.log_mul (by norm_num) hT_pos.ne', hlogT] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    set c : ℝ := 1 + 1 / (2 * Lx) with hc_def
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < 2 * Lx)]
    have hc_le2 : c ≤ 2 := by
      have h2Lx : 1 ≤ 2 * Lx := by linarith [Real.log_two_gt_d9]
      have : 1 / (2 * Lx) ≤ 1 := (div_le_one (by linarith)).mpr h2Lx
      dsimp only [c]; linarith
    have hx_pow_c : x ^ (c + 1) ≤ 2 * x ^ 2 := by
      have h1 : x ^ (c + 1) = x ^ 2 * x ^ (1 / (2 * Lx)) := by
        rw [show c + 1 = (2 : ℝ) + 1 / (2 * Lx) by dsimp only [c]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (1 / (2 * Lx)) = Real.exp (1 / 2) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]
        congr 1; field_simp [hLx_pos.ne']
      have h3 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      rw [h1, h2]
      nlinarith [sq_nonneg x]
    set σ_T : ℝ := 1 - c_star / LT with hσ_def
    have hσ_lt1 : σ_T < 1 := by dsimp only [σ_T]; linarith [div_pos hc_star_pos hLT_pos]
    have hσ_ge_half : 1 / 2 ≤ σ_T := by
      have h1 : c_star / LT ≤ 1 / 4 := by
        calc c_star / LT ≤ c_star / 1 := div_le_div_of_nonneg_left hc_star_pos.le zero_lt_one hLT_ge1
          _ = c_star := div_one _
          _ ≤ 1 / 4 := hc_star_le_qtr
      dsimp only [σ_T]; linarith
    have hσ_pos : 0 < σ_T := by linarith
    have hσ_ge_c₂ : 1 - c₂ ≤ σ_T := by
      have hlog2_le_LT : Real.log 2 ≤ LT := Real.log_le_log (by norm_num) (by linarith)
      have h1 : c_star / LT ≤ c₂ := by
        rw [div_le_iff₀ hLT_pos]
        exact hc_star_le_c₂.trans (mul_le_mul_of_nonneg_left hlog2_le_LT hc₂.le)
      dsimp only [σ_T]; linarith
    have hzf_rect : ∀ z : ℂ, σ_T ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0 := by
      intro z hlo _ him hz1
      have hlog_le : Real.log (|z.im| + 2) ≤ LT :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
      have hlog_pos : 0 < Real.log (|z.im| + 2) := Real.log_pos (by linarith [abs_nonneg z.im])
      have h1 : c_star / LT ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c_star / LT ≤ c_star / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_star_le_c₀ hlog_pos.le
      exact hzf₀ z (by linarith) hz1
    set F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    have htrunc_err :
        ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ ≤
          (48 / Real.pi) * x ^ 2 * Lx / T := by
      rw [psi1_eq_psi1Char_one]
      have h0 := Stage4ExplicitFormula.norm_psi1Char_sub_truncatedPerron_le
        (1 : DirichletCharacter ℂ 1) hx0 hc_gt1 hT_pos
      have hc_sub : c - 1 = 1 / (2 * Lx) := by dsimp only [c]; ring
      rw [hc_sub] at h0
      calc ‖Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x -
              Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖
          ≤ (6 * c / Real.pi) * x ^ (c + 1) / (1 / (2 * Lx) * T) := h0
        _ ≤ (6 * 2 / Real.pi) * (2 * x ^ 2) / (1 / (2 * Lx) * T) := by
            gcongr
        _ = (48 / Real.pi) * x ^ 2 * Lx / T := by
            field_simp [Real.pi_ne_zero, hLx_pos.ne', hT_pos.ne']; ring
    have hshift := perron_contour_shift_psi1 hx0 hσ_pos hσ_lt1 hc_gt1 hT_pos hzf_rect
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ u in σ_T..c, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      intro sgn hsgn
      have hle : σ_T ≤ c := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) fun u hu => ?_).trans ?_
      · rw [Set.uIoc_of_le hle] at hu
        set z : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hz_re : z.re = u := by simp [z]
        have hz_im : z.im = sgn * T := by simp [z]
        have hz_abs_im : |z.im| = T := by
          rw [hz_im, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
        have hz_re_lo : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
          rw [hz_re, hz_abs_im]
          have : c_star / LT ≤ c₁ / LT := div_le_div_of_nonneg_right hc_star_le_c₁ hLT_pos.le
          dsimp only [σ_T] at hu; linarith [hu.1]
        have hz_re_hi : z.re ≤ 2 := by rw [hz_re]; linarith [hu.2]
        have hnd := hbd₁ z hz_re_lo hz_re_hi (by rw [hz_abs_im]; linarith)
        rw [hz_abs_im] at hnd
        have hpow_norm : ‖(x : ℂ) ^ (z + 1)‖ ≤ x ^ (c + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre1 : (z + 1).re = u + 1 := by simp [hz_re]
          rw [hre1]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
        have hden_ge : T ^ 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : T ≤ ‖z‖ := by rw [← hz_abs_im]; exact Complex.abs_im_le_norm z
          have h2 : T ≤ ‖z + 1‖ := by
            have := Complex.abs_im_le_norm (z + 1)
            simpa [hz_abs_im] using this
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * ‖(x : ℂ) ^ (z + 1)‖ / ‖z * (z + 1)‖
            ≤ (C₁ * LT ^ 2) * x ^ (c + 1) / T ^ 2 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hnd hpow_norm (norm_nonneg _) (by positivity))
                (sq_pos_of_pos hT_pos) hden_ge
          _ = C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlen : c - σ_T ≤ 2 := by linarith
        calc C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * (c - σ_T)
            ≤ C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
    have htop_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd 1 (by norm_num)
    have hbot_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd (-1) (by norm_num)
    have hleft_cont : ContinuousOn (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      have hopen := isOpen_re_pos_zetaReg_ne_zero
      have hmap : Continuous (fun t : ℝ => (σ_T : ℂ) + (t : ℂ) * I) := by fun_prop
      have hmem : ∀ t ∈ Set.Icc (-T) T, (σ_T : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
        intro t ht
        refine ⟨by simp [hσ_pos], ?_⟩
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        rw [zetaReg_eq_mul_riemannZeta (by simp [hσ_pos]) hne1]
        exact mul_ne_zero (sub_ne_zero.mpr hne1)
          (hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1)
      have hnd_cont : ContinuousOn (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivZeta ((σ_T : ℂ) + (t : ℂ) * I))
          (Set.Icc (-T) T) := by
        have hreg_cont : ContinuousOn (fun t : ℝ => negLogDerivZetaReg ((σ_T : ℂ) + (t : ℂ) * I) +
            1 / ((σ_T : ℂ) + (t : ℂ) * I - 1)) (Set.Icc (-T) T) := by
          refine (differentiableOn_negLogDerivZetaReg.continuousOn.comp hmap.continuousOn hmem).add ?_
          refine continuousOn_const.div (by fun_prop) fun t _ h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        refine hreg_cont.congr fun t ht => ?_
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        have hnz : riemannZeta ((σ_T : ℂ) + (t : ℂ) * I) ≠ 0 :=
          hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1
        dsimp only [Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [negLogDerivZetaReg_eq_sub_pole (by simp [hσ_pos]) hne1 hnz]
        ring
      have hpow_cont : Continuous (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) := by
        have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have hEq : (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * (((σ_T : ℂ) + (t : ℂ) * I) + 1)) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (hnd_cont.mul hpow_cont.continuousOn).div (by fun_prop) fun t _ => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hint_seg : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) volume a b := by
      intro a b ha hab hb
      refine (hleft_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hsplit_left :
        ∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I) =
          (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith))
        (hint_seg (-1) 1 (by linarith) (by norm_num) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) 1 le_rfl (by linarith) (by linarith))
        (hint_seg 1 T (by linarith) (by linarith) le_rfl)
      rw [h1, h2]
    have hleft_tail_pt : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T →
        ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) / t ^ 2 := by
      intro t ht1 htT
      set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
      have hz_re : z.re = σ_T := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hlog_le : Real.log (|t| + 2) ≤ LT := Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
      have hlog_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
      have hz_re_lo : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
        rw [hz_re, hz_im]
        have h1 : c_star / LT ≤ c₁ / Real.log (|t| + 2) := by
          calc c_star / LT ≤ c_star / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
            _ ≤ c₁ / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_right hc_star_le_c₁ hlog_pos.le
        dsimp only [σ_T]; linarith
      have hnd := hbd₁ z hz_re_lo (by rw [hz_re]; linarith) (by rw [hz_im]; exact ht1)
      have hnd' : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ C₁ * LT ^ 2 := by
        rw [hz_im] at hnd
        exact hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le 2) hC₁.le)
      have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp [hz_re]
      have hden : t ^ 2 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul]
        have h1 : |t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
        have h2 : |t| ≤ ‖z + 1‖ := by
          have := Complex.abs_im_le_norm (z + 1); simpa [hz_im] using this
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
      have ht2_pos : 0 < t ^ 2 := by
        have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
        positivity
      dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
      rw [norm_div, norm_mul, hpow]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnd' (Real.rpow_nonneg hx0.le _))
        ht2_pos hden
    have hinv_sq_1T : ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) T) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      linarith
    have hinv_sq_neg : ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (-T) (-1 : ℝ), HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.2]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (-T) (-1 : ℝ)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      simp only [inv_neg, neg_neg, inv_one]
      linarith
    have hleft_pos_bd : ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (1 : ℝ) T := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.1])
      calc ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (1 : ℝ)..T, ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (1 : ℝ)..T, C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg 1 T (by linarith) (by linarith) le_rfl).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
              (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_1T (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_neg_bd : ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (-T) (-1 : ℝ) := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.2])
      calc ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (-T)..(-1 : ℝ), ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T)..(-1 : ℝ), C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith)).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_neg (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_mid_bd : ‖∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        4 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1)) fun t ht => ?_).trans ?_
      · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
        have hz_re : z.re = σ_T := by simp [z]
        have hz_im : z.im = t := by simp [z]
        have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hz_re] at this; simp at this; linarith
        have hreg := hbd₂' z (by rw [hz_re]; exact hσ_ge_c₂) (by rw [hz_re]; linarith)
          (by rw [hz_im, abs_le]; exact ⟨ht.1.le, ht.2⟩) hz1
        have hpole_bd : ‖(1 : ℂ) / (z - 1)‖ ≤ LT / c_star := by
          rw [norm_div, norm_one]
          have hre_sub : c_star / LT ≤ ‖z - 1‖ := by
            have := Complex.abs_re_le_norm (z - 1)
            rw [Complex.sub_re, hz_re, Complex.one_re, show σ_T - 1 = -(c_star / LT) by dsimp only [σ_T]; ring,
              abs_neg, abs_of_pos (div_pos hc_star_pos hLT_pos)] at this
            exact this
          have h1 : 1 / ‖z - 1‖ ≤ 1 / (c_star / LT) :=
            div_le_div_of_nonneg_left zero_le_one (div_pos hc_star_pos hLT_pos) hre_sub
          simpa [one_div_div] using h1
        have hnd_bd : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ (C₂ + 1 / c_star) * LT ^ 2 := by
          have htri : ‖-deriv riemannZeta z / riemannZeta z‖ ≤
              ‖(-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
            simpa [sub_add_cancel] using
              norm_add_le ((-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)) (1 / (z - 1))
          have hLT_le_sq : LT ≤ LT ^ 2 := by nlinarith
          have h1_le_sq : 1 ≤ LT ^ 2 := by nlinarith
          calc ‖-deriv riemannZeta z / riemannZeta z‖
              ≤ C₂ + LT / c_star := by linarith
            _ = C₂ * 1 + (1 / c_star) * LT := by ring
            _ ≤ C₂ * LT ^ 2 + (1 / c_star) * LT ^ 2 := by
                have h1 : C₂ * 1 ≤ C₂ * LT ^ 2 := mul_le_mul_of_nonneg_left h1_le_sq hC₂.le
                have h2 : (1 / c_star) * LT ≤ (1 / c_star) * LT ^ 2 :=
                  mul_le_mul_of_nonneg_left hLT_le_sq (by positivity)
                linarith
            _ = (C₂ + 1 / c_star) * LT ^ 2 := by ring
        have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [hz_re]
        have hden : 1 / 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : 1 / 2 ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z; rw [hz_re, abs_of_pos hσ_pos] at this; linarith
          have h2 : 1 ≤ ‖z + 1‖ := by
            have := Complex.abs_re_le_norm (z + 1)
            have hre1 : (z + 1).re = σ_T + 1 := by simp [hz_re]
            rw [hre1, abs_of_pos (by linarith)] at this; linarith
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul, hpow]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * x ^ (σ_T + 1) / ‖z * (z + 1)‖
            ≤ ((C₂ + 1 / c_star) * LT ^ 2) * x ^ (σ_T + 1) / (1 / 2) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hnd_bd (Real.rpow_nonneg hx0.le _)) (by norm_num) hden
          _ = 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by ring
      · norm_num
        linarith
    have hleft_bd : ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        2 * K_left * LT ^ 2 * x ^ (σ_T + 1) := by
      rw [hsplit_left]
      have htri1 := norm_add_le
        ((∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)))
        (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I))
      have htri2 := norm_add_le
        (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I))
        (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I))
      dsimp only [K_left]
      linarith
    have hshift_bd :
        ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      rw [hshift]
      have hnorm_2pi : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hnorm_2piI : ‖((2 * Real.pi * I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have htri :
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
          (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
        have h1 := norm_sub_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))
        have h2 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
        simp only [norm_mul, hnorm_2pi, hnorm_2piI] at h1 h2
        linarith
      have hterm_left : (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by
        calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * K_left * LT ^ 2 * x ^ (σ_T + 1)) :=
              mul_le_mul_of_nonneg_left hleft_bd (by positivity)
          _ = (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by field_simp [Real.pi_ne_zero]
      have hterm_horiz : ∀ Ival : ℂ, ‖Ival‖ ≤ 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 →
          (2 * Real.pi)⁻¹ * ‖Ival‖ ≤ (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
        intro Ival hIval
        have hxc_div : x ^ (c + 1) / T ^ 2 ≤ x ^ 2 / T := by
          have h1 : x ^ (c + 1) / T ^ 2 ≤ (2 * x ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right hx_pow_c (sq_nonneg T)
          have h2 : 2 * x ^ 2 / T ^ 2 ≤ x ^ 2 / T := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hT_pos) hT_pos]
            have hT2 : 2 * T ≤ T ^ 2 := by nlinarith
            nlinarith [sq_nonneg x]
          linarith
        calc (2 * Real.pi)⁻¹ * ‖Ival‖
            ≤ (2 * Real.pi)⁻¹ * (2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) :=
              mul_le_mul_of_nonneg_left hIval (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * (x ^ (c + 1) / T ^ 2) := by
              field_simp [Real.pi_ne_zero, hT_pos.ne']
          _ ≤ (C₁ / Real.pi) * LT ^ 2 * (x ^ 2 / T) :=
              mul_le_mul_of_nonneg_left hxc_div (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      have htop_h := hterm_horiz _ htop_bd
      have hbot_h := hterm_horiz _ hbot_bd
      change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤ _
      have hsum2 : (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T + (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T =
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      linarith
    have htotal : |psi1 x - x ^ 2 / 2| ≤
        (48 / Real.pi) * x ^ 2 * Lx / T +
        (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
        (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      have hcast : |psi1 x - x ^ 2 / 2| = ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ := by
        have h : (psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2) = (((psi1 x - x ^ 2 / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have htri : ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ ≤
          ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ +
          ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ := by
        have h1 := norm_add_le
          ((psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T)
          (Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2))
        rwa [sub_add_sub_cancel] at h1
      linarith
    have hx_left_exp : x ^ (σ_T + 1) ≤ x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
      have h1 : x ^ (σ_T + 1) = x ^ 2 * x ^ (-(c_star / LT)) := by
        rw [show σ_T + 1 = (2 : ℝ) + (-(c_star / LT)) by dsimp only [σ_T]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (-(c_star / LT)) = Real.exp (-(c_star * Lx / LT)) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]; congr 1; ring
      have hexp_le : -(c_star * Lx / LT) ≤ -α * Real.sqrt Lx := by
        have hsqrt_pos : 0 < Real.sqrt Lx := Real.sqrt_pos.mpr hLx_pos
        have hdiv : α * Real.sqrt Lx ≤ c_star * Lx / LT := by
          rw [le_div_iff₀ hLT_pos]
          calc α * Real.sqrt Lx * LT
              ≤ α * Real.sqrt Lx * (2 * (α * Real.sqrt Lx)) :=
                mul_le_mul_of_nonneg_left hLT_le (by positivity)
            _ = 2 * α ^ 2 * (Real.sqrt Lx) ^ 2 := by ring
            _ = 2 * (c_star / 2) * Lx := by rw [hα_sq, Real.sq_sqrt hLx_pos.le]
            _ = c_star * Lx := by ring
        linarith
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg x)
    have hinvT : (1 : ℝ) / T = Real.exp (-α * Real.sqrt Lx) := by
      rw [hT_def, one_div, ← Real.exp_neg]; congr 1; ring
    have hLT_sq : LT ^ 2 ≤ (4 * α ^ 2) * Lx := by
      have h1 := pow_le_pow_left₀ hLT_pos.le hLT_le 2
      have h2 : (2 * (α * Real.sqrt Lx)) ^ 2 = (4 * α ^ 2) * Lx := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hLx_pos.le]; ring
      linarith
    have habsorb : Lx * Real.exp (-α * Real.sqrt Lx) ≤ (16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx) := by
      have hsplit : Real.exp (-α * Real.sqrt Lx) =
          Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) * Real.exp (-c_fin * Real.sqrt Lx) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_fin]; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hu_nn : 0 ≤ (α / 4) * Real.sqrt Lx := by positivity
      have hsq_id : Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) =
          (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := by
        have h1 : Lx = (16 / α ^ 2) * ((α / 4) * Real.sqrt Lx) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLx_pos.le]
          field_simp [hα_pos.ne']; ring
        have h2 := congrArg (· * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) h1
        simpa only [mul_assoc] using h2
      calc Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))
          = (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := hsq_id
        _ ≤ (16 / α ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_neg_two_le_one hu_nn) (by positivity)
        _ = 16 / α ^ 2 := mul_one _
    have hterm1 : (48 / Real.pi) * x ^ 2 * Lx / T =
        (48 / Real.pi) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]; ring
    have hterm2 : (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) ≤
        ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      calc (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1)
          ≤ (K_left / Real.pi) * ((4 * α ^ 2) * Lx) * (x ^ 2 * Real.exp (-α * Real.sqrt Lx)) := by
            gcongr
        _ = ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    have hterm3 : (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T ≤
        ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]
      calc (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 * Real.exp (-α * Real.sqrt Lx)
          ≤ (2 * C₁ / Real.pi) * ((4 * α ^ 2) * Lx) * x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
            gcongr
        _ = ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    calc |psi1 x - x ^ 2 / 2|
        ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by linarith
      _ ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * ((16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx)) := by
          gcongr
      _ = K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt Lx) := by dsimp only [K_large]; ring
  set C_small : ℝ := (13 / 2) * Real.exp (c_fin * Real.sqrt (Real.log x₀))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c_fin, hc_fin_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hge : x₀ ≤ x
  · exact (hlarge x hge).trans (by gcongr; exact le_max_left _ _)
  · push Not at hge
    have hpsi1_le : psi1 x ≤ 6 * x ^ 2 := by
      have h1 : psi1 x ≤ x * HilbertDB.RHDirect.chebyshevPsi x := by
        unfold psi1 HilbertDB.RHDirect.chebyshevPsi
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hmax : max (x - (n : ℝ)) 0 ≤ x := max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      have h2 := Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith : 1 ≤ x)
      nlinarith
    have habs_le : |psi1 x - x ^ 2 / 2| ≤ (13 / 2) * x ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [psi1_nonneg x]
    have hexp_ge : Real.exp (-c_fin * Real.sqrt (Real.log x₀)) ≤ Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have hlog : Real.log x ≤ Real.log x₀ := Real.log_le_log (by linarith) hge.le
      have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x₀) := Real.sqrt_le_sqrt hlog
      nlinarith
    have hcancel : C_small * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) = 13 / 2 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c_fin * Real.sqrt (Real.log x₀) + -c_fin * Real.sqrt (Real.log x₀) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |psi1 x - x ^ 2 / 2|
        ≤ (13 / 2) * x ^ 2 := habs_le
      _ = C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) := by
          rw [← hcancel]; ring
      _ ≤ C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr
      _ ≤ C_fin * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
theorem psi1_diff_sandwich {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * Chebyshev.psi x ≤ psi1 (x + h) - psi1 x ∧
    psi1 (x + h) - psi1 x ≤ h * Chebyshev.psi (x + h) := by
  have hpsi_eq : ∀ y : ℝ, Chebyshev.psi y = HilbertDB.RHDirect.chebyshevPsi y := fun y =>
    (Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi y).symm
  rw [hpsi_eq x, hpsi_eq (x + h)]
  have hfl_le : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
  have hsub : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (⌊x + h⌋₊ + 1) := Finset.range_mono hfl_le
  have hpsi1_ext : psi1 x = ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0 := by
    unfold psi1
    refine Finset.sum_subset hsub fun n _ hn => ?_
    have hgt : ⌊x⌋₊ + 1 ≤ n := by simpa [Finset.mem_range] using hn
    have hnx : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
    rw [max_eq_right (by linarith), mul_zero]
  have hdiff : psi1 (x + h) - psi1 x =
      ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
    rw [hpsi1_ext]
    unfold psi1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdiff]
  constructor
  ·
    unfold HilbertDB.RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.range (⌊x⌋₊ + 1), h * Λ n
        = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_le : (n : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            (Nat.floor_le hx)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      _ ≤ ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
          refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
          rw [sub_nonneg]
          exact max_le_max (by linarith) le_rfl
  ·
    unfold HilbertDB.RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hstep : max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0 ≤ h := by
      rcases le_or_gt (n : ℝ) x with hle | hgt
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), sub_zero]
        exact max_le (by linarith) hh
    have h1 := mul_le_mul_of_nonneg_left hstep (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith
set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, C, hC, hpsi1⟩ := effective_pnt_psi1
  set c' : ℝ := c / 4 with hc'_def
  have hc'_pos : 0 < c' := by positivity
  set K_large : ℝ := 1 / 4 + 20 * C
  have hK_large_pos : 0 < K_large := by positivity
  have hge4 : ∀ x : ℝ, 4 ≤ x →
      |Chebyshev.psi x - x| ≤ K_large * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
    intro x hx4
    have hx2 : 2 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have hLx_pos : 0 < Lx := Real.log_pos (by linarith)
    set E_val : ℝ := Real.exp (-c' * Real.sqrt Lx) with hE_def
    have hE_pos : 0 < E_val := Real.exp_pos _
    have hE_le1 : E_val ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg Lx])
    set h : ℝ := (x / 2) * E_val with hh_def
    have hh_pos : 0 < h := by positivity
    have hh_le_half : h ≤ x / 2 := by nlinarith
    have hxh_ge2 : 2 ≤ x - h := by linarith
    have hxh_le : x - h ≤ x := by linarith
    have hxph_ge2 : 2 ≤ x + h := by linarith
    have hxph_le2x : x + h ≤ 2 * x := by linarith
    have hexp_half : Real.exp (-c * Real.sqrt (Real.log (x - h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx / 2 ≤ Real.log (x - h) := by
        have h1 : x / 2 ≤ x - h := by linarith
        have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
        rw [Real.log_div hx0.ne' two_ne_zero] at h2
        have hlog4 : 2 * Real.log 2 ≤ Lx := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx4
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at this
          simpa [Lx] using this
        linarith
      have hsqrt_ge : Real.sqrt Lx / 2 ≤ Real.sqrt (Real.log (x - h)) := by
        have hsq : (Real.sqrt Lx / 2) ^ 2 ≤ Real.log (x - h) := by
          rw [div_pow, Real.sq_sqrt hLx_pos.le]; norm_num; linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_x : Real.exp (-c * Real.sqrt Lx) ≤ E_val ^ 2 := by
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg Lx]
    have hexp_plus : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
      have h1 : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-c * Real.sqrt Lx) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.sqrt_le_sqrt hlog_ge]
      exact h1.trans hexp_x
    have hE_sub : |psi1 (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x - h) - (x - h) ^ 2 / 2|
          ≤ C * (x - h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x - h))) := hpsi1 (x - h) hxh_ge2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by
            have hsq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
            gcongr
    have hE_cur : |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 x - x ^ 2 / 2|
          ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt Lx) := hpsi1 x hx2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by gcongr
    have hE_add : |psi1 (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x + h) - (x + h) ^ 2 / 2|
          ≤ C * (x + h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x + h))) := hpsi1 (x + h) hxph_ge2
        _ ≤ C * (2 * x) ^ 2 * E_val ^ 2 := by
            have hsq : (x + h) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
            gcongr
        _ = 4 * C * x ^ 2 * E_val ^ 2 := by ring
    have hup_sand := (psi1_diff_sandwich hx0.le hh_pos.le).1
    have hlo_sand := (psi1_diff_sandwich (by linarith : 0 ≤ x - h) hh_pos.le).2
    rw [sub_add_cancel] at hlo_sand
    rw [abs_le]
    constructor
    ·
      have h1 : h * Chebyshev.psi x ≥ h * x - h ^ 2 / 2 +
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [show x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 by ring]
      have h2 : -(2 * C * x ^ 2 * E_val ^ 2) ≤
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [(abs_le.mp hE_cur).1, (abs_le.mp hE_sub).2]
      have h3 : h * (Chebyshev.psi x - x) ≥ -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : -((1 / 4 + 4 * C) * x * E_val) ≤ Chebyshev.psi x - x := by
        have hrhs : h * (-((1 / 4 + 4 * C) * x * E_val)) = -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (-((1 / 4 + 4 * C) * x * E_val)) ≤ h * (Chebyshev.psi x - x) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
    ·
      have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 +
          (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) := by
        linarith [show (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 by ring]
      have h2 : (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) ≤
          5 * C * x ^ 2 * E_val ^ 2 := by
        linarith [(abs_le.mp hE_add).2, (abs_le.mp hE_cur).1]
      have h3 : h * (Chebyshev.psi x - x) ≤ h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : Chebyshev.psi x - x ≤ (1 / 4 + 10 * C) * x * E_val := by
        have hrhs : h * ((1 / 4 + 10 * C) * x * E_val) = h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (Chebyshev.psi x - x) ≤ h * ((1 / 4 + 10 * C) * x * E_val) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
  set C_small : ℝ := 7 * Real.exp (c' * Real.sqrt (Real.log 4))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c', hc'_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hx4 : 4 ≤ x
  · exact (hge4 x hx4).trans (by gcongr; exact le_max_left _ _)
  · push Not at hx4
    have hpsi_le : Chebyshev.psi x ≤ 6 * x := by
      rw [← Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi]
      exact Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ 7 * x := by
      rw [abs_le]; constructor <;> linarith
    have hexp_ge : Real.exp (-c' * Real.sqrt (Real.log 4)) ≤ Real.exp (-c' * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have hsqrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx4.le)
      nlinarith
    have hcancel : C_small * Real.exp (-c' * Real.sqrt (Real.log 4)) = 7 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c' * Real.sqrt (Real.log 4) + -c' * Real.sqrt (Real.log 4) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |Chebyshev.psi x - x|
        ≤ 7 * x := habs
      _ = C_small * x * Real.exp (-c' * Real.sqrt (Real.log 4)) := by rw [← hcancel]; ring
      _ ≤ C_small * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr
      _ ≤ C_fin * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr; exact le_max_right _ _
end HilbertDB.RHDirect.Stage6EffectivePNT
end
end
/- Adapted from OpenAI, openai/math, OAI.NumberTheory.Jacobsthal
   0364b3e06d1c3b91010358658966a9ae79491f15 (Apache-2.0).
   裁剪依赖，重组证明，适配 Lean 4.33.1。 -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。
-/
/- 算术级数估计采用上述 Salt 的轮廓积分、OpenAI 的恢复与 Abel 分部求和，
   以实零点下界控制例外项。另用 PrimeNumberTheoremAnd 的 integral_log_inv。 -/
set_option maxHeartbeats 800000 in
section
section
namespace Salt.LS
open ArithmeticFunction
noncomputable def psiChi {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q)
noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n
noncomputable def psiTot (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, vonMangoldt n
end Salt.LS
end
section
namespace Salt.SW
open Salt.LS ArithmeticFunction Finset ComplexConjugate
noncomputable def psi1Chi {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n)
noncomputable def psi1AP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), vonMangoldt n * (x - n)
noncomputable def psiAPr (x : ℝ) (q a : ℕ) : ℝ := psiAP ⌊x⌋₊ q a
theorem psi1Chi_eq_sum_psi1AP {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    psi1Chi x χ
      = ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n % q ∈ Finset.range q := fun n _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q)))
  have step1 : psi1Chi x χ = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
    rw [psi1Chi, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n))]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' : a % q = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
    have hcast : (psi1AP x q a : ℂ) = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a),
        (vonMangoldt n : ℂ) * ((x : ℂ) - n) := by
      unfold psi1AP
      rw [ha', Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun n _ => by push_cast; ring)
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_filter] at hn
    have hnq : (n : ZMod q) = (a : ZMod q) := by rw [← ZMod.natCast_mod n q, hn.2]
    rw [hnq]; ring
  have step2 : ∑ a ∈ S, χ (a : ZMod q) * (psi1AP x q a : ℂ)
      = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : Nat.Coprime q a
    · simp [hc]
    · have hnu : ¬ IsUnit (a : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact fun h => hc h.symm
      simp [hc, MulChar.map_nonunit χ hnu]
  rw [step1, ← step2]
theorem psi1_fold {q : ℕ} [NeZero q] (x : ℝ) {a : ℕ} (ha : a < q) (hcop : Nat.Coprime q a) :
    (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ)
      = (q.totient : ℂ) * (psi1AP x q a : ℂ) := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have haS : a ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨ha, hcop⟩
  have hau : IsUnit (a : ZMod q) := by rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
  have conj_a : ∀ χ : DirichletCharacter ℂ q,
      (starRingEnd ℂ) (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
    intro χ
    have hmul : χ ((a : ZMod q)⁻¹) * χ (a : ZMod q) = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hau (a : ZMod q)).mpr rfl, map_one]
    have hne : χ (a : ZMod q) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    have hinv : (χ (a : ZMod q))⁻¹ * χ (a : ZMod q) = 1 := inv_mul_cancel₀ hne
    have final : χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ :=
      mul_right_cancel₀ hne (hmul.trans hinv.symm)
    rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact final.symm
  calc ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ
      = ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * ∑ b ∈ S, χ (b : ZMod q) * (psi1AP x q b : ℂ) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [conj_a χ, psi1Chi_eq_sum_psi1AP x χ]
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ b ∈ S,
          (psi1AP x q b : ℂ) * (χ ((a : ZMod q)⁻¹) * χ (b : ZMod q)) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * χ (b : ZMod q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) *
          (if (a : ZMod q) = (b : ZMod q) then (q.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hau (b : ZMod q)]
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) * (if a = b then (q.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hbb : b < q := Finset.mem_range.mp (Finset.mem_filter.mp (hS ▸ hb)).1
        have hcongr : ((a : ZMod q) = (b : ZMod q)) = (a = b) := by
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hbb]
        simp only [hcongr]
    _ = (q.totient : ℂ) * (psi1AP x q a : ℂ) := by
        rw [Finset.sum_eq_single a
          (fun b _ hne => by rw [if_neg (Ne.symm hne), mul_zero])
          (fun h => absurd haS h)]
        rw [if_pos rfl]; ring
theorem psi1AP_nonneg {x : ℝ} (hx : 0 ≤ x) (q a : ℕ) : 0 ≤ psi1AP x q a := by
  unfold psi1AP
  refine Finset.sum_nonneg (fun n hn => ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hx)
  exact mul_nonneg vonMangoldt_nonneg (by linarith)
theorem psi1AP_sandwich {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    (y - x) * psiAPr x q a ≤ psi1AP y q a - psi1AP x q a
      ∧ psi1AP y q a - psi1AP x q a ≤ (y - x) * psiAPr y q a := by
  have hy : 0 ≤ y := le_trans hx hxy
  set Fx := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q) with hFx
  set Fy := (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q) with hFy
  have hfloor : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hsub : Fx ⊆ Fy := by
    intro n hn
    rw [hFx, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hFy, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1.1, le_trans hn.1.2 hfloor⟩, hn.2⟩
  have hpsiAPr_x : psiAPr x q a = ∑ n ∈ Fx, vonMangoldt n := by rw [psiAPr, psiAP, ← hFx]
  have hpsiAPr_y : psiAPr y q a = ∑ n ∈ Fy, vonMangoldt n := by rw [psiAPr, psiAP, ← hFy]
  have hsplit : ∑ n ∈ Fy, vonMangoldt n * (y - n)
      = ∑ n ∈ Fx, vonMangoldt n * (y - n) + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hLamsplit : ∑ n ∈ Fy, vonMangoldt n
      = ∑ n ∈ Fx, vonMangoldt n + ∑ n ∈ Fy \ Fx, vonMangoldt n := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hdiff : psi1AP y q a - psi1AP x q a
      = (y - x) * psiAPr x q a + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
    have e1 : psi1AP y q a = ∑ n ∈ Fx, vonMangoldt n * (y - n)
        + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by rw [psi1AP, ← hFy]; exact hsplit
    have e2 : psi1AP x q a = ∑ n ∈ Fx, vonMangoldt n * (x - n) := by rw [psi1AP, ← hFx]
    have e3 : ∑ n ∈ Fx, vonMangoldt n * (y - n) - ∑ n ∈ Fx, vonMangoldt n * (x - n)
        = (y - x) * psiAPr x q a := by
      rw [hpsiAPr_x, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    rw [e1, e2]; linarith [e3]
  have hpsiAPr_diff : psiAPr y q a - psiAPr x q a = ∑ n ∈ Fy \ Fx, vonMangoldt n := by
    rw [hpsiAPr_x, hpsiAPr_y, hLamsplit]; ring
  refine ⟨?_, ?_⟩
  ·
    have hrem_nonneg : 0 ≤ ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
      refine Finset.sum_nonneg (fun n hn => ?_)
      rw [Finset.mem_sdiff, hFy, Finset.mem_filter, Finset.mem_Icc] at hn
      have hnx : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.1.1.2) (Nat.floor_le hy)
      exact mul_nonneg vonMangoldt_nonneg (by linarith)
    linarith [hdiff]
  ·
    have hR_le : ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n)
        ≤ (y - x) * ∑ n ∈ Fy \ Fx, vonMangoldt n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      rw [Finset.mem_sdiff] at hn
      obtain ⟨hnFy, hnFx⟩ := hn
      rw [hFy, Finset.mem_filter, Finset.mem_Icc] at hnFy
      have hnx_up : ⌊x⌋₊ < n := by
        by_contra h
        exact hnFx (by
          rw [hFx, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hnFy.1.1, not_lt.mp h⟩, hnFy.2⟩)
      have hxn : (x : ℝ) ≤ n := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnx_up)
        linarith
      have hle : y - (n : ℝ) ≤ y - x := by linarith
      calc vonMangoldt n * (y - n) ≤ vonMangoldt n * (y - x) :=
            mul_le_mul_of_nonneg_left hle vonMangoldt_nonneg
        _ = (y - x) * vonMangoldt n := by ring
    rw [hdiff]
    have : (y - x) * ∑ n ∈ Fy \ Fx, vonMangoldt n = (y - x) * (psiAPr y q a - psiAPr x q a) := by
      rw [hpsiAPr_diff]
    nlinarith [hR_le, this]
theorem psi1AP_sub_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    (y - x) * psiAPr x q a ≤ psi1AP y q a - psi1AP x q a :=
  (psi1AP_sandwich hx hxy q a).1
theorem psi1AP_sub_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    psi1AP y q a - psi1AP x q a ≤ (y - x) * psiAPr y q a :=
  (psi1AP_sandwich hx hxy q a).2
theorem neg_logDeriv_LSeries_eq_LSeries_twist {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) s / LSeries (fun u : ℕ ↦ (χ u : ℂ)) s = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s :=
  (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm
end Salt.SW
end
section
namespace Salt.SW
open Complex Metric DirichletCharacter
theorem LFunction_center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hLS : LFunction χ s = LSeries (χ ·) s := LFunction_eq_LSeries χ hs1
  have hsum : LSeriesSummable (χ ·) s := LSeriesSummable_of_one_lt_re χ hs1
  set g : ℕ → ℂ := LSeries.term (χ ·) s with hg
  have hgsum : Summable g := hsum
  set T : ℂ := ∑' n, g (n + 2) with hT
  have hg0 : g 0 = 0 := LSeries.term_zero _ _
  have hg1 : g 1 = 1 := by rw [hg, LSeries.term_of_ne_zero (by norm_num)]; simp
  have hrange2 : (∑ i ∈ Finset.range 2, g i) = 1 := by
    simp [Finset.sum_range_succ, hg0, hg1]
  have hsum_eq : (∑ i ∈ Finset.range 2, g i) + T = ∑' n, g n := by
    rw [hT]; exact hgsum.sum_add_tsum_nat_add 2
  have hL1T : LFunction χ s = 1 + T := by
    rw [hLS]
    have hdef : LSeries (χ ·) s = ∑' n, g n := rfl
    rw [hdef, ← hsum_eq, hrange2]
  have hterm_le : ∀ n : ℕ, ‖g (n + 2)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hbase : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hpow : ((n : ℝ) + 2) ^ (2 : ℝ) ≤ ((n : ℝ) + 2) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    have hstep1 : ‖g (n + 2)‖ ≤ 1 / ((n : ℝ) + 2) ^ s.re := by
      rw [hg, LSeries.norm_term_eq, if_neg (by omega), hcast]
      have hnb : ‖χ ((n + 2 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      gcongr
    have hstep2 : (1 : ℝ) / ((n : ℝ) + 2) ^ s.re ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [← Real.rpow_two]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) 2) hpow
    exact le_trans hstep1 hstep2
  have hzsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have htailsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
    have h := (summable_nat_add_iff 2).mpr hzsum
    refine h.congr (fun n => ?_); congr 1; push_cast; ring
  have htailVal : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have hz : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    have hshift := hzsum.sum_add_tsum_nat_add 2
    have hr2 : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    have hcong : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)
        = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
      refine tsum_congr (fun n => ?_); congr 1; push_cast; ring
    rw [hr2, hcong, hz] at hshift
    linarith
  have hnormsum : Summable (fun n : ℕ => ‖g (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htailsum
  have hTnorm : ‖T‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    calc ‖T‖ = ‖∑' n, g (n + 2)‖ := by rw [hT]
      _ ≤ ∑' n, ‖g (n + 2)‖ := norm_tsum_le_tsum_norm hnormsum
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := hnormsum.tsum_le_tsum hterm_le htailsum
      _ = Real.pi ^ 2 / 6 - 1 := htailVal
  have heq : (1 : ℂ) + T + -T = 1 := by ring
  have hle := norm_add_le ((1 : ℂ) + T) (-T)
  rw [heq, norm_neg, norm_one] at hle
  rw [hL1T]
  have hpisq : Real.pi ^ 2 < 10.5 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  linarith [hle, hTnorm]
open MeromorphicOn in
theorem LFunction_zero_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (t₀ : ℝ) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hbnd : ∀ z ∈ sphere (2 + (t₀ : ℂ) * I) R, ‖LFunction χ z‖ ≤ M) :
    ((∑ᶠ u, divisor (LFunction χ) (closedBall (2 + (t₀ : ℂ) * I) r) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (R / r) := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hRpos : 0 < R := hr.trans hrR
  have habsr : |r| = r := abs_of_pos hr
  have habsR : |R| = R := abs_of_pos hRpos
  have hcenter : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hcnorm : (0 : ℝ) < ‖LFunction χ c‖ := by linarith
  have hcne : LFunction χ c ≠ 0 := by
    intro h; rw [h, norm_zero] at hcnorm; exact lt_irrefl 0 hcnorm
  have hdiff : DifferentiableOn ℂ (LFunction χ) Set.univ :=
    (differentiable_LFunction hχ).differentiableOn
  have hana : AnalyticOnNhd ℂ (LFunction χ) (closedBall c |R|) :=
    (hdiff.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hana.sum_divisor_le (by rw [habsr]; exact hr) (by rw [habsr, habsR]; exact hrR)
    hM hcne (by rw [habsR]; exact hbnd)
  rw [habsr] at hjensen
  refine le_trans hjensen ?_
  have hRr : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos hRr
  have hMpos : (0 : ℝ) < M := by linarith
  have hle1 : M / ‖LFunction χ c‖ ≤ 4 * M := by
    rw [div_le_iff₀ hcnorm]; nlinarith only [hM, hcenter]
  have hlog : Real.log (M / ‖LFunction χ c‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos hMpos hcnorm) hle1
  rw [div_le_div_iff_of_pos_right hlogpos]
  exact hlog
theorem norm_deriv_le_of_re_le {g : ℂ → ℂ} {M R ρ s : ℝ} {w : ℂ}
    (hM : 0 < M) (hdiff : DifferentiableOn ℂ g (ball 0 R))
    (hg0 : g 0 = 0) (hgM : ∀ z ∈ ball (0 : ℂ) R, (g z).re ≤ M)
    (hs : 0 < s) (hw : ‖w‖ ≤ ρ) (hlt : ρ + s < R) :
    ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (s * (R - ρ - s)) := by
  have hρ : 0 ≤ ρ := le_trans (norm_nonneg w) hw
  have hRpos : 0 < R := by linarith
  have hmaps : Set.MapsTo g (ball (0 : ℂ) R) {z | z.re ≤ M} := fun z hz => hgM z hz
  have hsub : closedBall w s ⊆ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
    linarith
  have hdcc : DiffContOnCl ℂ g (ball w s) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball w hs.ne']
    exact hdiff.mono hsub
  have hC : ∀ z ∈ sphere w s, ‖g z‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hzball : z ∈ ball (0 : ℂ) R :=
      hsub (by rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hz)
    have hbc := Complex.borelCaratheodory_zero hM hdiff hmaps hRpos hzball hg0
    have hznorm : ‖z‖ ≤ ρ + s := by
      have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
        have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
      linarith
    have hzlt : ‖z‖ < R := by rw [mem_ball, dist_zero_right] at hzball; exact hzball
    have hd1 : (0 : ℝ) < R - ‖z‖ := by linarith
    have hd2 : (0 : ℝ) < R - ρ - s := by linarith
    calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
      _ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
          rw [div_le_div_iff₀ hd1 hd2]
          have hprod : (0 : ℝ) ≤ 2 * M * R * (ρ + s - ‖z‖) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hRpos.le) (by linarith)
          linarith only [hprod]
  have hfin := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hdcc hC
  calc ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) / s := hfin
    _ = 2 * M * (ρ + s) / (s * (R - ρ - s)) := by rw [div_div, mul_comm (R - ρ - s) s]
end Salt.SW
end
section
namespace Salt.LS
open scoped BigOperators
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
@[simp] lemma e_zero : e 0 = 1 := by
  unfold e; simp
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring
@[simp] lemma e_one : e 1 = 1 := by
  have : e 1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e_add, e_one, mul_one]
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
lemma continuous_e : Continuous e := by
  unfold e; fun_prop
lemma continuous_expSum (N : ℕ) (a : ℕ → ℂ) : Continuous (expSum N a) := by
  unfold expSum
  apply continuous_finsetSum
  intro n _
  unfold e
  fun_prop
end Salt.LS
end
section
namespace Salt.LS
open scoped BigOperators
open AddChar DirichletCharacter ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem gaussSum_normSq_of_primitive (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod q) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (q : ℝ) := by
  have hR : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]; exact Nat.pos_of_ne_zero (NeZero.ne q)
  have hψconj : ∀ x : ZMod q, conj (ψ x) = ψ (-x) := fun x => by
    rw [AddChar.starComp_apply hR, AddChar.inv_apply]
  have hconj : ∀ n : ZMod q, conj (χ n) = χ⁻¹ n := fun n => by
    rw [starRingEnd_apply, MulChar.star_apply']
  have hnn : ∀ n : ZMod q, χ⁻¹ n * conj (χ⁻¹ n) = χ n * conj (χ n) := fun n => by
    rw [← hconj n, Complex.conj_conj]; ring
  have hG : ∀ n : ZMod q, gaussSum χ (ψ.mulShift n) = χ⁻¹ n * gaussSum χ ψ :=
    fun n => gaussSum_mulShift_of_isPrimitive ψ hχ n
  have hexp : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) = ∑ a : ZMod q, χ a * ψ (n * a) := fun _ => rfl
  have Gn_conj : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
        = ∑ a : ZMod q, ∑ b : ZMod q, χ a * conj (χ b) * ψ (n * (a - b)) := by
    intro n
    rw [hexp n, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), hψconj (n * b)]
    have hcomb : ψ (n * a) * ψ (-(n * b)) = ψ (n * (a - b)) := by
      rw [← AddChar.map_add_eq_mul, show n * a + -(n * b) = n * (a - b) from by ring]
    calc χ a * ψ (n * a) * (conj (χ b) * ψ (-(n * b)))
        = χ a * conj (χ b) * (ψ (n * a) * ψ (-(n * b))) := by ring
      _ = χ a * conj (χ b) * ψ (n * (a - b)) := by rw [hcomb]
  have hI : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by
    simp_rw [Gn_conj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hstep : ∀ b : ZMod q,
        ∑ n : ZMod q, χ a * conj (χ b) * ψ (n * (a - b))
          = χ a * conj (χ b) * (if a = b then (q : ℂ) else 0) := fun b => by
      rw [← Finset.mul_sum, AddChar.sum_mulShift (a - b) hψ, ZMod.card]
      congr 1
      simp only [Nat.cast_ite, Nat.cast_zero, sub_eq_zero]
    simp_rw [hstep, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ a (fun b => χ a * conj (χ b) * (q : ℂ))]
    rw [if_pos (Finset.mem_univ a)]
    ring
  have hII : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hG n, map_mul, ← hnn n]
    ring
  have key : (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by rw [← hII, hI]
  have hSumCast : (∑ a : ZMod q, χ a * conj (χ a))
      = ((∑ a : ZMod q, ‖χ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj']; norm_cast
  have hτ : gaussSum χ ψ * conj (gaussSum χ ψ) = ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; norm_cast
  rw [hSumCast, hτ] at key
  have keyR : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (q : ℝ) * ∑ a : ZMod q, ‖χ a‖ ^ 2 := by exact_mod_cast key
  have hS : (∑ a : ZMod q, ‖χ a‖ ^ 2) ≠ 0 := by
    have hpos : 0 < ∑ a : ZMod q, ‖χ a‖ ^ 2 := by
      apply Finset.sum_pos'
      · intro a _; positivity
      · refine ⟨1, Finset.mem_univ 1, ?_⟩
        rw [MulChar.map_one, norm_one]; norm_num
    exact ne_of_gt hpos
  have hcancel : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (∑ a : ZMod q, ‖χ a‖ ^ 2) * (q : ℝ) := by rw [keyR]; ring
  exact mul_left_cancel₀ hS hcancel
theorem gaussSum_normSq (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ ^ 2 = (q : ℝ) :=
  gaussSum_normSq_of_primitive χ hχ (ZMod.isPrimitive_stdAddChar q)
theorem gaussSum_ne_zero (hχ : χ.IsPrimitive) :
    gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 0 := by
  have hnorm := gaussSum_normSq χ hχ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  intro h
  rw [h, norm_zero] at hnorm
  have hq0 : (q : ℝ) = 0 := by rw [← hnorm]; norm_num
  linarith
omit [NeZero q] in
theorem isPrimitive_inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  have h : χ⁻¹.conductor = q := by rw [DirichletCharacter.conductor_inv]; exact hχ
  exact h
theorem dirichlet_inversion (hχ : χ.IsPrimitive) (n : ZMod q) :
    ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  calc ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = gaussSum χ⁻¹ ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift n) := by
        simp only [gaussSum, AddChar.mulShift_apply]
    _ = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
        rw [gaussSum_mulShift_of_isPrimitive _ hχ', inv_inv]
theorem dirichlet_inversion' (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ))⁻¹
        * ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  rw [dirichlet_inversion χ hχ n, mul_comm (χ n),
    ← mul_assoc, inv_mul_cancel₀ (gaussSum_ne_zero χ⁻¹ hχ'), one_mul]
theorem stdAddChar_eq_e (a : ZMod q) :
    (ZMod.stdAddChar a : ℂ) = e ((a.val : ℝ) / q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  unfold e
  congr 1
  push_cast
  ring
end Salt.LS
end
section
namespace Salt.LS
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|
@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]
theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _
theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)
theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0
theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2
theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring
theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]
theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _
theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]
end Salt.LS
end
section
namespace Salt.BV
open scoped BigOperators
open Salt.LS
lemma chord (θ : ℝ) : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := by
  have hdd : dist₁ θ 0 = |θ - (round θ : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  have hnorm : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have he : e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
      unfold e; congr 1; push_cast; ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
        show (2 * Real.pi * θ) / 2 = Real.pi * θ from by ring,
        Real.norm_eq_abs, abs_mul, abs_two]
  have hsin_eq :
      |Real.sin (Real.pi * (θ - (round θ : ℝ)))| = |Real.sin (Real.pi * θ)| := by
    rw [show Real.pi * (θ - (round θ : ℝ)) = Real.pi * θ - (round θ : ℝ) * Real.pi from by ring,
        Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hsin : 2 * dist₁ θ 0 ≤ |Real.sin (Real.pi * θ)| := by
    rw [hdd, ← hsin_eq]
    have hle : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hh : |θ - (round θ : ℝ)| ≤ 1 / 2 := by rw [← hdd]; exact dist₁_le_half θ 0
      nlinarith [Real.pi_pos, hh]
    have hj := Real.mul_abs_le_abs_sin hle
    have hcompute :
        2 / Real.pi * |Real.pi * (θ - (round θ : ℝ))| = 2 * |θ - (round θ : ℝ)| := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
    rw [hcompute] at hj
    exact hj
  rw [hnorm]; linarith [hsin]
lemma geom_e_bound (θ : ℝ) (t : ℕ) (hd : 0 < dist₁ θ 0) :
    ‖∑ m ∈ Finset.range t, (e θ) ^ m‖ ≤ 1 / (2 * dist₁ θ 0) := by
  have hchord : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := chord θ
  have hpos : 0 < ‖e θ - 1‖ := lt_of_lt_of_le (by linarith) hchord
  have hzne : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hnum : ‖(e θ) ^ t - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ t - 1‖ ≤ ‖(e θ) ^ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hdpos2 : (0 : ℝ) < 2 * dist₁ θ 0 := by linarith
  rw [geom_sum_eq hzne t, norm_div, div_le_iff₀ hpos]
  calc ‖(e θ) ^ t - 1‖ ≤ 2 := hnum
    _ = 1 / (2 * dist₁ θ 0) * (4 * dist₁ θ 0) := by
        rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_iff hdpos2.ne']; ring
    _ ≤ 1 / (2 * dist₁ θ 0) * ‖e θ - 1‖ := by
        apply mul_le_mul_of_nonneg_left hchord
        exact le_of_lt (one_div_pos.mpr hdpos2)
lemma dist_lb (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hf0 : (0 : ℝ) < f := by linarith
  have hfne : (f : ℝ) ≠ 0 := hf0.ne'
  have hkfpos : (0 : ℝ) < (k : ℝ) / (f : ℝ) := div_pos hkR hf0
  have key : ∀ n : ℤ,
      (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ |(k : ℝ) / (f : ℝ) - (n : ℝ)| := by
    intro n
    have h1 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ (k : ℝ) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hf0.le]
    have h2 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ ((f : ℝ) - k) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg ((f : ℝ) - k)) hf0.le]
    rcases le_or_gt (n : ℝ) 0 with hn | hn
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnZ
      have hkf1 : (k : ℝ) / (f : ℝ) < 1 := by rw [div_lt_one hf0]; exact hkfR
      rw [abs_of_nonpos (by linarith)]
      have hfk_eq : ((f : ℝ) - k) / (f : ℝ) = 1 - (k : ℝ) / (f : ℝ) := by field_simp
      linarith
  have hdd : dist₁ ((k : ℝ) / (f : ℝ)) 0
      = |(k : ℝ) / (f : ℝ) - (round ((k : ℝ) / (f : ℝ)) : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  rw [hdd]
  exact key (round ((k : ℝ) / (f : ℝ)))
lemma dist_pos (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    0 < dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  exact lt_of_lt_of_le hBpos (dist_lb f k hk hkf)
lemma term_le (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hlb := dist_lb f k hk hkf
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  have step1 : 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2)) := by
    apply one_div_le_one_div_of_le
    · linarith
    · linarith
  have step2 : 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2))
      = ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
    rw [eq_comm]
    field_simp
    ring
  rw [step2] at step1
  exact step1
lemma sum_H_le (f : ℕ) (hf : 2 ≤ f) :
    ∑ k ∈ Finset.range f,
        (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
      ≤ (f : ℝ) * (1 + Real.log f) := by
  have hEq : ((harmonic (f - 1) : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 (f - 1), (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]; push_cast
    apply Finset.sum_congr rfl; intro k _; rw [one_div]
  have hA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k ≤ 1 + Real.log f := by
    have hIco : Finset.Ico 1 f = Finset.Icc 1 (f - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, ← hEq]
    calc ((harmonic (f - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((f - 1 : ℕ) : ℝ) :=
          harmonic_le_one_add_log (f - 1)
      _ ≤ 1 + Real.log f := by
          have h01 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
            have : 0 < f - 1 := by omega
            exact_mod_cast this
          have hle : ((f - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.sub_le f 1
          have := Real.log_le_log h01 hle
          linarith
  have hBA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k)
      = ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k := by
    apply Finset.sum_nbij' (fun k => f - k) (fun k => f - k)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.cast_sub hk.2.le]
  have hB : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k) ≤ 1 + Real.log f := by
    rw [hBA]; exact hA
  have hconv : ∀ k : ℕ,
      (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = (if k ≠ 0 then 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) else 0) := by
    intro k; by_cases h : k = 0 <;> simp [h]
  have hrange :
      ∑ k ∈ Finset.range f,
          (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) := by
    rw [Finset.sum_congr rfl (fun k _ => hconv k), ← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hrange]
  calc ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ∑ k ∈ Finset.Ico 1 f, ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_Ico] at hk
        exact term_le f k hk.1 hk.2
    _ = ((f : ℝ) / 2)
        * ((∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k)
            + (∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((f : ℝ) / 2) * (2 * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hA, hB]
    _ = (f : ℝ) * (1 + Real.log f) := by ring
theorem polya_vinogradov {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  haveI : Fact (1 < f) := ⟨hf⟩
  set ψ : AddChar (ZMod f) ℂ := ZMod.stdAddChar with hψ
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  have hf0 : (0 : ℝ) < f := by
    have : 0 < f := by omega
    exact_mod_cast this
  have hA : ∑ m ∈ Finset.range t, χ (m : ZMod f)
      = (gaussSum χ⁻¹ ψ)⁻¹
        * ∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)) := by
    have expand : ∀ m : ℕ, χ (m : ZMod f)
        = (gaussSum χ⁻¹ ψ)⁻¹ * ∑ a : ZMod f, χ⁻¹ a * ψ ((m : ZMod f) * a) := by
      intro m
      rw [hψ]
      exact dirichlet_inversion' χ hχ (m : ZMod f)
    rw [Finset.sum_congr rfl (fun m _ => expand m), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hτnorm : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt f := by
    rw [hψ, ← Real.sqrt_sq (norm_nonneg _), gaussSum_normSq χ⁻¹ hχ']
  have hterm : ∀ a : ZMod f,
      ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖
        ≤ (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
    intro a
    by_cases ha : a.val = 0
    · rw [if_pos ha]
      have ha0 : a = 0 := (ZMod.val_eq_zero a).mp ha
      have hz : χ⁻¹ a = 0 := ha0 ▸ MulChar.map_nonunit χ⁻¹ not_isUnit_zero
      simp [hz]
    · rw [if_neg ha]
      have hval_pos : 0 < a.val := Nat.pos_of_ne_zero ha
      have hval_lt : a.val < f := ZMod.val_lt a
      have hnorm_le : ‖χ⁻¹ a‖ ≤ 1 := χ⁻¹.norm_le_one a
      have hGeq : (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))
          = ∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m := by
        apply Finset.sum_congr rfl; intro m _
        rw [show ((m : ZMod f) * a) = m • a from by rw [nsmul_eq_mul],
            AddChar.map_nsmul_eq_pow, hψ, stdAddChar_eq_e]
      rw [hGeq]
      have hdpos : 0 < dist₁ ((a.val : ℝ) / (f : ℝ)) 0 := dist_pos f a.val hval_pos hval_lt
      have hgeom : ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) :=
        geom_e_bound ((a.val : ℝ) / (f : ℝ)) t hdpos
      calc ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 * (1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) :=
            mul_le_mul hnorm_le hgeom (norm_nonneg _) (by norm_num)
        _ = 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) := one_mul _
  have hinner :
      ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ (f : ℝ) * (1 + Real.log f) := by
    calc ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ ∑ a : ZMod f, ‖χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖ :=
          norm_sum_le _ _
      _ = ∑ a : ZMod f, ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖ := by
          simp_rw [norm_mul]
      _ ≤ ∑ a : ZMod f,
            (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_le_sum; intro a _; exact hterm a
      _ = ∑ k ∈ Finset.range f,
            (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_nbij' (fun a : ZMod f => a.val) (fun k : ℕ => (k : ZMod f))
          · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
          · intro k _; exact Finset.mem_univ _
          · intro a _; exact ZMod.natCast_zmod_val a
          · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
          · intro a _; rfl
      _ ≤ (f : ℝ) * (1 + Real.log f) := sum_H_le f hf
  have hspos : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf0
  have hs : Real.sqrt f * Real.sqrt f = f := Real.mul_self_sqrt hf0.le
  have hsinv : (Real.sqrt f)⁻¹ * (f : ℝ) = Real.sqrt f := by
    rw [inv_mul_eq_div, div_eq_iff hspos.ne']; exact hs.symm
  rw [hA, norm_mul, norm_inv, hτnorm]
  calc (Real.sqrt f)⁻¹
        * ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
      ≤ (Real.sqrt f)⁻¹ * ((f : ℝ) * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left hinner
        exact le_of_lt (inv_pos.mpr hspos)
    _ = Real.sqrt f * (1 + Real.log f) := by
        rw [← mul_assoc, hsinv]
theorem polya_vinogradov_sup' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (T : ℕ) :
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t => ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖)
      ≤ Real.sqrt f * (1 + Real.log f) := by
  rw [Finset.sup'_le_iff]
  intro t _
  exact polya_vinogradov χ hχ hf t
end Salt.BV
end
section
namespace Salt.SW
open Complex Metric Filter Finset MeasureTheory DirichletCharacter Salt.BV
open scoped Topology
noncomputable def growthTerm {f : ℕ} (χ : DirichletCharacter ℂ f) (s : ℂ) (i : ℕ) : ℂ :=
  (∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)) * ((i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s))
lemma sqrtlog_nonneg {f : ℕ} (hf : 2 ≤ f) : (0 : ℝ) ≤ Real.sqrt f * (1 + Real.log f) := by
  have hlog : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
lemma cpow_diff_bound (s : ℂ) (hσ : 0 < s.re) {i : ℕ} (hi : 1 ≤ i) :
    ‖(i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s)‖ ≤ ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hs0 : s ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hsne : (-s) ≠ 0 := neg_ne_zero.mpr hs0
  set φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hφ
  have hderiv : ∀ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      HasDerivWithinAt φ ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hi0 (Set.mem_Icc.mp ht).1
    exact (hasDerivAt_ofReal_cpow_const htpos.ne' hsne).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hi0 (Set.mem_Icc.mp ht).1
    have hti : (i : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hi0 hti (by linarith)
  have hmvt := (convex_Icc (i : ℝ) ((i : ℝ) + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have e1 : φ ((i : ℝ) + 1) = ((i : ℂ) + 1) ^ (-s) := by
    change ((((i : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) = ((i : ℂ) + 1) ^ (-s)
    push_cast; ring_nf
  have e2 : φ (i : ℝ) = (i : ℂ) ^ (-s) := by
    change (((i : ℝ) : ℝ) : ℂ) ^ (-s) = (i : ℂ) ^ (-s)
    rw [Complex.ofReal_natCast]
  rw [e1, e2] at hmvt
  simp only [show ((i : ℝ) + 1) - (i : ℝ) = 1 from by ring, norm_one, mul_one] at hmvt
  rw [norm_sub_rev]
  exact hmvt
lemma growthTerm_norm_le (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) (i : ℕ) :
    ‖growthTerm χ s i‖ ≤ Real.sqrt f * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
  haveI : Fact (1 < f) := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have h0 : (∑ k ∈ Finset.range (0 + 1), χ (k : ZMod f)) = 0 := by
      have hchi0 : χ (0 : ZMod f) = 0 := MulChar.map_nonunit χ not_isUnit_zero
      simp [hchi0]
    have hRHS : Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖
        * ((0 : ℕ) : ℝ) ^ (-(s.re + 1)) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by intro h; nlinarith [hσ]), mul_zero]
    rw [hRHS]
    simp only [growthTerm, h0, zero_mul, norm_zero, le_refl]
  · have hb := cpow_diff_bound s hσ hi
    have hpc := polya_vinogradov χ hχ hf (i + 1)
    rw [growthTerm, norm_mul]
    calc ‖∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)‖
            * ‖(i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s)‖
        ≤ (Real.sqrt f * (1 + Real.log f)) * (‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
          mul_le_mul hpc hb (norm_nonneg _) (sqrtlog_nonneg hf)
      _ = Real.sqrt f * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by ring
lemma growthTerm_summable (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    Summable (growthTerm χ s) := by
  have hdom : Summable
      (fun i : ℕ => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hns : Summable (fun i => ‖growthTerm χ s i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
  exact hns.of_norm
lemma dser_tsum_le (s : ℂ) (hσ : 0 < s.re) :
    ∑' (i : ℕ), (i : ℝ) ^ (-(s.re + 1)) ≤ 1 + 1 / s.re := by
  set σ := s.re with hσdef
  set g : ℕ → ℝ := fun i => (i : ℝ) ^ (-(σ + 1)) with hg
  have hexp : -(σ + 1) < -1 := by linarith
  have hsummable : Summable g := Real.summable_nat_rpow.mpr hexp
  have hshift := hsummable.sum_add_tsum_nat_add 2
  have hr2 : (∑ i ∈ Finset.range 2, g i) = 1 := by
    rw [hg]
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      Real.zero_rpow (by linarith), Real.one_rpow]
    ring
  have hpartial : ∀ n : ℕ, ∑ i ∈ Finset.range n, g (i + 2) ≤ 1 / σ := by
    intro n
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(σ + 1))) (Set.Icc (1 : ℝ) (1 + (n : ℝ))) :=
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono (by
        intro x hx; exact lt_of_lt_of_le one_pos (Set.mem_Icc.mp hx).1)
    have hcmp := hanti.sum_le_integral
    have hL : (∑ i ∈ Finset.range n, g (i + 2))
        = ∑ i ∈ Finset.range n, (fun x : ℝ => x ^ (-(σ + 1))) (1 + ((i + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl; intro i _
      change ((i + 2 : ℕ) : ℝ) ^ (-(σ + 1)) = (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(σ + 1))
      congr 1; push_cast; ring
    rw [hL]
    refine le_trans hcmp ?_
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    rw [intervalIntegral.integral_of_le h1n]
    have hIoi : IntegrableOn (fun x : ℝ => x ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hexp one_pos
    have hmono : ∫ x in Set.Ioc (1 : ℝ) (1 + (n : ℝ)), x ^ (-(σ + 1))
        ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-(σ + 1)) := by
      apply setIntegral_mono_set hIoi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _
      · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)
    refine le_trans hmono (le_of_eq ?_)
    rw [integral_Ioi_rpow_of_lt hexp one_pos, show -(σ + 1) + 1 = -σ from by ring, Real.one_rpow]
    field_simp
  have htail : ∑' (i : ℕ), g (i + 2) ≤ 1 / σ :=
    Real.tsum_le_of_sum_range_le (fun i => Real.rpow_nonneg (by positivity) _) hpartial
  rw [hr2] at hshift
  rw [← hshift]
  linarith [htail]
lemma norm_growthSum_le (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    ‖∑' i, growthTerm χ s i‖ ≤ Real.sqrt f * (1 + Real.log f) * ‖s‖ * (1 + 1 / s.re) := by
  have hdom : Summable
      (fun i : ℕ => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hns : Summable (fun i => ‖growthTerm χ s i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
  have hBnn : (0 : ℝ) ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) := sqrtlog_nonneg hf
  calc ‖∑' i, growthTerm χ s i‖
      ≤ ∑' i, ‖growthTerm χ s i‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' (i : ℕ), Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) :=
        hns.tsum_le_tsum (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
    _ = Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ∑' (i : ℕ), (i : ℝ) ^ (-(s.re + 1)) :=
        tsum_mul_left
    _ ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (1 + 1 / s.re) :=
        mul_le_mul_of_nonneg_left (dser_tsum_le s hσ) (mul_nonneg hBnn (norm_nonneg s))
lemma growthSum_differentiableOn (hχ : χ.IsPrimitive) (hf : 2 ≤ f) :
    DifferentiableOn ℂ (fun s => ∑' i, growthTerm χ s i) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ0 : 0 < s₀.re := hs₀
  set d := s₀.re / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hballsub : ∀ w ∈ Metric.ball s₀ d, d < w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    have h2 : -‖w - s₀‖ ≤ w.re - s₀.re := neg_le_of_abs_le h1
    linarith [hw, h2, hd]
  have hwne : ∀ w ∈ Metric.ball s₀ d, w ≠ 0 := by
    intro w hw h
    have hb := hballsub w hw
    rw [h] at hb; simp only [Complex.zero_re] at hb; linarith [hdpos]
  have huniform : DifferentiableOn ℂ (fun s => ∑' i, growthTerm χ s i) (Metric.ball s₀ d) := by
    apply differentiableOn_tsum_of_summable_norm
      (F := fun i w => growthTerm χ w i)
      (u := fun i => Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1)))
    · exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    · intro i
      change DifferentiableOn ℂ (fun w : ℂ =>
        (∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)) * ((i : ℂ) ^ (-w) - ((i : ℂ) + 1) ^ (-w)))
        (Metric.ball s₀ d)
      have hneg : DifferentiableOn ℂ (fun w : ℂ => -w) (Metric.ball s₀ d) :=
        (differentiable_id.neg).differentiableOn
      have hd1 : DifferentiableOn ℂ (fun w : ℂ => (i : ℂ) ^ (-w)) (Metric.ball s₀ d) :=
        hneg.const_cpow (Or.inr (fun w hw => neg_ne_zero.mpr (hwne w hw)))
      have hd2 : DifferentiableOn ℂ (fun w : ℂ => ((i : ℂ) + 1) ^ (-w)) (Metric.ball s₀ d) :=
        hneg.const_cpow (Or.inr (fun w hw => neg_ne_zero.mpr (hwne w hw)))
      exact (hd1.sub hd2).const_mul _
    · exact Metric.isOpen_ball
    · intro i w hw
      have hwre : d < w.re := hballsub w hw
      have hσw : 0 < w.re := lt_trans hdpos hwre
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + d := by
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
          _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + d := by linarith [hw.le]
      have hpow : (i : ℝ) ^ (-(w.re + 1)) ≤ (i : ℝ) ^ (-(d + 1)) := by
        rcases Nat.eq_zero_or_pos i with hi | hi
        · subst hi; rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi) (by linarith)
      calc ‖growthTerm χ w i‖
          ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖ * (i : ℝ) ^ (-(w.re + 1)) :=
            growthTerm_norm_le χ hχ hf w hσw i
        _ ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1)) := by
            have hBnn : (0 : ℝ) ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) := sqrtlog_nonneg hf
            have e1 : Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖ * (i : ℝ) ^ (-(w.re + 1))
                = (Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖) * (i : ℝ) ^ (-(w.re + 1)) := by ring
            have e2 : Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1))
                = (Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d)) * (i : ℝ) ^ (-(d + 1)) := by
              ring
            rw [e1, e2]
            apply mul_le_mul _ hpow (Real.rpow_nonneg (Nat.cast_nonneg i) _) (by positivity)
            exact mul_le_mul_of_nonneg_left hwnorm hBnn
  exact (huniform.differentiableAt (Metric.ball_mem_nhds s₀ hdpos)).differentiableWithinAt
lemma ne_one_of_isPrimitive (hχ : χ.IsPrimitive) (hf : 2 ≤ f) : χ ≠ 1 := by
  intro h
  have h1 : conductor χ = 1 := h ▸ conductor_one
  have h2 : conductor χ = f := hχ
  omega
lemma LFunction_eq_growthSum_of_one_lt (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hs1 : 1 < s.re) :
    LFunction χ s = ∑' i, growthTerm χ s i := by
  haveI : Fact (1 < f) := ⟨by omega⟩
  have hσ : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hchi0 : χ (0 : ZMod f) = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hterm_eq : ∀ i : ℕ, (i : ℂ) ^ (-s) * χ (i : ZMod f) = LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp [LSeries.term_zero, hchi0]
    · rw [LSeries.term_of_ne_zero hi.ne' (fun u : ℕ ↦ (χ u : ℂ)) s, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hLsum : Summable (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s) := LSeriesSummable_of_one_lt_re χ hs1
  have hLFeq : LFunction χ s = LSeries (fun u : ℕ ↦ (χ u : ℂ)) s := LFunction_eq_LSeries χ hs1
  have hAtendsto : Tendsto (fun n => ∑ i ∈ Finset.range n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (LFunction χ s)) := by
    rw [hLFeq]; exact hLsum.hasSum.tendsto_sum_nat
  have hSBP : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
        + ∑ i ∈ Finset.range n, growthTerm χ s i := by
    intro n
    have hbp := Finset.sum_range_by_parts (fun i => (i : ℂ) ^ (-s))
      (fun i => χ (i : ZMod f)) (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hbp
    have hpt : ∀ i : ℕ, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
        * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)) = -growthTerm χ s i := by
      intro i; simp only [growthTerm]; push_cast; ring
    have hdiffsum : (∑ i ∈ Finset.range n, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
        * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)))
        = -∑ i ∈ Finset.range n, growthTerm χ s i := by
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      exact Finset.sum_neg_distrib _
    calc (∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
        = ∑ i ∈ Finset.range (n + 1), (i : ℂ) ^ (-s) * χ (i : ZMod f) :=
          Finset.sum_congr rfl (fun i _ => (hterm_eq i).symm)
      _ = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
          - ∑ i ∈ Finset.range n, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
            * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)) := hbp
      _ = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
          + ∑ i ∈ Finset.range n, growthTerm χ s i := by rw [hdiffsum, sub_neg_eq_add]
  have hnormcpow : ∀ n : ℕ, ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero]
      rw [Complex.zero_cpow (neg_ne_zero.mpr hs0), norm_zero,
        Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.neg_re]
  have hbdry : Tendsto
      (fun n : ℕ => (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f)))
      atTop (𝓝 0) := by
    have hg_tendsto : Tendsto
        (fun n : ℕ => (n : ℝ) ^ (-s.re) * (Real.sqrt (f : ℝ) * (1 + Real.log f)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      simpa using h0.mul_const (Real.sqrt (f : ℝ) * (1 + Real.log f))
    have hbnd : ∀ n : ℕ,
        ‖(n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))‖
          ≤ (n : ℝ) ^ (-s.re) * (Real.sqrt (f : ℝ) * (1 + Real.log f)) := by
      intro n
      rw [norm_mul, hnormcpow n]
      exact mul_le_mul_of_nonneg_left (polya_vinogradov χ hχ hf (n + 1))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact squeeze_zero_norm hbnd hg_tendsto
  have hpart : Tendsto (fun n => ∑ i ∈ Finset.range n, growthTerm χ s i)
      atTop (𝓝 (∑' i, growthTerm χ s i)) :=
    (growthTerm_summable χ hχ hf s hσ).hasSum.tendsto_sum_nat
  have hshift_tendsto : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (LFunction χ s)) := hAtendsto.comp (tendsto_add_atTop_nat 1)
  have hcombined : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (0 + ∑' i, growthTerm χ s i)) :=
    (hbdry.add hpart).congr (fun n => (hSBP n).symm)
  have huniq := tendsto_nhds_unique hshift_tendsto hcombined
  rwa [zero_add] at huniq
lemma LFunction_eq_growthSum (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    LFunction χ s = ∑' i, growthTerm χ s i := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    have hm : (0 : ℝ) < min x.re y.re := lt_min hx hy
    calc (0 : ℝ) < min x.re y.re := hm
      _ = (a + b) * min x.re y.re := by rw [hab, one_mul]
      _ = a * min x.re y.re + b * min x.re y.re := by ring
      _ ≤ a * x.re + b * y.re := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have hana_L : AnalyticOnNhd ℂ (LFunction χ) {z : ℂ | 0 < z.re} :=
    (differentiable_LFunction hne).differentiableOn.analyticOnNhd hopen
  have hana_G : AnalyticOnNhd ℂ (fun z => ∑' i, growthTerm χ z i) {z : ℂ | 0 < z.re} :=
    (growthSum_differentiableOn χ hχ hf).analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LFunction χ z = ∑' i, growthTerm χ z i := by
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ), LFunction χ z = ∑' i, growthTerm χ z i := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact LFunction_eq_growthSum_of_one_lt χ hχ hf z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_L.eqOn_of_preconnected_of_frequently_eq hana_G hconv.isPreconnected h2 hfreq
  exact heqOn hσ
theorem LFunction_growth (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) (_hs2 : s.re ≤ 4) :
    ‖LFunction χ s‖ ≤ 3 * (1 + ‖s‖) * Real.sqrt f * (1 + Real.log f) := by
  have hσ : 0 < s.re := by linarith
  rw [LFunction_eq_growthSum χ hχ hf s hσ]
  have hbound := norm_growthSum_le χ hχ hf s hσ
  set P := Real.sqrt (f : ℝ) * (1 + Real.log f) with hP
  have hPnn : (0 : ℝ) ≤ P := by rw [hP]; exact sqrtlog_nonneg hf
  have h1 : 1 + 1 / s.re ≤ 3 := by
    have : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hσ]; linarith
    linarith
  rw [show (3 : ℝ) * (1 + ‖s‖) * Real.sqrt f * (1 + Real.log f) = 3 * (1 + ‖s‖) * P from by
    rw [hP]; ring]
  refine le_trans hbound ?_
  have hSr : ‖s‖ * (1 + 1 / s.re) ≤ 3 * (1 + ‖s‖) := by nlinarith [h1, norm_nonneg s]
  calc P * ‖s‖ * (1 + 1 / s.re) = P * (‖s‖ * (1 + 1 / s.re)) := by ring
    _ ≤ P * (3 * (1 + ‖s‖)) := mul_le_mul_of_nonneg_left hSr hPnn
    _ = 3 * (1 + ‖s‖) * P := by ring
theorem LFunction_growth_sphere (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∀ z ∈ Metric.sphere (2 + (t₀ : ℂ) * I) (7 / 4),
      ‖LFunction χ z‖ ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
  intro z hz
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  have hcre : (2 + (t₀ : ℂ) * I).re = 2 := by simp
  have hzc : |z.re - 2| ≤ 7 / 4 := by
    have := Complex.abs_re_le_norm (z - (2 + (t₀ : ℂ) * I))
    rw [Complex.sub_re, hcre, hz] at this
    exact this
  have hzre : (1 : ℝ) / 4 ≤ z.re := by
    have := abs_le.mp hzc; linarith [this.1]
  have hσ : 0 < z.re := by linarith
  rw [LFunction_eq_growthSum χ hχ hf z hσ]
  have hbound := norm_growthSum_le χ hχ hf z hσ
  set P := Real.sqrt (f : ℝ) * (1 + Real.log f) with hP
  have hPnn : (0 : ℝ) ≤ P := by rw [hP]; exact sqrtlog_nonneg hf
  have h1 : 1 + 1 / z.re ≤ 5 := by
    have : 1 / z.re ≤ 4 := by rw [div_le_iff₀ hσ]; linarith
    linarith
  have hznorm : ‖z‖ ≤ 4 + |t₀| := by
    have hcnorm : ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ 2 + |t₀| := by
      calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
        _ = 2 + |t₀| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            norm_num
    calc ‖z‖ = ‖(2 + (t₀ : ℂ) * I) + (z - (2 + (t₀ : ℂ) * I))‖ := by ring_nf
      _ ≤ ‖(2 + (t₀ : ℂ) * I)‖ + ‖z - (2 + (t₀ : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ (2 + |t₀|) + 7 / 4 := by rw [hz]; linarith [hcnorm]
      _ ≤ 4 + |t₀| := by linarith
  rw [show (5 : ℝ) * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) = 5 * (4 + |t₀|) * P from by
    rw [hP]; ring]
  refine le_trans hbound ?_
  have hznn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hsr : ‖z‖ * (1 + 1 / z.re) ≤ (4 + |t₀|) * 5 :=
    mul_le_mul hznorm h1 (by positivity) (by positivity)
  calc P * ‖z‖ * (1 + 1 / z.re) = P * (‖z‖ * (1 + 1 / z.re)) := by ring
    _ ≤ P * ((4 + |t₀|) * 5) := mul_le_mul_of_nonneg_left hsr hPnn
    _ = 5 * (4 + |t₀|) * P := by ring
end Salt.SW
end
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
lemma logDeriv_prod_pow (Z : Finset ℂ) (m : ℂ → ℕ) {s : ℂ} (hs : ∀ ρ ∈ Z, s ≠ ρ) :
    logDeriv (fun z => ∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) s = ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) := by
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - ρ) s := by fun_prop
    rw [logDeriv_fun_pow hd]
    have hid : logDeriv (fun z : ℂ => z - ρ) s = 1 / (s - ρ) := by
      rw [logDeriv_apply, deriv_sub_const]; simp
    rw [hid]; ring
  · intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))
  · intro ρ _
    fun_prop
theorem LFunction_exists_factorization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hc : LFunction χ c ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball c R ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball c R) ∧ (∀ z ∈ ball c R, h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c R) ∧
      ((∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ᶠ u, divisor (LFunction χ) (ball c R) u) ∧
      (∀ s ∈ ball c R, LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) := by
  set U : Set ℂ := ball c R with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c R).isPreconnected
  have hcU : c ∈ U := mem_ball_self hR
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ (LFunction χ) U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt (LFunction χ) (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), LFunction χ z = 0 := htop.frequently
    have hz : Set.EqOn (LFunction χ) 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hc (hz hcU)
  have h₃f : (divisor (LFunction χ) U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g, hg_ana, hg_ne, hg_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Zfin : Finset ℂ := h₃f.toFinset with hZfin
  set m : ℂ → ℕ := fun ρ => ((divisor (LFunction χ) U) ρ).toNat with hm
  set P : ℂ → ℂ := fun z => ∏ ρ ∈ Zfin, (z - ρ) ^ (m ρ) with hP
  have hdivnn : ∀ u, 0 ≤ (divisor (LFunction χ) U) u := hana.divisor_nonneg
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ))
      ⊆ ↑Zfin := by
    intro u hu
    simp only [hZfin, Finite.coe_toFinset, Function.mem_support]
    intro hd0
    apply hu
    simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z
    rw [hP]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl
    intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : LFunction χ =ᶠ[codiscreteWithin U] (fun z => P z * g z) := by
    filter_upwards [hg_eq] with z hz
    rw [hz, hfun]
    simp [Pi.smul_apply', smul_eq_mul]
  have hP_ana : AnalyticOnNhd ℂ P U := by
    rw [hP]
    exact Finset.analyticOnNhd_fun_prod Zfin (fun ρ _ => by
      apply AnalyticOnNhd.pow
      exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hPg_ana : AnalyticOnNhd ℂ (fun z => P z * g z) U := hP_ana.mul hg_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, LFunction χ z = P z * g z := by
    have h1 : ({z | LFunction χ z = P z * g z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn : Set.EqOn (LFunction χ) (fun z => P z * g z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hPg_ana hpre hcU hev.frequently
  have hg_ne' : ∀ z ∈ U, g z ≠ 0 := fun z hz => hg_ne ⟨z, hz⟩
  have hmem : ∀ ρ ∈ Zfin, (divisor (LFunction χ) U) ρ ≠ 0 ∧ ρ ∈ U := by
    intro ρ hρ
    have hρsupp : (divisor (LFunction χ) U) ρ ≠ 0 := by
      rw [hZfin, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    exact ⟨hρsupp, hρU⟩
  have hmemZ : ∀ ρ ∈ Zfin, ρ ∈ U ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    obtain ⟨hρsupp, hρU⟩ := hmem ρ hρ
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]
    simp
  have hmZ : ∀ ρ ∈ Zfin, (m ρ : ℤ) = divisor (LFunction χ) U ρ := by
    intro ρ _
    rw [hm]
    exact Int.toNat_of_nonneg (hdivnn ρ)
  have hsupp_sub : Function.support (fun u => (divisor (LFunction χ) U) u) ⊆ ↑Zfin := by
    rw [hZfin, Set.Finite.coe_toFinset]
  have hcard : (∑ ρ ∈ Zfin, (m ρ : ℤ)) = ∑ᶠ u, divisor (LFunction χ) U u := by
    rw [finsum_eq_finsetSum_of_support_subset _ hsupp_sub]
    exact Finset.sum_congr rfl fun ρ hρ => hmZ ρ hρ
  refine ⟨Zfin, m, g, hmemZ, hg_ana, hg_ne', hEqOn, hcard, ?_⟩
  intro s hsU hsne
  have hsρ : ∀ ρ ∈ Zfin, s ≠ ρ := by
    intro ρ hρ hsρ
    exact hsne (hsρ ▸ (hmemZ ρ hρ).2)
  have hPs : P s ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
  have hgs : g s ≠ 0 := hg_ne' s hsU
  have hlocal : LFunction χ =ᶠ[𝓝 s] (fun z => P z * g z) := by
    filter_upwards [hUo.mem_nhds hsU] with z hz; exact hEqOn hz
  have hPdiff : DifferentiableAt ℂ P s := (hP_ana s hsU).differentiableAt
  have hgdiff : DifferentiableAt ℂ g s := (hg_ana s hsU).differentiableAt
  have hlogL : logDeriv (LFunction χ) s = logDeriv (fun z => P z * g z) s := by
    rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
  have hlogPg : logDeriv (fun z => P z * g z) s = logDeriv P s + logDeriv g s :=
    logDeriv_mul s hPs hgs hPdiff hgdiff
  have hlogP : logDeriv P s = ∑ ρ ∈ Zfin, (m ρ : ℂ) / (s - ρ) := by
    rw [hP]; exact logDeriv_prod_pow Zfin m hsρ
  rw [hlogL, hlogPg, hlogP]; ring
theorem LFunction_partialFraction {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      ((∑ ρ ∈ Z, (m ρ : ℝ)) ≤
        Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6)) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hc0 : LFunction χ c ≠ 0 := by
    have hcl := LFunction_center_lower χ (le_of_eq hcre.symm)
    intro h0; rw [h0, norm_zero] at hcl; linarith
  obtain ⟨Z, m, h, hmemZ, hana_h, hne_h, hEqOn, hcard, hident⟩ :=
    LFunction_exists_factorization χ hne c (R := 3 / 2) (by norm_num) hc0
  refine ⟨Z, m, h, hmemZ, ?_, hana_h, hne_h, hEqOn, hident⟩
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hll : (1 : ℝ) ≤ 1 + Real.log f := by linarith [hlog2]
    have p1 : (20 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hll] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hsphere := LFunction_growth_sphere χ hχ hf t₀
  have hcount := LFunction_zero_count_le χ hne t₀ (r := 3 / 2) (R := 7 / 4) (M := M₀)
    (by norm_num) (by norm_num) hM₀1 hsphere
  have hana_ball : AnalyticOnNhd ℂ (LFunction χ) (ball c (3 / 2)) :=
    ((differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c (3 / 2)) :=
    ((differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c (3 / 2)) u
      ≤ divisor (LFunction χ) (closedBall c (3 / 2)) u := by
    intro u
    by_cases hu : u ∈ ball c (3 / 2)
    · exact le_of_eq (by rw [hana_ball.divisor_apply hu,
        hana_cb.divisor_apply (ball_subset_closedBall hu)])
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      exact hana_cb.divisor_nonneg u
  have hfin_ball : (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)).Finite :=
    divisor_ball_support_finite hana_cb.meromorphicOn
  have hfin_cb :
      (Function.support (fun u => divisor (LFunction χ) (closedBall c (3 / 2)) u)).Finite :=
    (divisor (LFunction χ) (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
  have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u
      ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
    finsum_le_finsum' hfin_ball hfin_cb hdle
  have key : (∑ ρ ∈ Z, (m ρ : ℤ)) ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
    hcard ▸ hmono
  calc ∑ ρ ∈ Z, (m ρ : ℝ) = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast key
    _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcount
    _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
        rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
theorem norm_logDeriv_sub_sum_le {L h : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {B : ℝ}
    (hident : logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s)
    (hbound : ‖logDeriv h s‖ ≤ B) :
    ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ B := by
  rw [hident]; exact hbound
end Salt.SW
end
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
noncomputable def reflectedFactor (c ρ : ℂ) : ℂ → ℂ :=
  fun z => ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) / ((3 : ℂ) / 2)
lemma hasDerivAt_reflectedFactor (c ρ z : ℂ) :
    HasDerivAt (reflectedFactor c ρ) (-(starRingEnd ℂ) (ρ - c) / ((3 : ℂ) / 2)) z := by
  have h1 : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) (ρ - c) * (z - c))
      ((starRingEnd ℂ) (ρ - c)) z := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id z).sub_const c).const_mul ((starRingEnd ℂ) (ρ - c))
  have h2 : HasDerivAt (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
      (-(starRingEnd ℂ) (ρ - c)) z := h1.const_sub ((9 : ℂ) / 4)
  exact h2.div_const ((3 : ℂ) / 2)
lemma reflectedFactor_ne_zero {c ρ z : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hz : ‖z - c‖ < 3 / 2) :
    reflectedFactor c ρ z ≠ 0 := by
  rw [reflectedFactor, div_ne_zero_iff]
  refine ⟨fun hnum => ?_, by norm_num⟩
  have heq : ((9 : ℂ) / 4) = (starRingEnd ℂ) (ρ - c) * (z - c) := sub_eq_zero.mp hnum
  have hlt : ‖(starRingEnd ℂ) (ρ - c) * (z - c)‖ < 9 / 4 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [hρ, hz, norm_nonneg (z - c)]
  rw [← heq] at hlt
  have hn : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
  rw [hn] at hlt; linarith
lemma norm_logDeriv_reflectedFactor_le {c ρ s : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hs : ‖s - c‖ ≤ 23 / 20) :
    ‖logDeriv (reflectedFactor c ρ) s‖ ≤ 20 / 7 := by
  have hval : logDeriv (reflectedFactor c ρ) s
      = -(starRingEnd ℂ) (ρ - c) / ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) := by
    rw [logDeriv_apply, (hasDerivAt_reflectedFactor c ρ s).deriv]
    rw [show reflectedFactor c ρ s
        = ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) / ((3 : ℂ) / 2) from rfl]
    rw [div_div_div_cancel_right₀ (by norm_num : ((3 : ℂ) / 2) ≠ 0)]
  rw [hval, norm_div, norm_neg, Complex.norm_conj]
  have hden : (21 : ℝ) / 40 ≤ ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by
    have h1 : ‖(starRingEnd ℂ) (ρ - c) * (s - c)‖ ≤ 69 / 40 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith only [hρ, hs, norm_nonneg (s - c)]
    have h2 := norm_sub_norm_le ((9 : ℂ) / 4) ((starRingEnd ℂ) (ρ - c) * (s - c))
    have h3 : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
    rw [h3] at h2; linarith
  have hdenpos : (0 : ℝ) < ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by linarith
  rw [div_le_iff₀ hdenpos]
  linarith only [hden, hρ]
lemma logDeriv_reflected_prod (Z : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) {s : ℂ}
    (hs : ∀ ρ ∈ Z, reflectedFactor c ρ s ≠ 0) :
    logDeriv (fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)) s
      = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    rw [logDeriv_fun_pow (hasDerivAt_reflectedFactor c ρ s).differentiableAt]
  · intro ρ hρ
    exact pow_ne_zero _ (hs ρ hρ)
  · intro ρ _
    exact ((hasDerivAt_reflectedFactor c ρ s).differentiableAt).pow _
theorem norm_logDeriv_sub_sum_of_blaschke {L h : ℂ → ℂ} {c : ℂ} {M₀ : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hM₀ : 1 ≤ M₀)
    (hLc : (1 : ℝ) / 4 ≤ ‖L c‖)
    (hmemZ : ∀ ρ ∈ Z, ρ ∈ ball c (3 / 2))
    (hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6))
    (hana_h : AnalyticOnNhd ℂ h (ball c (3 / 2)))
    (hne_h : ∀ z ∈ ball c (3 / 2), h z ≠ 0)
    (hEqOn : Set.EqOn L (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)))
    (hident : ∀ s ∈ ball c (3 / 2), L s ≠ 0 →
      logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s)
    (hsup : ∀ z ∈ ball c (3 / 2),
      ‖h z * ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)‖ ≤ M₀)
    {s : ℂ} (hs : ‖s - c‖ ≤ 23 / 20) (hLs : L s ≠ 0) :
    ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀) := by
  set Q : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ) with hQdef
  set g : ℂ → ℂ := fun z => h z * Q z with hgdef
  have hLM_nonneg : 0 ≤ Real.log (4 * M₀) := Real.log_nonneg (by linarith only [hM₀])
  have hLM_pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith only [hM₀])
  have hsball : s ∈ ball c (3 / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hcball : c ∈ ball c (3 / 2) := mem_ball_self (by norm_num)
  have hrf_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) (ball c (3 / 2)) := by
    intro ρ
    have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) (ball c (3 / 2)) := analyticOnNhd_const
    have hnum : AnalyticOnNhd ℂ (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
        (ball c (3 / 2)) :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
    exact hnum.div hden (fun z _ => by norm_num)
  have hQ_ana : AnalyticOnNhd ℂ Q (ball c (3 / 2)) := by
    rw [hQdef]
    exact Finset.analyticOnNhd_fun_prod Z (fun ρ _ => (hrf_ana ρ).pow _)
  have hg_ana : AnalyticOnNhd ℂ g (ball c (3 / 2)) := hana_h.mul hQ_ana
  have hrf_ne : ∀ ρ ∈ Z, ∀ z ∈ ball c (3 / 2), reflectedFactor c ρ z ≠ 0 := by
    intro ρ hρ z hz
    refine reflectedFactor_ne_zero ?_ ?_
    · have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this
    · rwa [mem_ball, dist_eq_norm] at hz
  have hQ_ne : ∀ z ∈ ball c (3 / 2), Q z ≠ 0 := by
    intro z hz
    rw [hQdef]
    exact Finset.prod_ne_zero_iff.mpr (fun ρ hρ => pow_ne_zero _ (hrf_ne ρ hρ z hz))
  have hg_ne : ∀ z ∈ ball c (3 / 2), g z ≠ 0 := fun z hz => mul_ne_zero (hne_h z hz) (hQ_ne z hz)
  have hgc_ne : g c ≠ 0 := hg_ne c hcball
  have hgc_lb : (1 : ℝ) / 4 ≤ ‖g c‖ := by
    have hLcfact : L c = (∏ ρ ∈ Z, (c - ρ) ^ (m ρ)) * h c := hEqOn hcball
    set Pc : ℂ := ∏ ρ ∈ Z, (c - ρ) ^ (m ρ) with hPc
    have hQc_val : Q c = ∏ ρ ∈ Z, ((3 : ℂ) / 2) ^ (m ρ) := by
      rw [hQdef]; apply Finset.prod_congr rfl; intro ρ _
      rw [show reflectedFactor c ρ c = (3 : ℂ) / 2 by
        rw [reflectedFactor, sub_self, mul_zero, sub_zero]; norm_num]
    have hnormQc : ‖Q c‖ = ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hQc_val, norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]; norm_num
    have hnormPc_le : ‖Pc‖ ≤ ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hPc, norm_prod]
      apply Finset.prod_le_prod (fun ρ _ => norm_nonneg _)
      intro ρ hρ
      rw [norm_pow]
      have hb : ‖c - ρ‖ ≤ 3 / 2 := by
        have := hmemZ ρ hρ; rw [mem_ball, dist_eq_norm] at this
        rw [norm_sub_rev]; linarith
      gcongr
    have hgcPc : g c * Pc = Q c * L c := by rw [hgdef, hLcfact, hPc]; ring
    have hPc_ne : Pc ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hLcfact
      rw [hLcfact, norm_zero] at hLc
      linarith
    have hnorms : ‖g c‖ * ‖Pc‖ = ‖Q c‖ * ‖L c‖ := by rw [← norm_mul, ← norm_mul, hgcPc]
    have hPcpos : 0 < ‖Pc‖ := norm_pos_iff.mpr hPc_ne
    have hfinal : ‖Pc‖ * ‖L c‖ ≤ ‖g c‖ * ‖Pc‖ := by
      rw [hnorms, hnormQc]
      exact mul_le_mul_of_nonneg_right hnormPc_le (norm_nonneg _)
    have hle : ‖L c‖ ≤ ‖g c‖ := by
      have h' : ‖L c‖ * ‖Pc‖ ≤ ‖g c‖ * ‖Pc‖ := by rw [mul_comm ‖L c‖ ‖Pc‖]; exact hfinal
      exact le_of_mul_le_mul_right h' hPcpos
    linarith
  have hlogg_diff : DifferentiableOn ℂ (logDeriv g) (ball c (3 / 2)) := by
    have hderiv_ana : AnalyticOnNhd ℂ (deriv g) (ball c (3 / 2)) := hg_ana.deriv
    have hdiv : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (3 / 2)) :=
      hderiv_ana.differentiableOn.div hg_ana.differentiableOn hg_ne
    have heq : logDeriv g = fun z => deriv g z / g z := by funext z; exact logDeriv_apply g z
    rw [heq]; exact hdiv
  obtain ⟨G, hGc, hGderiv⟩ := (hlogg_diff.isExactOn_ball).with_val_at c 0
  have hg_diffOn : DifferentiableOn ℂ g (ball c (3 / 2)) := hg_ana.differentiableOn
  have hψ_diff : DifferentiableOn ℂ (fun z => Complex.exp (G z)) (ball c (3 / 2)) :=
    fun z hz => ((hGderiv z hz).cexp).differentiableAt.differentiableWithinAt
  have hψ_ne : ∀ z ∈ ball c (3 / 2), Complex.exp (G z) ≠ 0 := fun z _ => Complex.exp_ne_zero _
  have hlogEq : Set.EqOn (logDeriv (fun z => Complex.exp (G z))) (logDeriv g) (ball c (3 / 2)) := by
    intro z hz
    have hd : HasDerivAt (fun w => Complex.exp (G w)) (Complex.exp (G z) * logDeriv g z) z :=
      (hGderiv z hz).cexp
    rw [logDeriv_apply, hd.deriv]
    change Complex.exp (G z) * logDeriv g z / Complex.exp (G z) = logDeriv g z
    rw [mul_comm, mul_div_assoc, div_self (Complex.exp_ne_zero (G z)), mul_one]
  obtain ⟨z₀, hz₀ne, hz₀eq⟩ :=
    (logDeriv_eqOn_iff hψ_diff hg_diffOn isOpen_ball (convex_ball c (3 / 2)).isPreconnected
      hg_ne hψ_ne).mp hlogEq
  have hzeq : (1 : ℂ) = z₀ * g c := by
    have h := hz₀eq hcball
    simpa [Pi.smul_apply, smul_eq_mul, hGc, Complex.exp_zero] using h
  have hz₀norm : ‖z₀‖ = ‖g c‖⁻¹ := by
    have h1 : ‖z₀‖ * ‖g c‖ = 1 := by rw [← norm_mul, ← hzeq, norm_one]
    rw [inv_eq_one_div, eq_div_iff (norm_ne_zero_iff.mpr hgc_ne)]
    exact h1
  have hRe : ∀ z ∈ ball c (3 / 2), (G z).re = Real.log (‖g z‖ / ‖g c‖) := by
    intro z hz
    have h1 : Complex.exp (G z) = z₀ * g z := by
      have := hz₀eq hz; simpa [Pi.smul_apply, smul_eq_mul] using this
    have h2 : Real.exp ((G z).re) = ‖g z‖ / ‖g c‖ := by
      have h3 := congrArg norm h1
      rw [Complex.norm_exp, norm_mul, hz₀norm] at h3
      rw [h3]; ring
    rw [← Real.log_exp ((G z).re), h2]
  have hmap : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), c + ζ ∈ ball c (3 / 2) := by
    intro ζ hζ; rw [mem_ball_zero_iff] at hζ; rw [mem_ball, dist_eq_norm]
    simpa [add_sub_cancel_left] using hζ
  have hgt0 : (fun ζ => G (c + ζ)) 0 = 0 := by simpa using hGc
  have hgt_diff : DifferentiableOn ℂ (fun ζ => G (c + ζ)) (ball (0 : ℂ) (3 / 2)) := by
    intro ζ hζ
    exact ((hGderiv (c + ζ) (hmap ζ hζ)).comp_const_add c ζ).differentiableAt.differentiableWithinAt
  have hgtM : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), (G (c + ζ)).re ≤ Real.log (4 * M₀) := by
    intro ζ hζ
    have hcζ := hmap ζ hζ
    have hgcpos : (0 : ℝ) < ‖g c‖ := norm_pos_iff.mpr hgc_ne
    rw [hRe (c + ζ) hcζ]
    apply Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne (c + ζ) hcζ)) hgcpos)
    rw [div_le_iff₀ hgcpos]
    have h1 : ‖g (c + ζ)‖ ≤ M₀ := by
      have := hsup (c + ζ) hcζ; simpa [hgdef, hQdef] using this
    linarith only [h1, mul_nonneg
        (by linarith [hgc_lb] : (0 : ℝ) ≤ ‖g c‖ - 1 / 4)
        (by linarith [hM₀] : (0 : ℝ) ≤ M₀)]
  have hsc_ball : s - c ∈ ball (0 : ℂ) (3 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hbc := norm_deriv_le_of_re_le (M := Real.log (4 * M₀)) (R := 3 / 2) (ρ := 23 / 20)
    (s := 1 / 10) (w := s - c) hLM_pos hgt_diff hgt0 hgtM (by norm_num) hs (by norm_num)
  have hderiv_eq : deriv (fun ζ => G (c + ζ)) (s - c) = logDeriv g s := by
    have h : deriv (fun ζ => G (c + ζ)) (s - c) = deriv G (c + (s - c)) :=
      deriv_comp_const_add G c (s - c)
    rw [h, show c + (s - c) = s by ring, (hGderiv s hsball).deriv]
  rw [hderiv_eq] at hbc
  have hBC : ‖logDeriv g s‖ ≤ 100 * Real.log (4 * M₀) := by
    refine le_trans hbc (le_of_eq ?_)
    rw [div_eq_iff (by norm_num : ((1 : ℝ) / 10) * (3 / 2 - 23 / 20 - 1 / 10) ≠ 0)]
    ring
  have hlogQ : logDeriv Q s = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
    rw [hQdef]
    exact logDeriv_reflected_prod Z m c (fun ρ hρ => hrf_ne ρ hρ s hsball)
  have hlog76 : (1 : ℝ) / 7 ≤ Real.log (7 / 6) := by
    have h1 : Real.log (6 / 7) ≤ 6 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (7 / 6) = -Real.log (6 / 7) := by
      rw [show (7 : ℝ) / 6 = (6 / 7)⁻¹ by norm_num, Real.log_inv]
    rw [h2]; linarith
  have hReflected : ‖logDeriv Q s‖ ≤ 20 * Real.log (4 * M₀) := by
    have hstep1 : ‖logDeriv Q s‖ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7) := by
      rw [hlogQ]
      refine le_trans (norm_sum_le _ _) ?_
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact norm_logDeriv_reflectedFactor_le (by
        have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this) hs
    have hstep2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7)) = (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hstep2] at hstep1
    have hSum_le : (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ))
        ≤ (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    have hDiv_le : (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) ≤ 20 * Real.log (4 * M₀) := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (7 / 6))]
      nlinarith only [hLM_nonneg, hlog76]
    linarith
  rw [hident s hsball hLs]
  have hsplit : logDeriv h s = logDeriv g s - logDeriv Q s := by
    have hmul : logDeriv g s = logDeriv h s + logDeriv Q s := by
      rw [hgdef]
      exact logDeriv_mul s (hne_h s hsball) (hQ_ne s hsball)
        (hana_h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
        (hQ_ana.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
    rw [hmul]; ring
  rw [hsplit]
  calc ‖logDeriv g s - logDeriv Q s‖ ≤ ‖logDeriv g s‖ + ‖logDeriv Q s‖ := norm_sub_le _ _
    _ ≤ 100 * Real.log (4 * M₀) + 20 * Real.log (4 * M₀) := add_le_add hBC hReflected
    _ = 120 * Real.log (4 * M₀) := by ring
theorem LFunction_norm_logDeriv_sub_sum {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      ((∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2),
          ‖h z * ∏ ρ ∈ Z, (reflectedFactor (2 + (t₀ : ℂ) * I) ρ z) ^ (m ρ)‖
            ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)) →
        ∀ s, ‖s - (2 + (t₀ : ℂ) * I)‖ ≤ 23 / 20 → LFunction χ s ≠ 0 →
          ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
            ≤ 120 * Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)))) := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀
  have hcre : c.re = 2 := by rw [hc]; simp
  have hLc : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlog2] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  obtain ⟨Z, m, h, hmemZ, hcount, hana_h, hne_h, hEqOn, hident⟩ :=
    LFunction_partialFraction χ hχ hf t₀
  refine ⟨Z, m, h, hmemZ, hana_h, hne_h, hEqOn, hident, ?_⟩
  intro hsup s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀1 hLc (fun ρ hρ => (hmemZ ρ hρ).1) hcount hana_h hne_h
    hEqOn hident hsup hs hLs
theorem neg_re_logDeriv_le {L : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {B : ℝ}
    (hbound : ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ B) :
    (-(logDeriv L s)).re ≤ B - ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
  set w : ℂ := logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) with hw
  have hre : -B ≤ w.re := by
    have h2 : |w.re| ≤ B := le_trans (Complex.abs_re_le_norm w) hbound
    linarith [abs_le.mp h2]
  have hsum_re : (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re = ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [show (m ρ : ℂ) / (s - ρ) = (m ρ : ℂ) * (1 / (s - ρ)) by ring, Complex.mul_re]
    simp [Complex.natCast_re, Complex.natCast_im]
  have hwre : w.re = (logDeriv L s).re - (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re := by
    rw [hw, Complex.sub_re]
  rw [hwre, hsum_re] at hre
  rw [Complex.neg_re]
  linarith
end Salt.SW
end
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
lemma norm_reflectedFactor_eq_on_sphere (c ρ : ℂ) {z : ℂ} (hz : ‖z - c‖ = 3 / 2) :
    ‖reflectedFactor c ρ z‖ = ‖z - ρ‖ := by
  have hns : (Complex.normSq (z - c) : ℂ) = 9 / 4 := by
    rw [Complex.normSq_eq_norm_sq, hz]; push_cast; norm_num
  have hmc : (z - c) * (starRingEnd ℂ) (z - c) = (9 : ℂ) / 4 := by
    rw [Complex.mul_conj]; exact hns
  have hkey : (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)
      = (z - c) * (starRingEnd ℂ) (z - ρ) := by
    have hconj : (starRingEnd ℂ) (z - ρ) = (starRingEnd ℂ) (z - c) - (starRingEnd ℂ) (ρ - c) := by
      rw [← map_sub]; congr 1; ring
    rw [hconj]
    conv_rhs => rw [mul_sub, hmc]
    ring
  rw [reflectedFactor, norm_div, hkey, norm_mul, Complex.norm_conj, hz]
  norm_num
theorem LFunction_norm_logDeriv_sub_sum' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      (∀ s, ‖s - (2 + (t₀ : ℂ) * I)‖ ≤ 23 / 20 → LFunction χ s ≠ 0 →
        ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
          ≤ 120 * Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)))) := by
  classical
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀def
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hcre : c.re = 2 := by rw [hc]; simp
  have hLc : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hc0 : LFunction χ c ≠ 0 := by intro h0; rw [h0, norm_zero] at hLc; linarith
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlog2] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀def]; linarith [p3]
  set U : Set ℂ := ball c (8 / 5) with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c (8 / 5)).isPreconnected
  have hcU : c ∈ U := mem_ball_self (by norm_num)
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ (LFunction χ) U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt (LFunction χ) (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), LFunction χ z = 0 := htop.frequently
    have hz : Set.EqOn (LFunction χ) 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hc0 (hz hcU)
  have h₃f : (divisor (LFunction χ) U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g₈, hg₈_ana, hg₈_ne, hg₈_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Z₈ : Finset ℂ := h₃f.toFinset with hZ₈
  set m₈ : ℂ → ℕ := fun ρ => ((divisor (LFunction χ) U) ρ).toNat with hm₈
  have hdivnn : ∀ u, 0 ≤ (divisor (LFunction χ) U) u := hana.divisor_nonneg
  set P₈ : ℂ → ℂ := fun z => ∏ ρ ∈ Z₈, (z - ρ) ^ (m₈ ρ) with hP₈
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) ⊆ ↑Z₈ := by
    intro u hu
    simp only [hZ₈, Finite.coe_toFinset, Function.mem_support]
    intro hd0; apply hu; simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) = P₈ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z; rw [hP₈]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl; intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : LFunction χ =ᶠ[codiscreteWithin U] (fun z => P₈ z * g₈ z) := by
    filter_upwards [hg₈_eq] with z hz
    rw [hz, hfun]
    simp [Pi.smul_apply', smul_eq_mul]
  have hP₈_ana : AnalyticOnNhd ℂ P₈ U := by
    rw [hP₈]
    exact Finset.analyticOnNhd_fun_prod Z₈ (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hP₈g_ana : AnalyticOnNhd ℂ (fun z => P₈ z * g₈ z) U := hP₈_ana.mul hg₈_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, LFunction χ z = P₈ z * g₈ z := by
    have h1 : ({z | LFunction χ z = P₈ z * g₈ z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn₈ : Set.EqOn (LFunction χ) (fun z => P₈ z * g₈ z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hP₈g_ana hpre hcU hev.frequently
  have hg₈_ne' : ∀ z ∈ U, g₈ z ≠ 0 := fun z hz => hg₈_ne ⟨z, hz⟩
  have hmemZ₈ : ∀ ρ ∈ Z₈, ρ ∈ U ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    have hρsupp : (divisor (LFunction χ) U) ρ ≠ 0 := by
      rw [hZ₈, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]; simp
  set Z' : Finset ℂ := Z₈.filter (fun ρ => ρ ∈ ball c (3 / 2)) with hZ'
  set Zout : Finset ℂ := Z₈.filter (fun ρ => ρ ∉ ball c (3 / 2)) with hZout
  set Pout : ℂ → ℂ := fun z => ∏ ρ ∈ Zout, (z - ρ) ^ (m₈ ρ) with hPout
  set h' : ℂ → ℂ := fun z => g₈ z * Pout z with hh'
  have hZ'mem : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hZ'sub : ∀ ρ ∈ Z', ρ ∈ Z₈ := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hZoutmem : ∀ ρ ∈ Zout, ρ ∉ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hball32_U : ball c (3 / 2) ⊆ U := by rw [hU]; exact ball_subset_ball (by norm_num)
  have hcb32_U : closedBall c (3 / 2) ⊆ U := by rw [hU]; exact closedBall_subset_ball (by norm_num)
  have inv_memb : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) ∧ LFunction χ ρ = 0 :=
    fun ρ hρ => ⟨hZ'mem ρ hρ, (hmemZ₈ ρ (hZ'sub ρ hρ)).2⟩
  have hPout_ana : AnalyticOnNhd ℂ Pout U := by
    rw [hPout]
    exact Finset.analyticOnNhd_fun_prod Zout (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh'_ana_U : AnalyticOnNhd ℂ h' U := by rw [hh']; exact hg₈_ana.mul hPout_ana
  have inv_ana : AnalyticOnNhd ℂ h' (ball c (3 / 2)) := hh'_ana_U.mono hball32_U
  have hPout_ne : ∀ z ∈ ball c (3 / 2), Pout z ≠ 0 := by
    intro z hz
    rw [hPout]; apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ; apply pow_ne_zero; rw [sub_ne_zero]
    intro heq; exact (hZoutmem ρ hρ) (heq ▸ hz)
  have inv_ne : ∀ z ∈ ball c (3 / 2), h' z ≠ 0 := by
    intro z hz; rw [hh']; exact mul_ne_zero (hg₈_ne' z (hball32_U hz)) (hPout_ne z hz)
  have hP'_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) U :=
    Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hsplit_prod : ∀ z : ℂ, P₈ z = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z := by
    intro z
    rw [hP₈, hPout, hZ', hZout]
    exact (Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2))
      (fun ρ => (z - ρ) ^ (m₈ ρ))).symm
  have inv_eqon : Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z)
      (ball c (3 / 2)) := by
    intro z hz
    have hEz : LFunction χ z = P₈ z * g₈ z := hEqOn₈ (hball32_U hz)
    rw [hEz, hsplit_prod z]
    change (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z * g₈ z
      = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * (g₈ z * Pout z)
    ring
  have inv_ident : ∀ s ∈ ball c (3 / 2), LFunction χ s ≠ 0 →
      logDeriv (LFunction χ) s - ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) = logDeriv h' s := by
    intro s hsU hsne
    have hsρ : ∀ ρ ∈ Z', s ≠ ρ := by
      intro ρ hρ hsρ; exact hsne (hsρ ▸ (hmemZ₈ ρ (hZ'sub ρ hρ)).2)
    have hP's : (∏ ρ ∈ Z', (s - ρ) ^ (m₈ ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
    have hh's : h' s ≠ 0 := inv_ne s hsU
    have hlocal : LFunction χ =ᶠ[𝓝 s]
        (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) := by
      filter_upwards [(isOpen_ball (x := c) (ε := 3 / 2)).mem_nhds hsU] with z hz
      exact inv_eqon hz
    have hlogL : logDeriv (LFunction χ) s
        = logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s := by
      rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
    have hlogmul : logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s
        = logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s + logDeriv h' s :=
      logDeriv_mul s hP's hh's ((hP'_ana s (hball32_U hsU)).differentiableAt)
        ((hh'_ana_U s (hball32_U hsU)).differentiableAt)
    have hlogP' : logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s
        = ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) := logDeriv_prod_pow Z' m₈ hsρ
    rw [hlogL, hlogmul, hlogP']; ring
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z',
      (divisor (LFunction χ) U) ρ = (divisor (LFunction χ) (ball c (3 / 2))) ρ := by
    intro ρ hρ
    rw [hana.meromorphicOn.divisor_apply (hball32_U (hZ'mem ρ hρ)),
        hana32.meromorphicOn.divisor_apply (hZ'mem ρ hρ)]
  have hsupp32 : (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)) ⊆ ↑Z' := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρ32 : ρ ∈ ball c (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hloc' : (divisor (LFunction χ) U) ρ = (divisor (LFunction χ) (ball c (3 / 2))) ρ := by
      rw [hana.meromorphicOn.divisor_apply (hball32_U hρ32),
          hana32.meromorphicOn.divisor_apply hρ32]
    have hUne : (divisor (LFunction χ) U) ρ ≠ 0 := by rw [hloc']; exact hρ
    have hρZ₈ : ρ ∈ Z₈ := by rw [hZ₈, Finite.mem_toFinset, Function.mem_support]; exact hUne
    rw [hZ', Finset.coe_filter]; exact ⟨hρZ₈, hρ32⟩
  have hcount : (∑ ρ ∈ Z', (m₈ ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z', (m₈ ρ : ℤ)) = ∑ ρ ∈ Z', divisor (LFunction χ) (ball c (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ
      have hcast : ((m₈ ρ : ℤ)) = divisor (LFunction χ) U ρ := Int.toNat_of_nonneg (hdivnn ρ)
      rw [hcast, hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z', divisor (LFunction χ) (ball c (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp32).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c (3 / 2)
      · exact le_of_eq (by rw [hana32.divisor_apply hu,
          hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf t₀
    have hcountJ := LFunction_zero_count_le χ hne t₀ (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc ∑ ρ ∈ Z', (m₈ ρ : ℝ)
        = ((∑ ρ ∈ Z', (m₈ ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hsup : ∀ z ∈ ball c (3 / 2),
      ‖h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)‖ ≤ M₀ := by
    set G : ℂ → ℂ := fun z => h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ) with hG
    have hrefl_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) U := by
      intro ρ
      have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) U := analyticOnNhd_const
      have hnum : AnalyticOnNhd ℂ
          (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) U :=
        analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      exact hnum.div hden (fun z _ => by norm_num)
    have hrefprod_ana :
        AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)) U :=
      Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => (hrefl_ana ρ).pow _)
    have hG_ana : AnalyticOnNhd ℂ G U := by rw [hG]; exact hh'_ana_U.mul hrefprod_ana
    have hdcc : DiffContOnCl ℂ G (ball c (3 / 2)) :=
      hG_ana.differentiableOn.diffContOnCl_ball hcb32_U
    have hbdry : ∀ w ∈ frontier (ball c (3 / 2)), ‖G w‖ ≤ M₀ := by
      intro w hw
      rw [frontier_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hwU : w ∈ U := by rw [hU, mem_ball, dist_eq_norm, hw]; norm_num
      have hEw : LFunction χ w = P₈ w * g₈ w := hEqOn₈ hwU
      have hnorm_refl : ‖∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖
          = ∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _
        rw [norm_pow, norm_reflectedFactor_eq_on_sphere c ρ hw]
      have hnorm_Pout : ‖Pout w‖ = ∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Zout, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hnorm_P₈ : ‖P₈ w‖ = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Z₈, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hsplit_norm : (∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ)) * (∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ))
          = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [hZ', hZout]
        exact Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2)) _
      have hkey_norm : ‖Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖ = ‖P₈ w‖ := by
        rw [norm_mul, hnorm_Pout, hnorm_refl, hnorm_P₈, ← hsplit_norm]; ring
      have hGnorm : ‖G w‖ = ‖LFunction χ w‖ := by
        have hGw : G w = g₈ w * (Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) := by
          change h' w * (∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) = _
          rw [show h' w = g₈ w * Pout w from rfl]; ring
        rw [hGw, norm_mul, hkey_norm, mul_comm, ← norm_mul, ← hEw]
      have hLw_bound : ‖LFunction χ w‖ ≤ M₀ := by
        have hzc : |w.re - 2| ≤ 3 / 2 := by
          have h := Complex.abs_re_le_norm (w - c)
          rw [Complex.sub_re, hcre, hw] at h; exact h
        have hre_lb : (1 : ℝ) / 2 ≤ w.re := by have := abs_le.mp hzc; linarith [this.1]
        have hre_ub : w.re ≤ 4 := by have := abs_le.mp hzc; linarith [this.2]
        have hgrow := LFunction_growth χ hχ hf hre_lb hre_ub
        have hcnorm : ‖c‖ ≤ 2 + |t₀| := by
          rw [hc]
          calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
            _ = 2 + |t₀| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                norm_num
        have hwnorm : ‖w‖ ≤ 7 / 2 + |t₀| := by
          calc ‖w‖ = ‖c + (w - c)‖ := by ring_nf
            _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
            _ ≤ (2 + |t₀|) + 3 / 2 := by rw [hw]; linarith [hcnorm]
            _ = 7 / 2 + |t₀| := by ring
        have hPnn : (0 : ℝ) ≤ Real.sqrt f * (1 + Real.log f) := sqrtlog_nonneg hf
        have hfac : 3 * (1 + ‖w‖) ≤ 5 * (4 + |t₀|) := by linarith [hwnorm, abs_nonneg t₀]
        rw [hM₀def]
        calc ‖LFunction χ w‖ ≤ 3 * (1 + ‖w‖) * Real.sqrt f * (1 + Real.log f) := hgrow
          _ = (3 * (1 + ‖w‖)) * (Real.sqrt f * (1 + Real.log f)) := by ring
          _ ≤ (5 * (4 + |t₀|)) * (Real.sqrt f * (1 + Real.log f)) :=
              mul_le_mul_of_nonneg_right hfac hPnn
          _ = 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by ring
      calc ‖G w‖ = ‖LFunction χ w‖ := hGnorm
        _ ≤ M₀ := hLw_bound
    intro z hz
    have hzcl : z ∈ closure (ball c (3 / 2)) := by
      rw [closure_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0)]; exact ball_subset_closedBall hz
    exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc hbdry hzcl
  refine ⟨Z', m₈, h', inv_memb, inv_ana, inv_ne, inv_eqon, inv_ident, ?_⟩
  intro s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀1 hLc (fun ρ hρ => (inv_memb ρ hρ).1) hcount
    inv_ana inv_ne inv_eqon inv_ident hsup hs hLs
end Salt.SW
end
section
open Complex ArithmeticFunction
noncomputable section
namespace Salt.SW
private lemma term_char_eq {q : ℕ} (ψ : DirichletCharacter ℂ q) (σ a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term ((fun u : ℕ ↦ (ψ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (a : ℂ) * I) n
      = ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)
          * (ψ (n : ZMod q) * (n : ℂ) ^ (-((a : ℂ) * I))) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hA : (n : ℂ) ^ (σ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  have hB : (n : ℂ) ^ ((a : ℂ) * I) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, Complex.cpow_add _ _ hnc, Complex.cpow_neg,
    Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  field_simp
theorem three_four_one_termwise {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re
      + 4 * (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n).re
      + (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term_zero]
  by_cases hu : IsUnit (n : ZMod q)
  ·
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hr0 : (0 : ℝ) ≤ vonMangoldt n / (n : ℝ) ^ σ :=
      div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
    set r : ℝ := vonMangoldt n / (n : ℝ) ^ σ with hr
    set w : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-((t : ℂ) * I)) with hw
    have hwnorm : w.re * w.re + w.im * w.im = 1 := by
      have hn1 : ‖w‖ = 1 := by
        rw [hw, norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit, one_mul,
          ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos
            (show (0 : ℝ) < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn0)]
        simp
      have hns := Complex.normSq_eq_norm_sq w
      rw [hn1, Complex.normSq_apply] at hns
      simpa using hns
    have e0 : LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n = (r : ℂ) := by
      rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, MulChar.one_apply hu, one_mul, hr,
        Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have e1 : LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n = (r : ℂ) * w := by
      rw [term_char_eq χ σ t hn0, hr, hw]
    have e2 : LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n
        = (r : ℂ) * w ^ 2 := by
      have h := term_char_eq (χ ^ 2) σ (2 * t) hn0
      rw [show ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) by push_cast; ring] at h
      rw [h, hr]
      congr 1
      rw [hw, mul_pow, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0),
        show -(2 * (t : ℂ) * I) = ((2 : ℕ) : ℂ) * (-((t : ℂ) * I)) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [e0, e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hw2 : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, Complex.mul_re]
    rw [hw2]
    have hwim : w.im * w.im = 1 - w.re * w.re := by linarith [hwnorm]
    rw [hwim]
    nlinarith [hr0, mul_nonneg hr0 (sq_nonneg (w.re + 1))]
  ·
    simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, MulChar.map_nonunit _ hu, zero_mul,
      zero_div, Complex.zero_re, mul_zero, add_zero, le_refl]
theorem three_four_one {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      + 4 * (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)).re
      + (LSeries ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  have hσ0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hσ1 : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by
    have : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have hσ2 : (1 : ℝ) < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by
    have : ((σ : ℂ) + 2 * (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have S₀ : Summable (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 hσ0
  have S₁ : Summable (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσ1
  have S₂ : Summable (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hσ2
  have hre₀ : (LSeries ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re :=
    Complex.re_tsum S₀
  have hre₁ : (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n).re :=
    Complex.re_tsum S₁
  have hre₂ : (LSeries ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n).re :=
    Complex.re_tsum S₂
  have hsum₀ := (Complex.hasSum_re S₀.hasSum).summable.mul_left 3
  have hsum₁ := (Complex.hasSum_re S₁.hasSum).summable.mul_left 4
  have hsum₂ := (Complex.hasSum_re S₂.hasSum).summable
  rw [hre₀, hre₁, hre₂, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  exact tsum_nonneg fun n => three_four_one_termwise χ σ t n
theorem three_four_one_logDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (-deriv (LSeries (fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ))) (σ : ℂ)
              / LSeries (fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) (σ : ℂ)).re
      + 4 * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)
              / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((σ : ℂ) + (t : ℂ) * I)).re
      + (-deriv (LSeries (fun u : ℕ ↦ ((χ ^ 2) u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)
              / LSeries (fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  have hσ0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hσ1 : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by
    have : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have hσ2 : (1 : ℝ) < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by
    have : ((σ : ℂ) + 2 * (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  rw [neg_logDeriv_LSeries_eq_LSeries_twist (1 : DirichletCharacter ℂ q) hσ0,
    neg_logDeriv_LSeries_eq_LSeries_twist χ hσ1,
    neg_logDeriv_LSeries_eq_LSeries_twist (χ ^ 2) hσ2]
  exact three_four_one χ hσ t
end Salt.SW
end
end
section
namespace Salt
theorem le_log_of_exp_le {c x : ℝ} (h : Real.exp c ≤ x) : c ≤ Real.log x :=
  (Real.le_log_iff_exp_le ((Real.exp_pos c).trans_le h)).2 h
end Salt
end
section
open Filter Topology MeasureTheory
namespace Salt.SW
private lemma zf_antitone {σ : ℝ} (hσ0 : 0 ≤ σ) :
    AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only
  rw [Real.rpow_neg (by linarith : (0:ℝ) ≤ a), Real.rpow_neg (by linarith : (0:ℝ) ≤ b)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) σ)
    (Real.rpow_le_rpow (by linarith) hab hσ0)
private lemma glogf_antitone {σ : ℝ} (hσ : 1 < σ) :
    AntitoneOn (fun t : ℝ => Real.log t * t ^ (-σ)) (Set.Ici 3) := by
  have hlog3gt1 : (1:ℝ) < Real.log 3 := by
    rw [show (1:ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
  ·
    intro x hx
    simp only [Set.mem_Ici] at hx
    exact ((Real.continuousAt_log (by linarith : x ≠ 0)).mul
      (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith)))).continuousWithinAt
  ·
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    exact ((Real.hasDerivAt_log hx0).mul
      (Real.hasDerivAt_rpow_const (Or.inl hx0))).differentiableAt.differentiableWithinAt
  ·
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hxpos : 0 < x := by linarith
    have hd : HasDerivAt (fun t => Real.log t * t ^ (-σ))
        (x⁻¹ * x ^ (-σ) + Real.log x * (-σ * x ^ ((-σ) - 1))) x :=
      (Real.hasDerivAt_log hxpos.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne'))
    rw [hd.deriv]
    have key1 : x⁻¹ * x ^ (-σ) = x ^ ((-σ) - 1) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, div_eq_mul_inv, mul_comm]
    have hfac : x⁻¹ * x ^ (-σ) + Real.log x * (-σ * x ^ ((-σ) - 1))
        = x ^ ((-σ) - 1) * (1 - σ * Real.log x) := by rw [key1]; ring
    rw [hfac]
    have hpos : 0 < x ^ ((-σ) - 1) := Real.rpow_pos_of_pos hxpos _
    have hlogx : 1 < Real.log x :=
      lt_of_lt_of_le hlog3gt1 (Real.log_le_log (by norm_num) (by linarith))
    have hsig : 1 ≤ σ * Real.log x := by nlinarith only [hσ, hlogx]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
private lemma zf_intervalIntegrable {σ : ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [Set.uIcc_of_ge hab] at hx; exact lt_of_lt_of_le hb hx.1
  exact (Real.continuousAt_rpow_const x (-σ) (Or.inl hx0.ne')).continuousWithinAt
private lemma glogf_intervalIntegrable {σ : ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => Real.log t * t ^ (-σ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [Set.uIcc_of_ge hab] at hx; exact lt_of_lt_of_le hb hx.1
  exact ((Real.continuousAt_log hx0.ne').mul
    (Real.continuousAt_rpow_const x (-σ) (Or.inl hx0.ne'))).continuousWithinAt
private lemma integral_zf {σ : ℝ} (hσ : 1 < σ) (M : ℝ) (hM : 1 ≤ M) :
    ∫ x in (1:ℝ)..M, x ^ (-σ) = M ^ (1 - σ) / (1 - σ) - 1 / (1 - σ) := by
  have h1σ : (1:ℝ) - σ ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.uIcc (1:ℝ) M,
      HasDerivAt (fun t => t ^ (1 - σ) / (1 - σ)) (x ^ (-σ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hM] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - σ)
      (Or.inl hxpos.ne')).div_const (1 - σ)
    have hval : (1 - σ) * x ^ ((1 - σ) - 1) / (1 - σ) = x ^ (-σ) := by
      rw [show (1 - σ) - 1 = -σ by ring]; field_simp
    rwa [hval] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (zf_intervalIntegrable (by norm_num) (by linarith)), Real.one_rpow]
private lemma integral_glogf_le {σ : ℝ} (hσ : 1 < σ) (M : ℝ) (hM : 1 ≤ M) :
    ∫ x in (1:ℝ)..M, Real.log x * x ^ (-σ) ≤ 1 / (σ - 1) ^ 2 := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun t => (-(((σ - 1) * Real.log t + 1) * t ^ (1 - σ))) / (σ - 1) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (1:ℝ) M, HasDerivAt F (Real.log x * x ^ (-σ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hM] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    have hu : HasDerivAt (fun t => (σ - 1) * Real.log t + 1) ((σ - 1) * x⁻¹) x :=
      ((Real.hasDerivAt_log hxpos.ne').const_mul (σ - 1)).add_const 1
    have hv : HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ ((1 - σ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hdiv := (((hu.mul hv).neg).div_const ((σ - 1) ^ 2))
    have hpow : x ^ (1 - σ) = x * x ^ (-σ) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_neg hxpos.le, div_eq_mul_inv]
    have hval : (-((σ - 1) * x⁻¹ * x ^ (1 - σ)
          + ((σ - 1) * Real.log x + 1) * ((1 - σ) * x ^ ((1 - σ) - 1)))) / (σ - 1) ^ 2
        = Real.log x * x ^ (-σ) := by
      rw [show (1 - σ) - 1 = -σ by ring, hpow]
      field_simp
      ring
    rw [hval] at hdiv
    exact hdiv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (glogf_intervalIntegrable (by norm_num) (by linarith))
  rw [hFTC]
  have hF1 : F 1 = -(1 / (σ - 1) ^ 2) := by
    change (-(((σ - 1) * Real.log 1 + 1) * (1:ℝ) ^ (1 - σ))) / (σ - 1) ^ 2 = -(1 / (σ - 1) ^ 2)
    rw [Real.log_one, Real.one_rpow]; ring
  have hFM : F M ≤ 0 := by
    change (-(((σ - 1) * Real.log M + 1) * M ^ (1 - σ))) / (σ - 1) ^ 2 ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [neg_nonpos]
    have hnn : 0 ≤ (σ - 1) * Real.log M + 1 := by nlinarith [Real.log_nonneg hM]
    exact mul_nonneg hnn (Real.rpow_pos_of_pos (by linarith) _).le
  rw [hF1]; linarith
private lemma ofReal_zeta_term (n : ℕ) (σ : ℝ) :
    ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ) = 1 / (n : ℂ) ^ (σ : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg,
    Complex.cpow_neg, ← one_div]
private lemma term_log_eq (n : ℕ) (σ : ℝ) :
    LSeries.term ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) n = ((Real.log (n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_def₀ (by simp) (σ : ℂ) n, Complex.ofReal_mul, ← Complex.natCast_log]
  congr 1
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg]
theorem neg_logDeriv_zeta_le {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) + 1 := by
  have hσC : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact h1
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hp : 0 < σ - 1 := by linarith
  set Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-σ) with hZ_def
  have hZsummable : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    have : (fun n : ℕ => (n : ℝ) ^ (-σ)) = (fun n : ℕ => 1 / (n : ℝ) ^ σ) := by
      funext n; rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [this]; exact Real.summable_one_div_nat_rpow.mpr h1
  have hzeta : riemannZeta (σ : ℂ) = (Z : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hσC, hZ_def, Complex.ofReal_tsum]
    exact tsum_congr (fun n => (ofReal_zeta_term n σ).symm)
  have hZlb : 1 / (σ - 1) ≤ Z := by
    have key : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ (1 - σ) / (1 - σ) - 1 / (1 - σ) ≤ Z := by
      intro M hM
      have hle : ∫ x in (1:ℝ)..(M : ℝ), x ^ (-σ) ≤ ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)) ^ (-σ) := by
        have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc (↑(1 : ℕ)) (↑M)) :=
          (zf_antitone hσ0).mono (by rw [Nat.cast_one]; exact Set.Icc_subset_Ici_self)
        have := AntitoneOn.integral_le_sum_Ico hM hanti
        rwa [Nat.cast_one] at this
      have hsum : ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)) ^ (-σ) ≤ Z :=
        Summable.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _) hZsummable
      rw [integral_zf h1 (M : ℝ) (by exact_mod_cast hM)] at hle
      linarith
    have htend0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
      have hrw : (fun M : ℕ => (M : ℝ) ^ (1 - σ)) = (fun M : ℕ => (M : ℝ) ^ (-(σ - 1))) := by
        funext M; rw [show (1:ℝ) - σ = -(σ - 1) by ring]
      rw [hrw]
      exact (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
    have h1σ : (1 : ℝ) - σ ≠ 0 := by linarith
    have hσ1' : σ - 1 ≠ 0 := by linarith
    have htend : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - σ) / (1 - σ) - 1 / (1 - σ)) atTop
        (𝓝 (1 / (σ - 1))) := by
      have h := (htend0.div_const (1 - σ)).sub_const (1 / (1 - σ))
      have heq : (0 : ℝ) / (1 - σ) - 1 / (1 - σ) = 1 / (σ - 1) := by field_simp; ring
      rwa [heq] at h
    exact le_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with M hM using key M hM)
  have hZpos : 0 < Z := lt_of_lt_of_le (one_div_pos.mpr hp) hZlb
  set g : ℕ → ℝ := fun n => Real.log (n : ℝ) * (n : ℝ) ^ (-σ) with hg_def
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n; rw [hg_def]
    exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hLSS : LSeriesSummable ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) := by
    have h := LSeriesSummable_logMul_of_lt_re (f := (1 : ℕ → ℂ)) (s := (σ : ℂ))
      (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h1)
    have heq : LSeries.logMul (1 : ℕ → ℂ) = (fun u : ℕ ↦ (Complex.log u : ℂ)) := by
      funext n; simp [LSeries.logMul]
    rwa [heq] at h
  have hg_summable : Summable g := by
    rw [← Complex.summable_ofReal]
    exact Summable.congr hLSS (fun n => term_log_eq n σ)
  set Slog : ℝ := ∑' n, g n with hSlog_def
  have hlog_eq : LSeries ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) = (Slog : ℂ) := by
    change ∑' n, LSeries.term ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) n = (Slog : ℂ)
    rw [hSlog_def, Complex.ofReal_tsum]
    exact tsum_congr (fun n => term_log_eq n σ)
  have htail : ∑' n : ℕ, g (n + 4) ≤ 1 / (σ - 1) ^ 2 := by
    apply Real.tsum_le_of_sum_range_le (fun i => hg_nonneg _)
    intro N
    have hcmp := AntitoneOn.sum_le_integral (x₀ := (3 : ℝ)) (a := N)
      (f := fun t => Real.log t * t ^ (-σ))
      ((glogf_antitone h1).mono (by
        intro y hy; simp only [Set.mem_Icc] at hy; exact Set.mem_Ici.mpr hy.1))
    have hL : ∀ i : ℕ, (fun t => Real.log t * t ^ (-σ)) ((3 : ℝ) + ↑(i + 1)) = g (i + 4) := by
      intro i
      have hcast : (3 : ℝ) + ↑(i + 1) = ↑(i + 4) := by push_cast; ring
      simp only [hg_def, hcast]
    have hI : ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) ≤ 1 / (σ - 1) ^ 2 := by
      have hsplit : ∫ t in (1:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ)
          = (∫ t in (1:ℝ)..(3:ℝ), Real.log t * t ^ (-σ))
            + ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (glogf_intervalIntegrable (by norm_num) (by norm_num))
          (glogf_intervalIntegrable (by norm_num) (by positivity))).symm
      have hnn13 : 0 ≤ ∫ t in (1:ℝ)..(3:ℝ), Real.log t * t ^ (-σ) := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t ht
        simp only [Set.mem_Icc] at ht
        exact mul_nonneg (Real.log_nonneg ht.1) (Real.rpow_nonneg (by linarith) _)
      have hbig := integral_glogf_le h1 (3 + ↑N) (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
      linarith
    calc ∑ i ∈ Finset.range N, g (i + 4)
        = ∑ i ∈ Finset.range N, (fun t => Real.log t * t ^ (-σ)) ((3 : ℝ) + ↑(i + 1)) :=
          Finset.sum_congr rfl (fun i _ => (hL i).symm)
      _ ≤ ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) := hcmp
      _ ≤ 1 / (σ - 1) ^ 2 := hI
  have hg23 : g 2 + g 3 ≤ 1 := by
    have hg2 : g 2 ≤ 1 / 2 := by
      rw [hg_def]
      have h2p : (2 : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [show (1:ℝ)/2 = (2:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hl2 : Real.log ((2:ℕ) : ℝ) ≤ 1 := by
        rw [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      have hlnn : 0 ≤ Real.log ((2:ℕ) : ℝ) := Real.log_natCast_nonneg 2
      have hrnn : 0 ≤ (2 : ℝ) ^ (-σ) := Real.rpow_nonneg (by norm_num) _
      calc Real.log ((2:ℕ) : ℝ) * ((2:ℕ) : ℝ) ^ (-σ)
          = Real.log ((2:ℕ) : ℝ) * (2 : ℝ) ^ (-σ) := by rw [Nat.cast_ofNat]
        _ ≤ 1 * (1 / 2) := by
            apply mul_le_mul hl2 h2p hrnn (by norm_num)
        _ = 1 / 2 := by ring
    have hg3 : g 3 ≤ 1 / 2 := by
      rw [hg_def]
      have h3p : (3 : ℝ) ^ (-σ) ≤ 1 / 3 := by
        rw [show (1:ℝ)/3 = (3:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlog3 : Real.log ((3:ℕ) : ℝ) ≤ 2 * Real.log 2 := by
        rw [Nat.cast_ofNat, show (2:ℝ) * Real.log 2 = Real.log ((2:ℝ) ^ (2:ℕ)) by
          rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have hlnn : 0 ≤ Real.log ((3:ℕ) : ℝ) := Real.log_natCast_nonneg 3
      have hrnn : 0 ≤ (3 : ℝ) ^ (-σ) := Real.rpow_nonneg (by norm_num) _
      calc Real.log ((3:ℕ) : ℝ) * ((3:ℕ) : ℝ) ^ (-σ)
          = Real.log ((3:ℕ) : ℝ) * (3 : ℝ) ^ (-σ) := by rw [Nat.cast_ofNat]
        _ ≤ (2 * Real.log 2) * (1 / 3) := by
            apply mul_le_mul hlog3 h3p hrnn (by positivity)
        _ ≤ 1 / 2 := by linarith only [Real.log_two_lt_d9]
    linarith
  have hSlog : Slog ≤ 1 / (σ - 1) ^ 2 + 1 := by
    have hsplit : Slog = (∑ i ∈ Finset.range 4, g i) + ∑' n, g (n + 4) := by
      rw [hSlog_def]; exact (Summable.sum_add_tsum_nat_add 4 hg_summable).symm
    have hg0 : g 0 = 0 := by rw [hg_def]; simp [Real.log_zero]
    have hg1 : g 1 = 0 := by rw [hg_def]; simp [Real.log_one]
    have hsum4 : (∑ i ∈ Finset.range 4, g i) = g 2 + g 3 := by
      simp [Finset.sum_range_succ, hg0, hg1]
    rw [hsplit, hsum4]
    linarith [htail, hg23]
  have hval : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re = Slog / Z := by
    have hderiv : -deriv riemannZeta (σ : ℂ) = (Slog : ℂ) := by
      have hz_eq : deriv riemannZeta (σ : ℂ) = deriv (LSeries (1 : ℕ → ℂ)) (σ : ℂ) := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσC] with z hz
        exact (LSeries_one_eq_riemannZeta hz).symm
      rw [hz_eq, LSeries_deriv (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h1), neg_neg]
      rw [show LSeries.logMul (1 : ℕ → ℂ) = (fun u : ℕ ↦ (Complex.log u : ℂ)) by funext n; simp [LSeries.logMul]]
      exact hlog_eq
    rw [hderiv, hzeta, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hval]
  have hZinv : 1 / Z ≤ σ - 1 := by
    rw [div_le_iff₀ hZpos]
    have h := mul_le_mul_of_nonneg_left hZlb hp.le
    rwa [mul_one_div, div_self hp.ne'] at h
  calc Slog / Z = Slog * (1 / Z) := by rw [mul_one_div]
    _ ≤ (1 / (σ - 1) ^ 2 + 1) * (σ - 1) := by
        exact mul_le_mul hSlog hZinv (one_div_nonneg.mpr hZpos.le) (by positivity)
    _ = 1 / (σ - 1) + (σ - 1) := by field_simp
    _ ≤ 1 / (σ - 1) + 1 := by linarith
theorem neg_logDeriv_LFunction_trivChar_le (q : ℕ) [NeZero q] {σ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re
      ≤ 1 / (σ - 1) + 1 := by
  have hσC : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact h1
  have hσ1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [Complex.ofReal_re, Complex.one_re] at this; linarith
  have hrp : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) < 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)⟩
  have hpcpow : ∀ p ∈ q.primeFactors,
      (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro p hp
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(σ : ℂ))) ≠ 0 := by
    intro p hp
    rw [hpcpow p hp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact ne_of_gt (by linarith [(hrp p hp).2])
  have hp_ne : ∀ p ∈ q.primeFactors, (p : ℂ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  set P : ℂ → ℂ := fun s => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)) with hP_def
  have hP0 : P (σ : ℂ) ≠ 0 := by rw [hP_def]; exact Finset.prod_ne_zero_iff.mpr hfac_ne
  have hζ0 : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hσC
  have hfac_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ) := fun p hp =>
    (differentiableAt_const 1).sub ((differentiableAt_id.neg).const_cpow (Or.inl (hp_ne p hp)))
  have hPdiff : DifferentiableAt ℂ P (σ : ℂ) := by
    rw [hP_def]; exact DifferentiableAt.fun_finsetProd hfac_diff
  have hζdiff : DifferentiableAt ℂ riemannZeta (σ : ℂ) := differentiableAt_riemannZeta hσ1
  have hLmul : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)
      = logDeriv P (σ : ℂ) + logDeriv riemannZeta (σ : ℂ) := by
    have hEq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 (σ : ℂ)]
        fun s => P s * riemannZeta s := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hσ1] with s hs
      rw [hP_def]
      exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by simpa using hs)
    have hcong : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)
        = logDeriv (fun s => P s * riemannZeta s) (σ : ℂ) := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul (σ : ℂ) hP0 hζ0 hPdiff hζdiff]
  have hPfacval : ∀ p ∈ q.primeFactors,
      logDeriv (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ)
        = ((Real.log p * (p : ℝ) ^ (-σ) / (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro p hp
    have hg : HasDerivAt (fun s : ℂ => -s) (-1 : ℂ) (σ : ℂ) := (hasDerivAt_id (σ : ℂ)).neg
    have hcp : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-s))
        ((p : ℂ) ^ (-(σ : ℂ)) * Complex.log p * (-1)) (σ : ℂ) :=
      hg.const_cpow (Or.inl (hp_ne p hp))
    have hfp : HasDerivAt (fun s : ℂ => 1 - (p : ℂ) ^ (-s))
        (Complex.log p * (p : ℂ) ^ (-(σ : ℂ))) (σ : ℂ) := by
      have h := hcp.const_sub 1
      rw [show -((p : ℂ) ^ (-(σ : ℂ)) * Complex.log p * (-1))
        = Complex.log p * (p : ℂ) ^ (-(σ : ℂ)) by ring] at h
      exact h
    rw [logDeriv_apply, hfp.deriv, hpcpow p hp, ← Complex.natCast_log, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  have hPre : 0 ≤ (logDeriv P (σ : ℂ)).re := by
    have hsum : logDeriv P (σ : ℂ)
        = ∑ p ∈ q.primeFactors, logDeriv (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ) := by
      rw [hP_def]; exact logDeriv_prod hfac_ne hfac_diff
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg (fun p hp => ?_)
    rw [hPfacval p hp, Complex.ofReal_re]
    exact div_nonneg
      (mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg (by positivity) _))
      (by linarith [(hrp p hp).2])
  have hζbound : (-(logDeriv riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + 1 := by
    rw [logDeriv_apply, ← neg_div]
    exact neg_logDeriv_zeta_le h1 h2
  rw [hLmul, neg_add, Complex.add_re]
  have hPneg : (-(logDeriv P (σ : ℂ))).re ≤ 0 := by rw [Complex.neg_re]; linarith [hPre]
  linarith [hζbound, hPneg]
end Salt.SW
end
section
namespace Salt.SW
open Complex DirichletCharacter Finset Filter
open scoped Topology
instance instNeZeroConductor {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
noncomputable def eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) (p : ℕ) : ℂ → ℂ :=
  fun s => 1 - ψ p * (p : ℂ) ^ (-s)
noncomputable def eulerCorr {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, eulerFactor χ.primitiveCharacter p s
theorem hasDerivAt_eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (s : ℂ) :
    HasDerivAt (eulerFactor ψ p) (ψ p * (p : ℂ) ^ (-s) * Complex.log p) s := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log p * (-1)) s :=
    ((hasDerivAt_id s).neg).const_cpow (Or.inl hpc)
  have key := (hasDerivAt_const s (1 : ℂ)).sub (hc.const_mul (ψ p))
  have hval : (0 : ℂ) - ψ p * ((p : ℂ) ^ (-s) * Complex.log p * (-1))
      = ψ p * (p : ℂ) ^ (-s) * Complex.log p := by ring
  rw [hval] at key
  exact key
theorem differentiableAt_eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (s : ℂ) : DifferentiableAt ℂ (eulerFactor ψ p) s :=
  (hasDerivAt_eulerFactor ψ hp s).differentiableAt
theorem eulerFactor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : eulerFactor ψ p s ≠ 0 := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hlt1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hP1 (by linarith)
  have hnorm : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow]
    calc ‖ψ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) := by
          gcongr; exact ψ.norm_le_one _
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hlt1
  intro h
  rw [eulerFactor, sub_eq_zero] at h
  rw [← h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm
theorem eulerCorr_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    eulerCorr χ s ≠ 0 := by
  rw [eulerCorr, Finset.prod_ne_zero_iff]
  exact fun p hp => eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs
theorem LFunction_eq_primitive_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h1 : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s = LFunction χ.primitiveCharacter s * eulerCorr χ s := by
  have h1' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h1 with hχ | hs1
    · exact Or.inl fun hp => hχ (by
        rw [← changeLevel_primitiveCharacter χ, hp, changeLevel_one])
    · exact Or.inr hs1
  have h := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h1'
  rw [changeLevel_primitiveCharacter] at h
  rw [h]; rfl
theorem logDeriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hL₁ : LFunction χ.primitiveCharacter s ≠ 0) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    logDeriv (LFunction χ) s
      = logDeriv (LFunction χ.primitiveCharacter) s
        + ∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s := by
  have h1' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h1 with hχ | hs1
    · exact Or.inl fun hp => hχ (by
        rw [← changeLevel_primitiveCharacter χ, hp, changeLevel_one])
    · exact Or.inr hs1
  have hev : LFunction χ =ᶠ[𝓝 s] (fun z => LFunction χ.primitiveCharacter z * eulerCorr χ z) := by
    rcases h1 with hχ | hs1
    · exact Filter.Eventually.of_forall
        (fun z => LFunction_eq_primitive_mul χ (Or.inl hχ))
    · refine Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds (by simpa using hs1))
        (fun z (hz : z ∈ ({1}ᶜ : Set ℂ)) => ?_)
      exact LFunction_eq_primitive_mul χ (Or.inr (by simpa using hz))
  have hlog_eq : logDeriv (LFunction χ) s
      = logDeriv (fun z => LFunction χ.primitiveCharacter z * eulerCorr χ z) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hdL₁ : DifferentiableAt ℂ (LFunction χ.primitiveCharacter) s :=
    differentiableAt_LFunction _ _ h1'.symm
  have hdcorr : DifferentiableAt ℂ (eulerCorr χ) s :=
    DifferentiableAt.fun_finsetProd
      (fun p hp => differentiableAt_eulerFactor _ (Nat.prime_of_mem_primeFactors hp) s)
  have hcorr_ne : eulerCorr χ s ≠ 0 := eulerCorr_ne_zero χ hs
  have hprod : logDeriv (eulerCorr χ) s
      = ∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s :=
    logDeriv_prod (fun p hp => eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs)
      (fun p hp => differentiableAt_eulerFactor _ (Nat.prime_of_mem_primeFactors hp) s)
  rw [hlog_eq, logDeriv_mul s hL₁ hcorr_ne hdL₁ hdcorr, hprod]
theorem LFunction_eq_zero_iff_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s = 0 ↔ LFunction χ.primitiveCharacter s = 0 := by
  rw [LFunction_eq_primitive_mul χ h1, mul_eq_zero]
  refine ⟨fun h => h.resolve_right (eulerCorr_ne_zero χ hs), Or.inl⟩
theorem norm_logDeriv_eulerFactor_le {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) : ‖logDeriv (eulerFactor ψ p) s‖ ≤ Real.log p := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hLnn : 0 ≤ Real.log p := Real.log_nonneg hP1
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  set pσ : ℝ := (p : ℝ) ^ (-s.re) with hpσ
  have hpσ0 : 0 < pσ := Real.rpow_pos_of_pos hP0 _
  have hge : (2 : ℝ) ≤ (p : ℝ) ^ s.re :=
    le_trans hP2 (by simpa using Real.rpow_le_rpow_of_exponent_le hP1 hs)
  have hprod1 : pσ * (p : ℝ) ^ s.re = 1 := by
    rw [hpσ, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  have hpσ_half : pσ ≤ 1 / 2 := by
    linarith only [hprod1, mul_le_mul_of_nonneg_left hge hpσ0.le]
  have hden : 0 < 1 - pσ := by linarith
  have hderiv : deriv (eulerFactor ψ p) s = ψ p * (p : ℂ) ^ (-s) * Complex.log p :=
    (hasDerivAt_eulerFactor ψ hp s).deriv
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = pσ := by
    rw [hpσ, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hlogp : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [hcast, ← Complex.ofReal_log hP0.le, Complex.norm_of_nonneg (Real.log_nonneg hP1)]
  have hnum : ‖deriv (eulerFactor ψ p) s‖ ≤ pσ * Real.log p := by
    rw [hderiv, norm_mul, norm_mul, hcpow, hlogp]
    calc ‖ψ p‖ * pσ * Real.log p ≤ 1 * pσ * Real.log p := by gcongr; exact ψ.norm_le_one _
      _ = pσ * Real.log p := by ring
  have hfac : 1 - pσ ≤ ‖eulerFactor ψ p s‖ := by
    have hX : ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ pσ := by
      rw [norm_mul, hcpow]
      calc ‖ψ p‖ * pσ ≤ 1 * pσ := by gcongr; exact ψ.norm_le_one _
        _ = pσ := one_mul _
    have hsub : ‖(1 : ℂ)‖ - ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ ‖eulerFactor ψ p s‖ := by
      rw [eulerFactor]; exact norm_sub_norm_le _ _
    rw [norm_one] at hsub
    linarith
  have hfac0 : 0 < ‖eulerFactor ψ p s‖ := lt_of_lt_of_le hden hfac
  rw [logDeriv_apply, norm_div, div_le_iff₀ hfac0]
  calc ‖deriv (eulerFactor ψ p) s‖
      ≤ pσ * Real.log p := hnum
    _ ≤ Real.log p * (1 - pσ) := by
        linarith only [mul_nonneg hLnn (show (0 : ℝ) ≤ 1 - 2 * pσ by linarith)]
    _ ≤ Real.log p * ‖eulerFactor ψ p s‖ := mul_le_mul_of_nonneg_left hfac hLnn
theorem norm_logDeriv_LFunction_sub_primitive_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) (hL₁ : LFunction χ.primitiveCharacter s ≠ 0) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    ‖logDeriv (LFunction χ) s - logDeriv (LFunction χ.primitiveCharacter) s‖ ≤ Real.log q := by
  have hsre : (0 : ℝ) < s.re := lt_of_lt_of_le one_pos hs
  rw [logDeriv_LFunction_eq χ hsre hL₁ h1, add_sub_cancel_left]
  calc ‖∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s‖
      ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (eulerFactor χ.primitiveCharacter p) s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
        Finset.sum_le_sum
          (fun p hp => norm_logDeriv_eulerFactor_le _ (Nat.prime_of_mem_primeFactors hp) hs)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
    _ ≤ Real.log q := by
        apply Real.log_le_log
        · apply Finset.prod_pos
          exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        · rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
            (Nat.prod_primeFactors_dvd q)
end Salt.SW
end
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma neg_logDeriv_LSeries_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (LSeries (fun u : ℕ ↦ (ψ u : ℂ))) s / LSeries (fun u : ℕ ↦ (ψ u : ℂ)) s = -logDeriv (LFunction ψ) s := by
  have h1 : LFunction ψ s = LSeries (fun u : ℕ ↦ (ψ u : ℂ)) s := LFunction_eq_LSeries ψ hs
  have h2 : deriv (LFunction ψ) s = deriv (LSeries (fun u : ℕ ↦ (ψ u : ℂ))) s := deriv_LFunction_eq_deriv_LSeries ψ hs
  rw [logDeriv_apply, h1, h2, neg_div]
lemma log_four_M0_le {f q : ℕ} {t γ : ℝ} (hf2 : 2 ≤ f) (hfq : f ≤ q) (hq2 : 2 ≤ q)
    (ht : |t| ≤ 2 * |γ|) :
    Real.log (4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))))
      ≤ 6 * Real.log ((q : ℝ) * (|γ| + 2)) := by
  have hγ0 : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hf2R : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf2
  have hfqR : (f : ℝ) ≤ (q : ℝ) := by exact_mod_cast hfq
  have hfpos : (0 : ℝ) < (f : ℝ) := by linarith
  set Q : ℝ := (q : ℝ) * (|γ| + 2) with hQ
  have hQ4 : (4 : ℝ) ≤ Q := by
    rw [hQ]; linarith only [hq2R, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) hγ0]
  have hQpos : (0 : ℝ) < Q := by linarith
  have hqQ : (q : ℝ) ≤ Q := by rw [hQ]; nlinarith only [hγ0, hQ4, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  have hfQ : (f : ℝ) ≤ Q := le_trans hfqR hqQ
  have hlogf_nn : (0 : ℝ) ≤ Real.log (f : ℝ) := Real.log_nonneg (by linarith)
  have hb20 : (20 : ℝ) ≤ Q ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hQ4 3)
  have hb1 : (4 + |t|) ≤ Q := by
    rw [hQ]
    linarith only [ht, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ |γ| + 2 by linarith)]
  have hQQ2 : Q ≤ Q ^ 2 := by nlinarith only [hQ4]
  have hb2 : Real.sqrt (f : ℝ) ≤ Q := by
    rw [show Q = Real.sqrt (Q ^ 2) from (Real.sqrt_sq hQpos.le).symm]
    exact Real.sqrt_le_sqrt (by linarith only [hQQ2, hqQ, hfqR])
  have hb3 : (1 + Real.log (f : ℝ)) ≤ Q := by
    have hle : Real.log (f : ℝ) + 1 ≤ (f : ℝ) := by
      have h := Real.add_one_le_exp (Real.log (f : ℝ)); rwa [Real.exp_log hfpos] at h
    linarith [hfQ]
  have hn1 : (0 : ℝ) ≤ 4 + |t| := by positivity
  have hn2 : (0 : ℝ) ≤ Real.sqrt (f : ℝ) := Real.sqrt_nonneg _
  have hn3 : (0 : ℝ) ≤ 1 + Real.log (f : ℝ) := by linarith [hlogf_nn]
  have hnQ3 : (0 : ℝ) ≤ Q ^ 3 := by positivity
  have hprod : 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) ≤ Q ^ 6 := by
    calc 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)))
        = 20 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) := by ring
      _ ≤ Q ^ 3 * Q * Q * Q :=
          mul_le_mul (mul_le_mul (mul_le_mul hb20 hb1 hn1 hnQ3) hb2 hn2
            (mul_nonneg hnQ3 hQpos.le)) hb3 hn3
            (mul_nonneg (mul_nonneg hnQ3 hQpos.le) hQpos.le)
      _ = Q ^ 6 := by ring
  have hposarg : (0 : ℝ) < 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
    have : (0 : ℝ) < Real.sqrt (f : ℝ) := Real.sqrt_pos.mpr hfpos
    positivity
  calc Real.log (4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))))
      ≤ Real.log (Q ^ 6) := Real.log_le_log hposarg hprod
    _ = 6 * Real.log Q := by rw [Real.log_pow]; push_cast; ring
lemma mem_zeros_of_factorization {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {c : ℂ} {r : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ} {h : ℂ → ℂ}
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn (LFunction χ) (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρball : ρ ∈ ball c r) (hρ0 : LFunction χ ρ = 0) :
    ρ ∈ Z ∧ 1 ≤ m ρ := by
  have hval : LFunction χ ρ = (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) * h ρ := hEqOn hρball
  rw [hρ0] at hval
  have hhρ : h ρ ≠ 0 := hne_h ρ hρball
  have hP0 : (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) = 0 :=
    (mul_eq_zero.mp hval.symm).resolve_right hhρ
  rw [Finset.prod_eq_zero_iff] at hP0
  obtain ⟨ρ', hρ'Z, hpow⟩ := hP0
  rw [pow_eq_zero_iff'] at hpow
  obtain ⟨hsub, hm⟩ := hpow
  have hρeq : ρ = ρ' := by rwa [sub_eq_zero] at hsub
  subst hρeq
  exact ⟨hρ'Z, Nat.one_le_iff_ne_zero.mpr hm⟩
lemma term_re_nonneg {Z : Finset ℂ} (m : ℂ → ℕ) {s : ℂ}
    (hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re) :
    ∀ ρ' ∈ Z, 0 ≤ (m ρ' : ℝ) * (1 / (s - ρ')).re := by
  intro ρ' hρ'
  refine mul_nonneg (by positivity) ?_
  rw [one_div, Complex.inv_re]
  exact div_nonneg (hpos ρ' hρ').le (Complex.normSq_nonneg _)
lemma zero_free_extraction {Lq β C dd : ℝ}
    (hL : 0 < Lq) (hdd : 0 < dd) (hCdd : C * dd = 1 / 2) (hβ : β < 1)
    (hchain : 4 / (dd / Lq + (1 - β)) ≤ 3 / (dd / Lq) + C * Lq) :
    dd / (7 * Lq) ≤ 1 - β := by
  set B : ℝ := dd / Lq with hBdef
  have hBpos : 0 < B := div_pos hdd hL
  have hBne : B ≠ 0 := ne_of_gt hBpos
  set u : ℝ := 1 - β with hudef
  have hupos : 0 < u := by rw [hudef]; linarith
  have hBupos : 0 < B + u := by linarith
  have hLB : Lq * B = dd := by rw [hBdef]; field_simp
  have hrw : 3 / B + C * Lq = (3 + C * Lq * B) / B := by field_simp
  rw [hrw, div_le_div_iff₀ hBupos hBpos] at hchain
  have hCLB : C * Lq * B = 1 / 2 := by rw [mul_assoc, hLB]; exact hCdd
  rw [hCLB] at hchain
  have hfin : B ≤ 7 * u := by linarith only [hchain]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 7 * Lq)]
  rw [hBdef, div_le_iff₀ hL] at hfin
  linarith only [hfin]
lemma neg_reLogDeriv_le_drop {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) (t : ℝ) {s : ℂ}
    (hsc : ‖s - (2 + (t : ℂ) * I)‖ ≤ 23 / 20) (hσ1 : 1 < s.re) :
    (-logDeriv (LFunction ψ) s).re
      ≤ 120 * Real.log (4 * (5 * (4 + |t|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  obtain ⟨Z, m, h, hZmem, -, -, -, -, hnum⟩ := LFunction_norm_logDeriv_sub_sum' ψ hψ hf t
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hσ1)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith
  have hsum_nn : 0 ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.sum_nonneg (term_re_nonneg m hpos)
  linarith [hre, hsum_nn]
lemma neg_reLogDeriv_le_keep {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) {ρ : ℂ} (hρ0 : LFunction ψ ρ = 0)
    (hβlt : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    (-logDeriv (LFunction ψ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        - 1 / (σ - ρ.re) := by
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  obtain ⟨Z, m, h, hZmem, -, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' ψ hψ hf ρ.im
  set c : ℂ := 2 + (ρ.im : ℂ) * I with hcdef
  set s : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hsdef
  have hsc : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsdef, hcdef]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hsre : (1 : ℝ) < s.re := by rw [hsdef]; simpa using hσ1
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hsre)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hcdef]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization hne_h hEqOn hρball hρ0
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith [hsre]
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hsdef]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hterm_re : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hsingle : (m ρ : ℝ) * (1 / (s - ρ)).re ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.single_le_sum (term_re_nonneg m hpos) hρZ
  have hlow : 1 / (σ - ρ.re) ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    have h1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have h2 : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    have h3 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by rw [hterm_re]; nlinarith [h1, h2]
    linarith [h3, hsingle]
  linarith [hre, hlow]
theorem zero_free_region_primitive_at :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - 1 / 50456 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  intro q hNe χ hχ hsq ρ hzero _hre
  have hχ1 : χ ≠ 1 := fun h => hsq (by rw [h, one_pow])
  have hcond : χ.conductor = q := hχ
  have hq2 : 2 ≤ q := by
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lval : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLdef
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) * (|ρ.im| + 2) := by
    linarith only [hqR2, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
  have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4 : (1 : ℝ) ≤ Real.log 4 := le_log_of_exp_le hexp4
  have hL1 : (1 : ℝ) ≤ Lval := le_trans h4 (Real.log_le_log (by norm_num) hQ4)
  have hLpos : (0 : ℝ) < Lval := by linarith
  have hLne : Lval ≠ 0 := ne_of_gt hLpos
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hzero
  rcases le_or_gt ρ.re (1 / 2) with hβle | hβgt
  ·
    have hc0 : (1 / 50456 : ℝ) / Lval ≤ 1 / 50456 := by
      rw [div_le_iff₀ hLpos]; linarith only [hL1]
    linarith [hc0, hβle]
  ·
    set dd : ℝ := 1 / 7208 with hdddef
    have hddpos : (0 : ℝ) < dd := by norm_num
    have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
    set σ : ℝ := 1 + dd / Lval with hσdef
    have hddL : dd / Lval ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith only [hL1, hddpos]
    have hσ1 : 1 < σ := by
      rw [hσdef]
      have hpos : 0 < dd / Lval := div_pos hddpos hLpos
      linarith
    have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
    have h341 := three_four_one_logDeriv χ hσ1 ρ.im
    set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
    set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
    have hσ0C : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
    have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
    have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
    rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ0C,
        neg_logDeriv_LSeries_eq χ hσ1C, neg_logDeriv_LSeries_eq (χ ^ 2) hσ2C] at h341
    have hA0 : (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 :=
      neg_logDeriv_LFunction_trivChar_le q hσ1 hσ2.le
    have hA1 : (-logDeriv (LFunction χ) s1).re
        ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          - 1 / (σ - ρ.re) := by
      have h := neg_reLogDeriv_le_keep χ hχ hq2 hzero hβgt hβ1 hσ1 hσ2
      rw [← hs1def] at h; exact h
    have hf2q : (χ ^ 2).conductor ≤ q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level (χ ^ 2))
    have hf22 : 2 ≤ (χ ^ 2).conductor := by
      have hc1 : (χ ^ 2).conductor ≠ 1 := fun h => hsq (eq_one_iff_conductor_eq_one.mpr h)
      have hc0' : (χ ^ 2).conductor ≠ 0 := (χ ^ 2).conductor_ne_zero
      omega
    have hprim : ((χ ^ 2).primitiveCharacter).IsPrimitive := primitiveCharacter_isPrimitive (χ ^ 2)
    have hχ2'ne1 : (χ ^ 2).primitiveCharacter ≠ 1 := ne_one_of_isPrimitive _ hprim hf22
    have hL1s2 : LFunction (χ ^ 2).primitiveCharacter s2 ≠ 0 :=
      LFunction_ne_zero_of_one_le_re (χ ^ 2).primitiveCharacter (Or.inl hχ2'ne1) hσ2C.le
    have hsc2 : ‖s2 - (2 + ((2 * ρ.im : ℝ) : ℂ) * I)‖ ≤ 23 / 20 := by
      have he : s2 - (2 + ((2 * ρ.im : ℝ) : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
        rw [hs2def]; push_cast; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
      linarith
    have hdrop := neg_reLogDeriv_le_drop (χ ^ 2).primitiveCharacter hprim hf22 (2 * ρ.im) hsc2 hσ2C
    have hbr := norm_logDeriv_LFunction_sub_primitive_le (χ ^ 2) hσ2C.le hL1s2 (Or.inl hsq)
    have hA2 : (-logDeriv (LFunction (χ ^ 2)) s2).re
        ≤ (-logDeriv (LFunction (χ ^ 2).primitiveCharacter) s2).re + Real.log (q : ℝ) := by
      have habs := (Complex.abs_re_le_norm _).trans hbr
      rw [Complex.sub_re] at habs
      rw [Complex.neg_re, Complex.neg_re]
      linarith [abs_le.mp habs |>.1]
    have hA2full : (-logDeriv (LFunction (χ ^ 2)) s2).re
        ≤ 120 * Real.log (4 * (5 * (4 + |2 * ρ.im|) * Real.sqrt ((χ ^ 2).conductor : ℝ)
            * (1 + Real.log ((χ ^ 2).conductor : ℝ)))) + Real.log (q : ℝ) := by
      linarith [hA2, hdrop]
    have hB1 : 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        ≤ 720 * Lval := by
      have := log_four_M0_le (f := q) (q := q) (t := ρ.im) (γ := ρ.im) hq2 le_rfl hq2
        (by linarith [abs_nonneg ρ.im])
      rw [← hLdef] at this; linarith [this]
    have hB2 : 120 * Real.log (4 * (5 * (4 + |2 * ρ.im|) * Real.sqrt ((χ ^ 2).conductor : ℝ)
          * (1 + Real.log ((χ ^ 2).conductor : ℝ)))) ≤ 720 * Lval := by
      have := log_four_M0_le (f := (χ ^ 2).conductor) (q := q) (t := 2 * ρ.im) (γ := ρ.im)
        hf22 hf2q hq2 (by rw [abs_mul, show |(2 : ℝ)| = 2 from by norm_num])
      rw [← hLdef] at this; linarith [this]
    have hlogq : Real.log (q : ℝ) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by linarith)
      linarith only [hσ1, hddL, hQ4,
          mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
    have hrel1 : (4 : ℝ) / (σ - ρ.re) = 4 * (1 / (σ - ρ.re)) := by ring
    have hrel2 : (3 : ℝ) / (σ - 1) = 3 * (1 / (σ - 1)) := by ring
    have hchain : 4 / (σ - ρ.re) ≤ 3 / (σ - 1) + 3604 * Lval := by
      rw [hrel1, hrel2]
      linarith [h341, hA0, hA1, hA2full, hB1, hB2, hlogq, hL1]
    have hCdd : (3604 : ℝ) * dd = 1 / 2 := by rw [hdddef]; norm_num
    have hchain' : 4 / (dd / Lval + (1 - ρ.re)) ≤ 3 / (dd / Lval) + 3604 * Lval := by
      have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
      have e2 : σ - 1 = dd / Lval := by rw [hσdef]; ring
      rw [e1, e2] at hchain; exact hchain
    have hfinal := zero_free_extraction hLpos hddpos hCdd hβ1 hchain'
    have heq : (1 / 50456 : ℝ) / Lval = dd / (7 * Lval) := by rw [hdddef]; field_simp; ring
    rw [heq]; linarith [hfinal]
theorem zero_free_region_primitive :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
  ⟨1 / 50456, by norm_num, zero_free_region_primitive_at⟩
theorem zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.primitiveCharacter ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_primitive
  refine ⟨c₀, hc₀pos, ?_⟩
  intro q hNe χ hsq ρ hzero hre
  have hχ1 : χ ≠ 1 := fun h => hsq (by rw [h, primitiveCharacter_one, one_pow])
  have hρre_pos : 0 < ρ.re := by linarith
  have hzero1 : LFunction χ.primitiveCharacter ρ = 0 :=
    (LFunction_eq_zero_iff_primitive χ hρre_pos (Or.inl hχ1)).mp hzero
  have hf1 : χ.primitiveCharacter.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hbound := hc₀ χ.conductor χ.primitiveCharacter hf1 hsq hzero1 hre
  have hf1q : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level χ)
  have hf1_2 : 2 ≤ χ.conductor := by
    have hχ1ne1 : χ.primitiveCharacter ≠ 1 := fun h => hsq (by rw [h, one_pow])
    have hfeq : χ.primitiveCharacter.conductor = χ.conductor := hf1
    have hne1 : χ.primitiveCharacter.conductor ≠ 1 :=
      fun h => hχ1ne1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hfeq] at hne1
    have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    omega
  set Lf : ℝ := Real.log ((χ.conductor : ℝ) * (|ρ.im| + 2)) with hLfdef
  set Lq : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLqdef
  have hf1_2R : (2 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hf1_2
  have hcondR : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast hf1q
  have hLf_pos : 0 < Lf := by
    rw [hLfdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1_2R]
  have hLq_pos : 0 < Lq := by
    rw [hLqdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1_2R, hcondR]
  have hLfq : Lf ≤ Lq := by
    rw [hLfdef, hLqdef]
    apply Real.log_le_log (by nlinarith [abs_nonneg ρ.im, hf1_2R])
    exact mul_le_mul_of_nonneg_right hcondR (by positivity)
  have hmono : c₀ / Lq ≤ c₀ / Lf := by
    rw [div_le_div_iff₀ hLq_pos hLf_pos]
    exact mul_le_mul_of_nonneg_left hLfq hc₀pos.le
  linarith [hbound, hmono]
end Salt.SW
end
section
namespace Salt.Tactic
theorem exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]
theorem le_exp_nat_of_le_pow (n : ℕ) {c : ℝ} (h : c ≤ (2.7182818283 : ℝ) ^ n) :
    c ≤ Real.exp (n : ℝ) := by
  rw [exp_nat_eq_pow]
  exact le_trans h (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)
theorem lt_exp_nat_of_lt_pow (n : ℕ) {c : ℝ} (h : c < (2.7182818283 : ℝ) ^ n) :
    c < Real.exp (n : ℝ) :=
  lt_of_lt_of_le h (le_exp_nat_of_le_pow n le_rfl)
theorem exp_nat_le_of_pow_le (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n ≤ c) :
    Real.exp (n : ℝ) ≤ c := by
  rw [exp_nat_eq_pow]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) h
theorem exp_nat_lt_of_pow_lt (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n < c) :
    Real.exp (n : ℝ) < c :=
  lt_of_le_of_lt (exp_nat_le_of_pow_le n le_rfl) h
theorem log_le_nat_of_le_pow (k : ℕ) {d : ℝ} (hd : 0 < d) (h : d ≤ (2.7182818283 : ℝ) ^ k) :
    Real.log d ≤ (k : ℝ) :=
  (Real.log_le_iff_le_exp hd).mpr (le_exp_nat_of_le_pow k h)
theorem nat_le_log_of_pow_le (k : ℕ) {d : ℝ} (hd : 0 < d) (h : (2.7182818286 : ℝ) ^ k ≤ d) :
    (k : ℝ) ≤ Real.log d :=
  (Real.le_log_iff_exp_le hd).mpr (exp_nat_le_of_pow_le k h)
end Salt.Tactic
end
section
namespace Salt.SW
open Complex Metric DirichletCharacter ArithmeticFunction Filter Set
open scoped Topology
private lemma landau_extraction {Lq x₁ x₂ : ℝ} (hL : 2 ≤ Lq)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₁4 : x₁ ≤ (4 / 5000) / Lq) (hx₂4 : x₂ ≤ (4 / 5000) / Lq)
    (hchain : 1 / x₁ + 1 / x₂ ≤ Lq / (3 / 5000) + 1 + 720 * Lq) : False := by
  have hLpos : (0 : ℝ) < Lq := by linarith
  have h₁ : 1250 * Lq ≤ 1 / x₁ := by
    rw [le_div_iff₀ hx₁]
    have h4 : x₁ * Lq ≤ 4 / 5000 := (le_div_iff₀ hLpos).mp hx₁4
    nlinarith [h4]
  have h₂ : 1250 * Lq ≤ 1 / x₂ := by
    rw [le_div_iff₀ hx₂]
    have h4 : x₂ * Lq ≤ 4 / 5000 := (le_div_iff₀ hLpos).mp hx₂4
    nlinarith [h4]
  have hval : Lq / (3 / 5000) = (5000 / 3) * Lq := by ring
  rw [hval] at hchain
  linarith [hchain, h₁, h₂]
lemma term_vonMangoldt_eq (σ : ℝ) (n : ℕ) :
    LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n
      = ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
lemma landau_neg_logDeriv_re_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    -(1 / (σ - 1) + 1) ≤ (-logDeriv (LFunction χ) (σ : ℂ)).re := by
  have hσC : (1 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact h1
  have hbridge : -logDeriv (LFunction χ) (σ : ℂ) = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) :=
    (neg_logDeriv_LSeries_eq χ hσC).symm.trans (neg_logDeriv_LSeries_eq_LSeries_twist χ hσC)
  rw [hbridge]
  have hSχ : Summable (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσC
  have hSΛ : Summable (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσC
  have hterm : ∀ n : ℕ, -(LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re
      ≤ (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · set a : ℝ := vonMangoldt n / (n : ℝ) ^ σ with ha
      have ha0 : 0 ≤ a :=
        div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
      have hΛval : LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n = (a : ℂ) := term_vonMangoldt_eq σ n
      have hΛre : (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re = a := by
        rw [hΛval, Complex.ofReal_re]
      have hnorm : ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n‖ ≤ a := by
        have hfac : ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n‖
            = ‖χ (n : ZMod q)‖ * ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := by
          rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply,
            mul_div_assoc, norm_mul]
        rw [hfac, hΛval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
        have := DirichletCharacter.norm_le_one χ (n : ZMod q)
        nlinarith [ha0]
      have hre := Complex.abs_re_le_norm (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n)
      rw [hΛre]
      have := abs_le.mp (le_trans hre hnorm)
      linarith [this.1]
  have hre₁ : (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := Complex.re_tsum hSχ
  have hre₀ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re
      = ∑' n, (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re := Complex.re_tsum hSΛ
  have hs₁ := (Complex.hasSum_re hSχ.hasSum).summable
  have hs₀ := (Complex.hasSum_re hSΛ.hasSum).summable
  have hcmp : -(LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re ≤ (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re := by
    rw [hre₀, hre₁, ← tsum_neg]
    exact hs₀.neg.tsum_le_tsum hterm hs₁
  have hζ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC]
    exact neg_logDeriv_zeta_le h1 h2
  linarith [hcmp, hζ]
lemma analyticOrderAt_eq_of_factorization {f h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    {Z : Finset ℂ} {m : ℂ → ℕ}
    (hana_h : AnalyticOnNhd ℂ h (ball c r))
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn f (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρZ : ρ ∈ Z) (hρball : ρ ∈ ball c r) :
    analyticOrderAt f ρ = (m ρ : ℕ∞) := by
  classical
  set g : ℂ → ℂ := fun z => (∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) * h z with hg
  have hprod_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) (ball c r) :=
    Finset.analyticOnNhd_fun_prod (Z.erase ρ) (fun ρ' _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hg_ana : AnalyticAt ℂ g ρ := (hprod_ana ρ hρball).mul (hana_h ρ hρball)
  have hg_ne : g ρ ≠ 0 := by
    have hgρ : g ρ = (∏ ρ' ∈ Z.erase ρ, (ρ - ρ') ^ (m ρ')) * h ρ := rfl
    rw [hgρ]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => ?_) (hne_h ρ hρball)
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm)
  have hev : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m ρ) • g z := by
    filter_upwards [isOpen_ball.mem_nhds hρball] with z hz
    have hval : f z = (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z := hEqOn hz
    have hgz : g z = (∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) * h z := rfl
    rw [hval, smul_eq_mul, hgz, ← Finset.mul_prod_erase Z _ hρZ]
    ring
  have hrhs_ana : AnalyticAt ℂ (fun z => (z - ρ) ^ (m ρ) • g z) ρ := by
    simp only [smul_eq_mul]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul hg_ana
  have hf_ana : AnalyticAt ℂ f ρ := hrhs_ana.congr hev.symm
  exact hf_ana.analyticOrderAt_eq_natCast.mpr ⟨g, hg_ana, hg_ne, hev⟩
theorem landau_one_exceptional_at {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    {β₁ β₂ : ℝ} (hz₁ : LFunction χ β₁ = 0) (hz₂ : LFunction χ β₂ = 0)
    (hw₁ : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁)
    (hw₂ : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₂) :
    β₁ = β₂ ∧ analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 := by
  have hq2 : 2 ≤ q := by
    have hcond : χ.conductor = q := hχ
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lq : ℝ := Real.log (4 * (q : ℝ)) with hLdef
  have hL2 : (2 : ℝ) ≤ Lq := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      exact_mod_cast Salt.Tactic.exp_nat_le_of_pow_le 2 (c := 8) (by norm_num)
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (4 * (q : ℝ)) :=
          Real.log_le_log (Real.exp_pos 2) (by linarith [hexp2, hqR])
  have hLpos : (0 : ℝ) < Lq := by linarith
  have hwin : (1 / 5000 : ℝ) / Lq ≤ 1 / 10000 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hβ₁1 : β₁ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
      (by rw [Complex.ofReal_re]; linarith) hz₁
  have hβ₂1 : β₂ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
      (by rw [Complex.ofReal_re]; linarith) hz₂
  have hβ₁gt : (1 / 2 : ℝ) < β₁ := by linarith [hw₁, hwin]
  have hβ₂gt : (1 / 2 : ℝ) < β₂ := by linarith [hw₂, hwin]
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hq2 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero]
    at hZmem hana_h hne_h hEqOn hnum
  set σ : ℝ := 1 + (3 / 5000) / Lq with hσdef
  have hσgap : (0 : ℝ) < (3 / 5000) / Lq := by positivity
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσlt : σ < 2 := by
    have h3 : (3 / 5000 : ℝ) / Lq ≤ 3 / 10000 := by rw [div_le_iff₀ hLpos]; linarith
    rw [hσdef]; linarith
  have hσre : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
  have hLs : LFunction χ (σ : ℂ) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hσre]; linarith)
  have hsc : ‖(σ : ℂ) - 2‖ ≤ 23 / 20 := by
    have he : ((σ : ℂ) - 2) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hre := neg_re_logDeriv_le (hnum (σ : ℂ) hsc hLs)
  have hlow := landau_neg_logDeriv_re_lower χ hσ1 hσlt.le
  have hM : 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
      ≤ 720 * Lq := by
    have h6 := log_four_M0_le (f := q) (q := q) (t := 0) (γ := 0) hq2 le_rfl hq2 (by simp)
    simp only [abs_zero, add_zero, zero_add] at h6
    have hmono : Real.log ((q : ℝ) * 2) ≤ Lq := by
      rw [hLdef]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith [h6, hmono]
  have hSum : (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
      ≤ 1 / (σ - 1) + 1 + 720 * Lq := by
    have hstep : (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
        ≤ 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          + (1 / (σ - 1) + 1) := by linarith [hre, hlow]
    calc (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
        ≤ 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          + (1 / (σ - 1) + 1) := hstep
      _ ≤ 720 * Lq + (1 / (σ - 1) + 1) := add_le_add hM le_rfl
      _ = 1 / (σ - 1) + 1 + 720 * Lq := by ring
  have hpos : ∀ ρ' ∈ Z, 0 < ((σ : ℂ) - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction χ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re, hσre]; linarith
  have hball : ∀ {β : ℝ}, 1 / 2 < β → β < 1 → (β : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
    intro β hβgt hβlt
    rw [mem_ball, dist_eq_norm]
    have he : ((β : ℂ) - 2) = ((β - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨hβ₁Z, hm₁⟩ := mem_zeros_of_factorization hne_h hEqOn (hball hβ₁gt hβ₁1) hz₁
  obtain ⟨hβ₂Z, hm₂⟩ := mem_zeros_of_factorization hne_h hEqOn (hball hβ₂gt hβ₂1) hz₂
  have hterm_re : ∀ β : ℝ, (1 / ((σ : ℂ) - (β : ℂ))).re = 1 / (σ - β) := by
    intro β
    have he : ((σ : ℂ) - (β : ℂ)) = ((σ - β : ℝ) : ℂ) := by push_cast; ring
    rw [he, show (1 : ℂ) / ((σ - β : ℝ) : ℂ) = (((1 / (σ - β)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hx₁pos : (0 : ℝ) < σ - β₁ := by linarith
  have hx₂pos : (0 : ℝ) < σ - β₂ := by linarith
  have hgapsum : (3 / 5000 : ℝ) / Lq + (1 / 5000) / Lq = (4 / 5000) / Lq := by
    rw [← add_div]; norm_num
  have hx₁4 : σ - β₁ ≤ (4 / 5000) / Lq := by rw [hσdef]; linarith [hw₁, hgapsum]
  have hx₂4 : σ - β₂ ≤ (4 / 5000) / Lq := by rw [hσdef]; linarith [hw₂, hgapsum]
  have hσ1val : 1 / (σ - 1) = Lq / (3 / 5000) := by
    rw [show σ - 1 = (3 / 5000) / Lq by rw [hσdef]; ring, one_div_div]
  have hβeq : β₁ = β₂ := by
    by_contra hne
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun hc => hne (by exact_mod_cast hc)
    have hsub : ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hβ₁Z
      · rw [Finset.mem_singleton.mp hx]; exact hβ₂Z
    have hpairsum : ∑ ρ' ∈ ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ),
          (m ρ' : ℝ) * (1 / ((σ : ℂ) - ρ')).re
        = (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re
          + (m (β₂ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₂ : ℂ))).re :=
      Finset.sum_pair hneC
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ρ' hρ' _ => term_re_nonneg m hpos ρ' hρ')
    have h₁ : 1 / (σ - β₁) ≤ (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re := by
      rw [hterm_re]
      have hm : (1 : ℝ) ≤ (m (β₁ : ℂ) : ℝ) := by exact_mod_cast hm₁
      nlinarith [one_div_pos.mpr hx₁pos]
    have h₂ : 1 / (σ - β₂) ≤ (m (β₂ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₂ : ℂ))).re := by
      rw [hterm_re]
      have hm : (1 : ℝ) ≤ (m (β₂ : ℂ) : ℝ) := by exact_mod_cast hm₂
      nlinarith [one_div_pos.mpr hx₂pos]
    exact landau_extraction hL2 hx₁pos hx₂pos hx₁4 hx₂4
      (by rw [← hσ1val]; linarith [hpairsum, hmono, hSum, h₁, h₂])
  have hm1 : m (β₁ : ℂ) = 1 := by
    by_contra hnem
    have hm2 : 2 ≤ m (β₁ : ℂ) := by omega
    have hone : 1 / (σ - β₁) + 1 / (σ - β₁)
        ≤ (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re := by
      rw [hterm_re]
      have hm : (2 : ℝ) ≤ (m (β₁ : ℂ) : ℝ) := by exact_mod_cast hm2
      nlinarith [one_div_pos.mpr hx₁pos]
    have hsingle := Finset.single_le_sum (term_re_nonneg m hpos) hβ₁Z
    exact landau_extraction hL2 hx₁pos hx₁pos hx₁4 hx₁4
      (by rw [← hσ1val]; linarith [hone, hsingle, hSum])
  have horder : analyticOrderAt (LFunction χ) (β₁ : ℂ) = (m (β₁ : ℂ) : ℕ∞) :=
    analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hβ₁Z (hball hβ₁gt hβ₁1)
  refine ⟨hβeq, ?_⟩
  rw [horder, hm1, Nat.cast_one]
theorem landau_one_exceptional :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β₁ β₂ : ℝ}, LFunction χ β₁ = 0 → LFunction χ β₂ = 0 →
        1 - c₁ / Real.log (4 * q) ≤ β₁ → 1 - c₁ / Real.log (4 * q) ≤ β₂ → β₁ = β₂ := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  intro q hNe χ hχ _hsq hχ1 β₁ β₂ hz₁ hz₂ hw₁ hw₂
  exact (landau_one_exceptional_at hχ hχ1 hz₁ hz₂ hw₁ hw₂).1
theorem landau_one_exceptional_simple :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ β = 0 → 1 - c₁ / Real.log (4 * q) ≤ β →
        analyticOrderAt (LFunction χ) (β : ℂ) = 1 := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  intro q hNe χ hχ _hsq hχ1 β hz hw
  exact (landau_one_exceptional_at hχ hχ1 hz hz hw hw).2
end Salt.SW
end
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
noncomputable def Zc : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma Zc_one : Zc 1 = 1 := Function.update_self 1 1 _
lemma Zc_eq_of_ne {s : ℂ} (hs : s ≠ 1) : Zc s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
lemma Zc_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Zc s := by
  have hprod : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
  have hloc : Zc =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact Zc_eq_of_ne (by simpa using hz)
  exact hprod.congr_of_eventuallyEq hloc
lemma Zc_continuousAt_one : ContinuousAt Zc 1 := by
  rw [← continuousWithinAt_compl_self]
  have hEq : (fun s => (s - 1) * riemannZeta s) =ᶠ[𝓝[≠] 1] Zc := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Zc_eq_of_ne hz).symm
  have : Tendsto Zc (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one.congr' hEq
  simpa [ContinuousWithinAt, Zc_one] using this
lemma Zc_analyticAt_one : AnalyticAt ℂ Zc 1 := by
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ Zc_continuousAt_one
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Zc_differentiableAt_of_ne hz
lemma Zc_differentiable : Differentiable ℂ Zc := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact Zc_analyticAt_one.differentiableAt
  · exact Zc_differentiableAt_of_ne hs
lemma logDeriv_zeta_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv Zc s - 1 / (s - 1) := by
  have hs1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hloc : Zc =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz'
    exact Zc_eq_of_ne (by simpa using hz')
  have hlogZc : logDeriv Zc s = logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hd2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hmul : logDeriv (fun z => (z - 1) * riemannZeta z) s
      = logDeriv (fun z : ℂ => z - 1) s + logDeriv riemannZeta s :=
    logDeriv_mul s hs1 hz hd1 hd2
  have hlin : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const]; simp
  rw [hlogZc, hmul, hlin]; ring
lemma neg_logDeriv_zeta_split {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s).re = (1 / (s - 1)).re + (-logDeriv Zc s).re := by
  rw [logDeriv_zeta_eq hs hz,
    show -(logDeriv Zc s - 1 / (s - 1)) = 1 / (s - 1) - logDeriv Zc s by ring,
    Complex.sub_re, Complex.neg_re]; ring
lemma zeta_norm_ge {s : ℂ} (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖riemannZeta s‖ := by
  have h := LFunction_center_lower (q := 1) (1 : DirichletCharacter ℂ 1) hs
  simpa only [LFunction_modOne_eq] using h
lemma Zc_center_lower (t₀ : ℝ) : (1 : ℝ) / 4 ≤ ‖Zc (2 + (t₀ : ℂ) * I)‖ := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hcne : c ≠ 1 := fun h => by rw [h, Complex.one_re] at hcre; norm_num at hcre
  have hZcc : Zc c = (c - 1) * riemannZeta c := Zc_eq_of_ne hcne
  have hz : (1 : ℝ) / 4 ≤ ‖riemannZeta c‖ := zeta_norm_ge (le_of_eq hcre.symm)
  have hc1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have h := Complex.abs_re_le_norm (c - 1)
    have hre : (c - 1).re = 1 := by rw [Complex.sub_re, hcre, Complex.one_re]; norm_num
    rw [hre] at h; simpa using h
  rw [hZcc, norm_mul]
  calc (1 : ℝ) / 4 = 1 * (1 / 4) := by ring
    _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := mul_le_mul hc1 hz (by norm_num) (by linarith [hc1])
theorem entire_zero_count_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ}
    (hFc : (1 : ℝ) / 4 ≤ ‖F c‖) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hbnd : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) :
    ((∑ᶠ u, divisor F (closedBall c r) u : ℤ) : ℝ) ≤ Real.log (4 * M) / Real.log (R / r) := by
  have hRpos : 0 < R := hr.trans hrR
  have habsr : |r| = r := abs_of_pos hr
  have habsR : |R| = R := abs_of_pos hRpos
  have hcnorm : (0 : ℝ) < ‖F c‖ := by linarith
  have hcne : F c ≠ 0 := by intro h; rw [h, norm_zero] at hcnorm; exact lt_irrefl 0 hcnorm
  have hana : AnalyticOnNhd ℂ F (closedBall c |R|) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hana.sum_divisor_le (by rw [habsr]; exact hr) (by rw [habsr, habsR]; exact hrR)
    hM hcne (by rw [habsR]; exact hbnd)
  rw [habsr] at hjensen
  refine le_trans hjensen ?_
  have hRr : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos hRr
  have hMpos : (0 : ℝ) < M := by linarith
  have hle1 : M / ‖F c‖ ≤ 4 * M := by rw [div_le_iff₀ hcnorm]; nlinarith only [hFc, hM]
  have hlog : Real.log (M / ‖F c‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos hMpos hcnorm) hle1
  rw [div_le_div_iff_of_pos_right hlogpos]
  exact hlog
theorem entire_norm_logDeriv_sub_sum' {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {M₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hFc : (1 : ℝ) / 4 ≤ ‖F c‖)
    (hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖F z‖ ≤ M₀)
    (hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖F z‖ ≤ M₀) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball c (3 / 2) ∧ F ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball c (3 / 2)) ∧
      (∀ z ∈ ball c (3 / 2), h z ≠ 0) ∧
      Set.EqOn F (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)) ∧
      (∀ s ∈ ball c (3 / 2), F s ≠ 0 →
        logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      (∀ s, ‖s - c‖ ≤ 23 / 20 → F s ≠ 0 →
        ‖logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀)) := by
  classical
  have hFc0 : F c ≠ 0 := by intro h0; rw [h0, norm_zero] at hFc; linarith
  set U : Set ℂ := ball c (8 / 5) with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c (8 / 5)).isPreconnected
  have hcU : c ∈ U := mem_ball_self (by norm_num)
  have hana_univ : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ F U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt F (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), F z = 0 := htop.frequently
    have hz : Set.EqOn F 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hFc0 (hz hcU)
  have h₃f : (divisor F U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g₈, hg₈_ana, hg₈_ne, hg₈_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Z₈ : Finset ℂ := h₃f.toFinset with hZ₈
  set m₈ : ℂ → ℕ := fun ρ => ((divisor F U) ρ).toNat with hm₈
  have hdivnn : ∀ u, 0 ≤ (divisor F U) u := hana.divisor_nonneg
  set P₈ : ℂ → ℂ := fun z => ∏ ρ ∈ Z₈, (z - ρ) ^ (m₈ ρ) with hP₈
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor F U u) : ℂ → ℂ)) ⊆ ↑Z₈ := by
    intro u hu
    simp only [hZ₈, Finite.coe_toFinset, Function.mem_support]
    intro hd0; apply hu; simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor F U u) : ℂ → ℂ)) = P₈ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z; rw [hP₈]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl; intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : F =ᶠ[codiscreteWithin U] (fun z => P₈ z * g₈ z) := by
    filter_upwards [hg₈_eq] with z hz
    rw [hz, hfun]; simp [Pi.smul_apply', smul_eq_mul]
  have hP₈_ana : AnalyticOnNhd ℂ P₈ U := by
    rw [hP₈]
    exact Finset.analyticOnNhd_fun_prod Z₈ (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hP₈g_ana : AnalyticOnNhd ℂ (fun z => P₈ z * g₈ z) U := hP₈_ana.mul hg₈_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, F z = P₈ z * g₈ z := by
    have h1 : ({z | F z = P₈ z * g₈ z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn₈ : Set.EqOn F (fun z => P₈ z * g₈ z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hP₈g_ana hpre hcU hev.frequently
  have hg₈_ne' : ∀ z ∈ U, g₈ z ≠ 0 := fun z hz => hg₈_ne ⟨z, hz⟩
  have hmemZ₈ : ∀ ρ ∈ Z₈, ρ ∈ U ∧ F ρ = 0 := by
    intro ρ hρ
    have hρsupp : (divisor F U) ρ ≠ 0 := by
      rw [hZ₈, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]; simp
  set Z' : Finset ℂ := Z₈.filter (fun ρ => ρ ∈ ball c (3 / 2)) with hZ'
  set Zout : Finset ℂ := Z₈.filter (fun ρ => ρ ∉ ball c (3 / 2)) with hZout
  set Pout : ℂ → ℂ := fun z => ∏ ρ ∈ Zout, (z - ρ) ^ (m₈ ρ) with hPout
  set h' : ℂ → ℂ := fun z => g₈ z * Pout z with hh'
  have hZ'mem : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hZ'sub : ∀ ρ ∈ Z', ρ ∈ Z₈ := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hZoutmem : ∀ ρ ∈ Zout, ρ ∉ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hball32_U : ball c (3 / 2) ⊆ U := by rw [hU]; exact ball_subset_ball (by norm_num)
  have hcb32_U : closedBall c (3 / 2) ⊆ U := by rw [hU]; exact closedBall_subset_ball (by norm_num)
  have inv_memb : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) ∧ F ρ = 0 :=
    fun ρ hρ => ⟨hZ'mem ρ hρ, (hmemZ₈ ρ (hZ'sub ρ hρ)).2⟩
  have hPout_ana : AnalyticOnNhd ℂ Pout U := by
    rw [hPout]
    exact Finset.analyticOnNhd_fun_prod Zout (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh'_ana_U : AnalyticOnNhd ℂ h' U := by rw [hh']; exact hg₈_ana.mul hPout_ana
  have inv_ana : AnalyticOnNhd ℂ h' (ball c (3 / 2)) := hh'_ana_U.mono hball32_U
  have hPout_ne : ∀ z ∈ ball c (3 / 2), Pout z ≠ 0 := by
    intro z hz
    rw [hPout]; apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ; apply pow_ne_zero; rw [sub_ne_zero]
    intro heq; exact (hZoutmem ρ hρ) (heq ▸ hz)
  have inv_ne : ∀ z ∈ ball c (3 / 2), h' z ≠ 0 := by
    intro z hz; rw [hh']; exact mul_ne_zero (hg₈_ne' z (hball32_U hz)) (hPout_ne z hz)
  have hP'_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) U :=
    Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hsplit_prod : ∀ z : ℂ, P₈ z = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z := by
    intro z
    rw [hP₈, hPout, hZ', hZout]
    exact (Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2))
      (fun ρ => (z - ρ) ^ (m₈ ρ))).symm
  have inv_eqon : Set.EqOn F (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) (ball c (3 / 2)) := by
    intro z hz
    have hEz : F z = P₈ z * g₈ z := hEqOn₈ (hball32_U hz)
    rw [hEz, hsplit_prod z]
    change (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z * g₈ z
      = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * (g₈ z * Pout z)
    ring
  have inv_ident : ∀ s ∈ ball c (3 / 2), F s ≠ 0 →
      logDeriv F s - ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) = logDeriv h' s := by
    intro s hsU hsne
    have hsρ : ∀ ρ ∈ Z', s ≠ ρ := by
      intro ρ hρ hsρ; exact hsne (hsρ ▸ (hmemZ₈ ρ (hZ'sub ρ hρ)).2)
    have hP's : (∏ ρ ∈ Z', (s - ρ) ^ (m₈ ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
    have hh's : h' s ≠ 0 := inv_ne s hsU
    have hlocal : F =ᶠ[𝓝 s] (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) := by
      filter_upwards [(isOpen_ball (x := c) (ε := 3 / 2)).mem_nhds hsU] with z hz
      exact inv_eqon hz
    have hlogL : logDeriv F s
        = logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s := by
      rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
    have hlogmul : logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s
        = logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s + logDeriv h' s :=
      logDeriv_mul s hP's hh's ((hP'_ana s (hball32_U hsU)).differentiableAt)
        ((hh'_ana_U s (hball32_U hsU)).differentiableAt)
    have hlogP' : logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s
        = ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) := logDeriv_prod_pow Z' m₈ hsρ
    rw [hlogL, hlogmul, hlogP']; ring
  have hana32 : AnalyticOnNhd ℂ F (ball c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ F (closedBall c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z', (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
    intro ρ hρ
    rw [hana.meromorphicOn.divisor_apply (hball32_U (hZ'mem ρ hρ)),
        hana32.meromorphicOn.divisor_apply (hZ'mem ρ hρ)]
  have hsupp32 : (Function.support (fun u => divisor F (ball c (3 / 2)) u)) ⊆ ↑Z' := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρ32 : ρ ∈ ball c (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hloc' : (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
      rw [hana.meromorphicOn.divisor_apply (hball32_U hρ32),
          hana32.meromorphicOn.divisor_apply hρ32]
    have hUne : (divisor F U) ρ ≠ 0 := by rw [hloc']; exact hρ
    have hρZ₈ : ρ ∈ Z₈ := by rw [hZ₈, Finite.mem_toFinset, Function.mem_support]; exact hUne
    rw [hZ', Finset.coe_filter]; exact ⟨hρZ₈, hρ32⟩
  have hcount : (∑ ρ ∈ Z', (m₈ ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z', (m₈ ρ : ℤ)) = ∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ
      have hcast : ((m₈ ρ : ℤ)) = divisor F U ρ := Int.toNat_of_nonneg (hdivnn ρ)
      rw [hcast, hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ)
        = ∑ᶠ u, divisor F (ball c (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp32).symm
    have hdle : ∀ u : ℂ, divisor F (ball c (3 / 2)) u ≤ divisor F (closedBall c (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c (3 / 2)
      · exact le_of_eq (by rw [hana32.divisor_apply hu,
          hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball : (Function.support (fun u => divisor F (ball c (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb : (Function.support (fun u => divisor F (closedBall c (3 / 2)) u)).Finite :=
      (divisor F (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor F (ball c (3 / 2)) u
        ≤ ∑ᶠ u, divisor F (closedBall c (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hcountJ := entire_zero_count_le hF hFc (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀ hsphere74
    calc ∑ ρ ∈ Z', (m₈ ρ : ℝ)
        = ((∑ ρ ∈ Z', (m₈ ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor F (ball c (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor F (closedBall c (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hsup : ∀ z ∈ ball c (3 / 2),
      ‖h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)‖ ≤ M₀ := by
    set G : ℂ → ℂ := fun z => h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ) with hG
    have hrefl_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) U := by
      intro ρ
      have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) U := analyticOnNhd_const
      have hnum : AnalyticOnNhd ℂ
          (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) U :=
        analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      exact hnum.div hden (fun z _ => by norm_num)
    have hrefprod_ana :
        AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)) U :=
      Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => (hrefl_ana ρ).pow _)
    have hG_ana : AnalyticOnNhd ℂ G U := by rw [hG]; exact hh'_ana_U.mul hrefprod_ana
    have hdcc : DiffContOnCl ℂ G (ball c (3 / 2)) :=
      hG_ana.differentiableOn.diffContOnCl_ball hcb32_U
    have hbdry : ∀ w ∈ frontier (ball c (3 / 2)), ‖G w‖ ≤ M₀ := by
      intro w hw
      rw [frontier_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hwU : w ∈ U := by rw [hU, mem_ball, dist_eq_norm, hw]; norm_num
      have hEw : F w = P₈ w * g₈ w := hEqOn₈ hwU
      have hnorm_refl : ‖∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖
          = ∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _
        rw [norm_pow, norm_reflectedFactor_eq_on_sphere c ρ hw]
      have hnorm_Pout : ‖Pout w‖ = ∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Zout, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hnorm_P₈ : ‖P₈ w‖ = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Z₈, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hsplit_norm : (∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ)) * (∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ))
          = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [hZ', hZout]
        exact Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2)) _
      have hkey_norm : ‖Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖ = ‖P₈ w‖ := by
        rw [norm_mul, hnorm_Pout, hnorm_refl, hnorm_P₈, ← hsplit_norm]; ring
      have hGnorm : ‖G w‖ = ‖F w‖ := by
        have hGw : G w = g₈ w * (Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) := by
          change h' w * (∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) = _
          rw [show h' w = g₈ w * Pout w from rfl]; ring
        rw [hGw, norm_mul, hkey_norm, mul_comm, ← norm_mul, ← hEw]
      have hLw_bound : ‖F w‖ ≤ M₀ := hsphere32 w (by rw [mem_sphere, dist_eq_norm]; exact hw)
      calc ‖G w‖ = ‖F w‖ := hGnorm
        _ ≤ M₀ := hLw_bound
    intro z hz
    have hzcl : z ∈ closure (ball c (3 / 2)) := by
      rw [closure_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0)]; exact ball_subset_closedBall hz
    exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc hbdry hzcl
  refine ⟨Z', m₈, h', inv_memb, inv_ana, inv_ne, inv_eqon, inv_ident, ?_⟩
  intro s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀ hFc (fun ρ hρ => (inv_memb ρ hρ).1) hcount
    inv_ana inv_ne inv_eqon inv_ident hsup hs hLs
section ZcGrowth
open MeasureTheory intervalIntegral
noncomputable def dTerm (s : ℂ) (m : ℕ) : ℂ :=
  ∫ u in (m : ℝ)..((m : ℝ) + 1), ((m : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
lemma cpow_diff_pt (s : ℂ) (hσ : 0 < s.re) {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu1 : (m : ℝ) ≤ u) (hu2 : u ≤ (m : ℝ) + 1) :
    ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : s ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
  have hsne : (-s) ≠ 0 := neg_ne_zero.mpr hs0
  set φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hφ
  have hderiv : ∀ t ∈ Set.Icc (m : ℝ) u,
      HasDerivWithinAt φ ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (m : ℝ) u) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hm0 (Set.mem_Icc.mp ht).1
    exact (hasDerivAt_ofReal_cpow_const htpos.ne' hsne).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (m : ℝ) u,
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hm0 (Set.mem_Icc.mp ht).1
    have hmt : (m : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hm0 hmt (by linarith)
  have hmvt := (convex_Icc (m : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1)
  have e2 : φ (m : ℝ) = (m : ℂ) ^ (-s) := by
    change (((m : ℝ) : ℝ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s); rw [Complex.ofReal_natCast]
  have e1 : φ u = (u : ℂ) ^ (-s) := rfl
  rw [e1, e2] at hmvt
  rw [norm_sub_rev]
  have hum : ‖u - (m : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  calc ‖(u : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) * ‖u - (m : ℝ)‖ := hmvt
    _ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) * 1 := by
        apply mul_le_mul_of_nonneg_left hum; positivity
    _ = ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by ring
lemma dTerm_norm_le (s : ℂ) (hσ : 0 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖dTerm s m‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
  rw [dTerm]
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hC : ∀ u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1),
      ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
    intro u hu
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    exact cpow_diff_pt s hσ hm hu.1.le hu.2
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, abs_one, mul_one] at hb
  exact hb
lemma dser_shift_le (s : ℂ) (hσ : 0 < s.re) :
    ∑' (n : ℕ), ((n : ℝ) + 1) ^ (-(s.re + 1)) ≤ 1 + 1 / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  have hsummable : Summable (fun i : ℕ => (i : ℝ) ^ (-(s.re + 1))) :=
    Real.summable_nat_rpow.mpr hexp
  have hshift := hsummable.sum_add_tsum_nat_add 1
  have hr1 : (∑ i ∈ Finset.range 1, (i : ℝ) ^ (-(s.re + 1))) = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [hr1, zero_add] at hshift
  have hcong : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)))
      = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
    apply tsum_congr; intro n; congr 1; push_cast; ring
  rw [hcong, hshift]
  exact dser_tsum_le s hσ
lemma dom_summable (s : ℂ) (hσ : 0 < s.re) :
    Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
    have hbase : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(s.re + 1) < -1))
    refine hbase.congr (fun n => ?_); push_cast; ring
  exact h1.mul_left _
lemma dTerm_norm_le' (s : ℂ) (hσ : 0 < s.re) (n : ℕ) :
    ‖dTerm s (n + 1)‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
  have := dTerm_norm_le s hσ (m := n + 1) (by omega)
  rwa [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at this
lemma dTerm_norm_summable (s : ℂ) (hσ : 0 < s.re) :
    Summable (fun n : ℕ => ‖dTerm s (n + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => dTerm_norm_le' s hσ n)
    (dom_summable s hσ)
lemma dTerm_summable_shift (s : ℂ) (hσ : 0 < s.re) : Summable (fun n : ℕ => dTerm s (n + 1)) :=
  (dTerm_norm_summable s hσ).of_norm
lemma norm_R_le (s : ℂ) (hσ : 0 < s.re) :
    ‖∑' n : ℕ, dTerm s (n + 1)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  calc ‖∑' n : ℕ, dTerm s (n + 1)‖
      ≤ ∑' n : ℕ, ‖dTerm s (n + 1)‖ := norm_tsum_le_tsum_norm (dTerm_norm_summable s hσ)
    _ ≤ ∑' n : ℕ, ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) :=
        (dTerm_norm_summable s hσ).tsum_le_tsum (fun n => dTerm_norm_le' s hσ n)
          (dom_summable s hσ)
    _ = ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := mul_le_mul_of_nonneg_left (dser_shift_le s hσ) (norm_nonneg s)
lemma cont_ucpow (y : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-y)) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Set.uIcc_of_le (by linarith)]
  intro u hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by linarith) (Set.mem_Icc.mp hu).1
  exact (continuousAt_ofReal_cpow_const u (-y) (Or.inr hu0.ne')).continuousWithinAt
lemma cont_ulog {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun u : ℝ => Complex.log (u : ℂ)) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Set.uIcc_of_le (by linarith)]
  intro u hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by linarith) (Set.mem_Icc.mp hu).1
  have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by rw [Complex.ofReal_re]; exact hu0)
  exact ((continuousAt_clog hslit).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
lemma dTerm_differentiableAt {m : ℕ} (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    DifferentiableAt ℂ (fun s => dTerm s m) x := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmc0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  set δ : ℝ := x.re / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set S : Set ℂ := Metric.ball x δ with hS
  have hSnhds : S ∈ 𝓝 x := Metric.ball_mem_nhds x hδpos
  have hReS : ∀ y ∈ S, 0 < y.re := by
    intro y hy
    rw [hS, Metric.mem_ball, Complex.dist_eq] at hy
    have h1 : |y.re - x.re| ≤ ‖y - x‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (y - x)
    have h2 : -‖y - x‖ ≤ y.re - x.re := neg_le_of_abs_le h1
    rw [hδ] at hy; linarith
  set F : ℂ → ℝ → ℂ := fun y u => (m : ℂ) ^ (-y) - (u : ℂ) ^ (-y) with hF
  set F' : ℂ → ℝ → ℂ := fun y u =>
    (m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1) - (u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)
    with hF'
  have hcontF : ∀ y : ℂ, ContinuousOn (F y) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := fun y =>
    continuousOn_const.sub (cont_ucpow y hm)
  have hcontF' : ContinuousOn (F' x) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
    refine continuousOn_const.sub (ContinuousOn.mul (ContinuousOn.mul (cont_ucpow x hm) ?_) ?_)
    · exact cont_ulog hm
    · exact continuousOn_const
  have hbound : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1) →
      ∀ y ∈ S, ‖F' y u‖ ≤ 2 * Real.log ((m : ℝ) + 1) := by
    refine ae_of_all _ (fun u hu y hy => ?_)
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hyre : 0 < y.re := hReS y hy
    have hmn : ‖(m : ℂ) ^ (-y)‖ ≤ 1 := by
      rw [norm_natCast_cpow_of_pos (by omega : 0 < m)]
      rw [Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
    have hun : ‖(u : ℂ) ^ (-y)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hlogm : ‖Complex.log (m : ℂ)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hm1)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hlogu : ‖Complex.log (u : ℂ)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log hu0 (by linarith)
    have ht1 : ‖(m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖(m : ℂ) ^ (-y)‖ * ‖Complex.log (m : ℂ)‖
          ≤ 1 * Real.log ((m : ℝ) + 1) :=
            mul_le_mul hmn hlogm (norm_nonneg _) (by norm_num)
        _ = Real.log ((m : ℝ) + 1) := by ring
    have ht2 : ‖(u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖(u : ℂ) ^ (-y)‖ * ‖Complex.log (u : ℂ)‖
          ≤ 1 * Real.log ((m : ℝ) + 1) :=
            mul_le_mul hun hlogu (norm_nonneg _) (by norm_num)
        _ = Real.log ((m : ℝ) + 1) := by ring
    calc ‖F' y u‖ ≤ ‖(m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)‖
          + ‖(u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)‖ := norm_sub_le _ _
      _ ≤ Real.log ((m : ℝ) + 1) + Real.log ((m : ℝ) + 1) := add_le_add ht1 ht2
      _ = 2 * Real.log ((m : ℝ) + 1) := by ring
  have hdiff : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1) →
      ∀ y ∈ S, HasDerivAt (fun y => F y u) (F' y u) y := by
    refine ae_of_all _ (fun u hu y hy => ?_)
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    have hu0 : (0 : ℝ) < u := by linarith
    have huc0 : (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_zero, Ne, Complex.ofReal_inj]; linarith
    have hd1 : HasDerivAt (fun y => (m : ℂ) ^ (-y))
        ((m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)) y :=
      ((hasDerivAt_id y).neg).const_cpow (Or.inl hmc0)
    have hd2 : HasDerivAt (fun y => (u : ℂ) ^ (-y))
        ((u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)) y :=
      ((hasDerivAt_id y).neg).const_cpow (Or.inl huc0)
    exact hd1.sub hd2
  have hHDA := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => 2 * Real.log ((m : ℝ) + 1)) (F := F) (F' := F') hSnhds
    (Filter.Eventually.of_forall (fun y =>
      ((hcontF y).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc))
    ((hcontF x).intervalIntegrable)
    (((hcontF' ).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    hbound (intervalIntegrable_const) hdiff).2
  exact hHDA.differentiableAt
lemma R_differentiableOn :
    DifferentiableOn ℂ (fun s => ∑' n : ℕ, dTerm s (n + 1)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ0 : 0 < s₀.re := hs₀
  set d := s₀.re / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hballsub : ∀ w ∈ Metric.ball s₀ d, d < w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    have h2 : -‖w - s₀‖ ≤ w.re - s₀.re := neg_le_of_abs_le h1
    rw [hd]; linarith
  have huniform : DifferentiableOn ℂ (fun s => ∑' n : ℕ, dTerm s (n + 1)) (Metric.ball s₀ d) := by
    apply differentiableOn_tsum_of_summable_norm
      (F := fun n w => dTerm w (n + 1))
      (u := fun n => (‖s₀‖ + d) * ((n : ℝ) + 1) ^ (-(d + 1)))
    · have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(d + 1))) := by
        have hbase : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(d + 1))) :=
          (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(d + 1) < -1))
        refine hbase.congr (fun n => ?_); push_cast; ring
      exact h1.mul_left _
    · intro n w hw
      exact (dTerm_differentiableAt (by omega)
        (lt_trans hdpos (hballsub w hw))).differentiableWithinAt
    · exact Metric.isOpen_ball
    · intro n w hw
      have hwre : d < w.re := hballsub w hw
      have hσw : 0 < w.re := lt_trans hdpos hwre
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + d := by
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
          _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + d := by linarith [hw.le]
      have hpow : ((n : ℝ) + 1) ^ (-(w.re + 1)) ≤ ((n : ℝ) + 1) ^ (-(d + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      calc ‖dTerm w (n + 1)‖
          ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-(w.re + 1)) := dTerm_norm_le' w hσw n
        _ ≤ (‖s₀‖ + d) * ((n : ℝ) + 1) ^ (-(d + 1)) := by
            apply mul_le_mul hwnorm hpow (Real.rpow_nonneg (by positivity) _)
            have : (0 : ℝ) ≤ ‖s₀‖ := norm_nonneg _; linarith
  exact (huniform.differentiableAt (Metric.ball_mem_nhds s₀ hdpos)).differentiableWithinAt
lemma intPow_ii (s : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  have hu0 : 0 < u := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hu; exact lt_of_lt_of_le ha (Set.mem_Icc.mp hu).1
    · rw [Set.uIcc_of_ge hab] at hu; exact lt_of_lt_of_le hb (Set.mem_Icc.mp hu).1
  exact (continuousAt_ofReal_cpow_const u (-s) (Or.inr hu0.ne')).continuousWithinAt
lemma dTerm_split (s : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    dTerm s m = (m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (-s) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hIc : IntervalIntegrable (fun _ : ℝ => (m : ℂ) ^ (-s)) volume (m : ℝ) ((m : ℝ) + 1) :=
    _root_.intervalIntegrable_const
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := (m : ℝ)) (b := (m : ℝ) + 1)
    (f := fun _ : ℝ => (m : ℂ) ^ (-s)) (g := fun u : ℝ => (u : ℂ) ^ (-s))
    hIc (intPow_ii s hm0 (by positivity))
  rw [dTerm, hsub, intervalIntegral.integral_const,
    show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, one_smul]
lemma intPow_ftc (s : ℂ) (hs1 : s ≠ 1) {X : ℝ} (hX : 1 ≤ X) :
    ∫ u in (1 : ℝ)..X, (u : ℂ) ^ (-s) = ((X : ℂ) ^ (1 - s) - 1) / (1 - s) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (fun h => hs1 h.symm)
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le hX] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le one_pos (Set.mem_Icc.mp hu).1
    have h := (hasDerivAt_ofReal_cpow_const hu0.ne' h1s).div_const (1 - s)
    have heq : (1 - s) * (u : ℂ) ^ (1 - s - 1) / (1 - s) = (u : ℂ) ^ (-s) := by
      rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]
    rw [heq] at h
    exact h
  have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume 1 X :=
    intPow_ii s one_pos (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Complex.ofReal_one, Complex.one_cpow]
  ring
lemma zeta_shift (s : ℂ) (hs1 : 1 < s.re) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs1; linarith
  have hsummable : Summable (fun k : ℕ => (k : ℂ) ^ (-s)) := by
    have h : Summable (fun k : ℕ => 1 / (k : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs1
    refine h.congr (fun k => ?_); rw [Complex.cpow_neg, one_div]
  have hshift := hsummable.sum_add_tsum_nat_add 1
  have hr1 : (∑ k ∈ Finset.range 1, (k : ℂ) ^ (-s)) = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  rw [hr1, zero_add] at hshift
  rw [zeta_eq_tsum_one_div_nat_cpow hs1, hshift]
  exact tsum_congr (fun k => by rw [Complex.cpow_neg, one_div])
lemma Zc_eq_series_gt (s : ℂ) (hs1 : 1 < s.re) :
    Zc s = 1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1) := by
  have hs0 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; linarith
  have hs1ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs0
  have hσ0 : 0 < s.re := by linarith
  have hsummable : Summable (fun k : ℕ => (k : ℂ) ^ (-s)) := by
    have h : Summable (fun k : ℕ => 1 / (k : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs1
    refine h.congr (fun k => ?_); rw [Complex.cpow_neg, one_div]
  have hsum_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hsummable
  have hPeq : ∀ N : ℕ, (∑ n ∈ Finset.range N, dTerm s (n + 1))
      = (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
        - ∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s) := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ => dTerm_split s (Nat.le_add_left 1 n)),
      Finset.sum_sub_distrib]
    congr 1
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (k : ℝ) + 1)
      (f := fun u : ℝ => (u : ℂ) ^ (-s)) (n := N)
      (fun k _ => by exact intPow_ii s (by positivity) (by positivity))
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hadj
    rw [← hadj]
    apply Finset.sum_congr rfl
    intro k _
    congr 1 <;> push_cast <;> ring
  have hzeta_partial : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have h := hsum_shift.hasSum.tendsto_sum_nat
    rw [zeta_shift s hs1] at h
    exact h
  have hint_lim : Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s))
      atTop (𝓝 (1 / (s - 1))) := by
    have hval : ∀ N : ℕ, (∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s))
        = (((N : ℝ) + 1 : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      intro N
      rw [intPow_ftc s hs0 (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ) + 1)]
      push_cast; ring
    have hpow0 : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℂ) ^ (1 - s))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormeq : ∀ N : ℕ, ‖(((N : ℝ) + 1 : ℂ) ^ (1 - s))‖ = ((N : ℝ) + 1) ^ (-(s.re - 1)) := by
        intro N
        rw [show ((N : ℝ) + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.sub_re, Complex.one_re,
          show (1 : ℝ) - s.re = -(s.re - 1) by ring]
      simp_rw [hnormeq]
      exact (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℂ) ^ (1 - s) - 1) / (1 - s))
        atTop (𝓝 ((0 - 1) / (1 - s))) :=
      ((hpow0.sub_const 1).div_const (1 - s))
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs0)
    have heq : ((0 : ℂ) - 1) / (1 - s) = 1 / (s - 1) := by
      rw [zero_sub, div_eq_div_iff h1s hs1ne]; ring
    rw [heq] at hlim
    exact hlim.congr (fun N => (hval N).symm)
  have hPtends1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dTerm s (n + 1)) atTop
      (𝓝 (∑' n : ℕ, dTerm s (n + 1))) := (dTerm_summable_shift s hσ0).hasSum.tendsto_sum_nat
  have hPtends2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dTerm s (n + 1)) atTop
      (𝓝 (riemannZeta s - 1 / (s - 1))) := by
    refine (hzeta_partial.sub hint_lim).congr (fun N => (hPeq N).symm)
  have hReq : ∑' n : ℕ, dTerm s (n + 1) = riemannZeta s - 1 / (s - 1) :=
    tendsto_nhds_unique hPtends1 hPtends2
  rw [hReq, Zc_eq_of_ne hs0]
  field_simp
  ring
lemma Zc_eq_series (s : ℂ) (hσ : 0 < s.re) :
    Zc s = 1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1) := by
  set G : ℂ → ℂ := fun z => 1 + (z - 1) * ∑' n : ℕ, dTerm z (n + 1) with hG
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    have hm : (0 : ℝ) < min x.re y.re := lt_min hx hy
    calc (0 : ℝ) < min x.re y.re := hm
      _ = (a + b) * min x.re y.re := by rw [hab, one_mul]
      _ = a * min x.re y.re + b * min x.re y.re := by ring
      _ ≤ a * x.re + b * y.re := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have hana_Z : AnalyticOnNhd ℂ Zc {z : ℂ | 0 < z.re} :=
    Zc_differentiable.differentiableOn.analyticOnNhd hopen
  have hana_G : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    have hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
      apply DifferentiableOn.add (differentiableOn_const 1)
      exact (differentiableOn_id.sub (differentiableOn_const 1)).mul R_differentiableOn
    exact hdiff.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Zc z = G z := by
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ), Zc z = G z := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact Zc_eq_series_gt z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_Z.eqOn_of_preconnected_of_frequently_eq hana_G hconv.isPreconnected h2 hfreq
  exact heqOn hσ
theorem Zc_growth {s : ℂ} (hs : 0 < s.re) :
    ‖Zc s‖ ≤ 1 + ‖s - 1‖ * (‖s‖ * (1 + 1 / s.re)) := by
  rw [Zc_eq_series s hs]
  calc ‖1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * ∑' n : ℕ, dTerm s (n + 1)‖ := norm_add_le _ _
    _ = 1 + ‖s - 1‖ * ‖∑' n : ℕ, dTerm s (n + 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s - 1‖ * (‖s‖ * (1 + 1 / s.re)) := by
        gcongr
        exact norm_R_le s hs
end ZcGrowth
noncomputable def M0zeta (t₀ : ℝ) : ℝ := 1 + 5 * (19 / 4 + |t₀|) * (15 / 4 + |t₀|)
lemma one_le_M0zeta (t₀ : ℝ) : 1 ≤ M0zeta t₀ := by
  have := abs_nonneg t₀; rw [M0zeta]; nlinarith only [this]
lemma log_4M0zeta_le (γ : ℝ) :
    Real.log (4 * M0zeta (2 * γ)) ≤ 9 * Real.log (|γ| + 2) := by
  have hx : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul]; norm_num
  have hbound4 : 4 * M0zeta (2 * γ) ≤ 100 * (|γ| + 2) ^ 2 := by
    rw [M0zeta, h2γ]; nlinarith only [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta (2 * γ) := by have := one_le_M0zeta (2 * γ); linarith
  have hlog2le : Real.log 2 ≤ Real.log (|γ| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|γ| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta (2 * γ)) ≤ Real.log (100 * (|γ| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|γ| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|γ| + 2) := by linarith [hlog100]
lemma Zc_sphere_bound (t₀ : ℝ) {R : ℝ} (hR : R ≤ 7 / 4) {z : ℂ}
    (hz : ‖z - (2 + (t₀ : ℂ) * I)‖ = R) : ‖Zc z‖ ≤ M0zeta t₀ := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hzc_re : (2 : ℝ) - R ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hz] at h
    have := abs_le.mp h; linarith [this.1]
  have hre_pos : 0 < z.re := by linarith [hR]
  have hcnorm : ‖c‖ ≤ 2 + |t₀| := by
    rw [hc]
    calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |t₀| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hznorm : ‖z‖ ≤ 15 / 4 + |t₀| := by
    calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
      _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ (2 + |t₀|) + R := by rw [hz]; linarith [hcnorm]
      _ ≤ 15 / 4 + |t₀| := by linarith [hR]
  have hz1norm : ‖z - 1‖ ≤ 19 / 4 + |t₀| := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 1 := by rw [norm_one]
      _ ≤ 19 / 4 + |t₀| := by linarith [hznorm]
  have h1re : (0 : ℝ) ≤ 1 / z.re := div_nonneg zero_le_one hre_pos.le
  have hinv : 1 + 1 / z.re ≤ 5 := by
    have h4 : 1 / z.re ≤ 4 := by rw [div_le_iff₀ hre_pos]; linarith [hzc_re, hR]
    linarith
  have habs : (0 : ℝ) ≤ |t₀| := abs_nonneg t₀
  have hA : ‖z‖ * (1 + 1 / z.re) ≤ (15 / 4 + |t₀|) * 5 :=
    mul_le_mul hznorm hinv (by linarith [h1re]) (by linarith [habs])
  have hAnn : (0 : ℝ) ≤ ‖z‖ * (1 + 1 / z.re) := mul_nonneg (norm_nonneg _) (by linarith [h1re])
  have hB : ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re)) ≤ (19 / 4 + |t₀|) * ((15 / 4 + |t₀|) * 5) :=
    mul_le_mul hz1norm hA hAnn (by linarith [habs])
  rw [M0zeta]
  calc ‖Zc z‖ ≤ 1 + ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re)) := Zc_growth hre_pos
    _ ≤ 1 + (19 / 4 + |t₀|) * ((15 / 4 + |t₀|) * 5) := by linarith [hB]
    _ = 1 + 5 * (19 / 4 + |t₀|) * (15 / 4 + |t₀|) := by ring
theorem zeta_neg_re_logDeriv_le {σ γ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + 2 * (γ : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + 2 * (γ : ℂ) * I) - 1)).re + 1080 * Real.log (|γ| + 2) := by
  set t₀ : ℝ := 2 * γ with ht₀
  set s : ℂ := (σ : ℂ) + 2 * (γ : ℂ) * I with hs
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hsceq : s = (σ : ℂ) + (t₀ : ℂ) * I := by rw [hs, ht₀]; push_cast; ring
  have hsre : s.re = σ := by
    rw [hsceq]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (by norm_num) hz
  obtain ⟨Z, m, h, hmemb, -, -, -, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta t₀) (Zc_center_lower t₀)
      hsphere74 hsphere32
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsceq, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hbound := hnum s hscnorm hZcs
  have hdrop : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    refine Finset.sum_nonneg (fun ρ hρ => ?_)
    have hρ0 : Zc ρ = 0 := (hmemb ρ hρ).2
    have hρ1 : ρ ≠ 1 := fun h => by rw [h, Zc_one] at hρ0; exact one_ne_zero hρ0
    have hζρ : riemannZeta ρ = 0 := by
      rw [Zc_eq_of_ne hρ1] at hρ0
      exact (mul_eq_zero.mp hρ0).resolve_left (sub_ne_zero.mpr hρ1)
    have hρre : ρ.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ
    refine mul_nonneg (by positivity) ?_
    rw [one_div, Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.sub_re]; linarith [hσC, hρre]
  have hZcnum : (-logDeriv Zc s).re ≤ 120 * Real.log (4 * M0zeta t₀) := by
    have h := neg_re_logDeriv_le hbound
    linarith [h, hdrop]
  have hlog : 120 * Real.log (4 * M0zeta t₀) ≤ 1080 * Real.log (|γ| + 2) := by
    have := log_4M0zeta_le γ; rw [ht₀]
    linarith only [this]
  rw [hsplit]
  linarith [hZcnum, hlog]
end Salt.SW
end
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma conj_apply_eq_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1)
    (a : ZMod q) : (starRingEnd ℂ) (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have hsq' : χ a ^ 2 = 1 := by
      have h1 : (χ ^ 2) a = 1 := by rw [hsq, MulChar.one_apply hu]
      rw [← h1, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) a]
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq'
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, map_one]
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  · rw [MulChar.map_nonunit χ hu, map_zero]
lemma conj_natCast_cpow (n : ℕ) (s : ℂ) :
    (starRingEnd ℂ) ((n : ℂ) ^ ((starRingEnd ℂ) s)) = (n : ℂ) ^ s := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Ne.symm Real.pi_ne_zero
  rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, map_natCast]
lemma LFunction_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) (s : ℂ) :
    LFunction χ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (LFunction χ s) := by
  have hLdiff : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ1
  have hFdiff : Differentiable ℂ
      (fun z => (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z))) := by
    intro z
    have h1 : DifferentiableAt ℂ (LFunction χ) ((starRingEnd ℂ) z) := hLdiff _
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2
  have hser : ∀ z : ℂ, 1 < z.re →
      (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
    intro z hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rwa [Complex.conj_re]
    have hterm : ∀ n : ℕ, (starRingEnd ℂ) (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n)
        = LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) z n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
          conj_apply_eq_of_sq_eq_one hsq, conj_natCast_cpow]
    rw [LFunction_eq_LSeries χ hzc, LFunction_eq_LSeries χ hz]
    calc (starRingEnd ℂ) (LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z))
        = ∑' n, (starRingEnd ℂ) (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n) := by
          rw [show LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z)
              = ∑' n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n from rfl, Complex.conj_tsum]
      _ = ∑' n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) z n := tsum_congr hterm
      _ = LSeries (fun u : ℕ ↦ (χ u : ℂ)) z := rfl
  have hana_F : AnalyticOnNhd ℂ
      (fun z => (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z))) Set.univ :=
    hFdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hana_L : AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
    hLdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ),
        (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact hser z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_F.eqOn_of_preconnected_of_frequently_eq hana_L
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq
  have hFs : (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) s)) = LFunction χ s :=
    heqOn (Set.mem_univ s)
  have hconj := congrArg (starRingEnd ℂ) hFs
  rwa [Complex.conj_conj] at hconj
lemma LFunction_conj_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) {ρ : ℂ} (hρ : LFunction χ ρ = 0) :
    LFunction χ ((starRingEnd ℂ) ρ) = 0 := by
  rw [LFunction_conj hχ1 hsq ρ, hρ, map_zero]
lemma eulerFactor_one_eq (p : ℕ) :
    eulerFactor (1 : DirichletCharacter ℂ 1) p = fun s : ℂ => 1 - (p : ℂ) ^ (-s) := by
  funext s
  rw [eulerFactor, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
lemma neg_re_logDeriv_trivChar_complex_le (q : ℕ) [NeZero q] {σ γ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ : ℂ) + 2 * (γ : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + 2 * (γ : ℂ) * I) - 1)).re + 1080 * Real.log (|γ| + 2)
        + Real.log (q : ℝ) := by
  set s : ℂ := (σ : ℂ) + 2 * (γ : ℂ) * I with hs
  have hsre : s.re = σ := by
    rw [hs]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hσC.le
  have hspos : (0 : ℝ) < s.re := by linarith
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have h := eulerFactor_ne_zero (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) hspos
    rwa [eulerFactor_one_eq p] at h
  have hfac_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s := by
    intro p hp
    have h := differentiableAt_eulerFactor (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) s
    rwa [eulerFactor_one_eq p] at h
  set P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)) with hPdef
  have hP0 : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hPdiff : DifferentiableAt ℂ P s := DifferentiableAt.fun_finsetProd hfac_diff
  have hζdiff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hLmul : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
      = logDeriv P s + logDeriv riemannZeta s := by
    have hEq : LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => P z * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      rw [hPdef]
      exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by simpa using hz)
    have hcong : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
        = logDeriv (fun z => P z * riemannZeta z) s := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul s hP0 hζ0 hPdiff hζdiff]
  have hPsum : logDeriv P s
      = ∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s := by
    rw [hPdef]
    exact logDeriv_prod hfac_ne hfac_diff
  have hPbound : ‖logDeriv P s‖ ≤ Real.log (q : ℝ) := by
    rw [hPsum]
    calc ‖∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖
        ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          have h := norm_logDeriv_eulerFactor_le (1 : DirichletCharacter ℂ 1)
            (Nat.prime_of_mem_primeFactors hp) (le_of_lt hσC)
          rwa [eulerFactor_one_eq p] at h
      _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
      _ ≤ Real.log (q : ℝ) := by
          apply Real.log_le_log
          · apply Finset.prod_pos
            exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          · rw [← Nat.cast_prod]
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
              (Nat.prod_primeFactors_dvd q)
  have hζbound : (-logDeriv riemannZeta s).re
      ≤ (1 / (s - 1)).re + 1080 * Real.log (|γ| + 2) := by
    have h := zeta_neg_re_logDeriv_le h1 h2 (γ := γ)
    rw [← hs] at h
    exact h
  have hPre : (-logDeriv P s).re ≤ Real.log (q : ℝ) := by
    have h := (Complex.abs_re_le_norm (logDeriv P s)).trans hPbound
    rw [Complex.neg_re]
    linarith [(abs_le.mp h).1]
  have hsplit : (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s).re
      = (-logDeriv riemannZeta s).re + (-logDeriv P s).re := by
    rw [hLmul, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re]
    ring
  rw [hsplit]
  linarith [hζbound, hPre]
lemma neg_reLogDeriv_le_keep_two {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) {ρ : ℂ} (hρ0 : LFunction ψ ρ = 0)
    (hρc0 : LFunction ψ ((starRingEnd ℂ) ρ) = 0)
    (hβge : 3 / 4 ≤ ρ.re) (hβ1 : ρ.re < 1) (hγ0 : ρ.im ≠ 0) (hγ4 : |ρ.im| ≤ 1 / 4)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    (-logDeriv (LFunction ψ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        - 1 / (σ - ρ.re)
        - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  obtain ⟨Z, m, h, hZmem, -, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' ψ hψ hf ρ.im
  set c : ℂ := 2 + (ρ.im : ℂ) * I with hcdef
  set s : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hsdef
  have hsc : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsdef, hcdef]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hsre : (1 : ℝ) < s.re := by rw [hsdef]; simpa using hσ1
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hsre)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hcdef]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  have hρcball : (starRingEnd ℂ) ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hre' : ((starRingEnd ℂ) ρ - c).re = ρ.re - 2 := by
      rw [hcdef]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    have him' : ((starRingEnd ℂ) ρ - c).im = -ρ.im - ρ.im := by
      rw [hcdef]
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
    have hsq' : ‖(starRingEnd ℂ) ρ - c‖ ^ 2 ≤ 29 / 16 := by
      have hns := Complex.normSq_eq_norm_sq ((starRingEnd ℂ) ρ - c)
      rw [Complex.normSq_apply, hre', him'] at hns
      rw [← hns]
      have hγsq : ρ.im * ρ.im ≤ 1 / 16 := by
        have h1 := mul_self_le_mul_self (abs_nonneg ρ.im) hγ4
        rw [abs_mul_abs_self] at h1
        linarith
      nlinarith only [hβge, hβ1, hγsq]
    nlinarith only [hsq']
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization hne_h hEqOn hρball hρ0
  obtain ⟨hρcZ, hmρc⟩ := mem_zeros_of_factorization hne_h hEqOn hρcball hρc0
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith [hsre]
  have hρne : ρ ≠ (starRingEnd ℂ) ρ := by
    intro heq
    exact hγ0 (Complex.conj_eq_iff_im.mp heq.symm)
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hsdef]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hterm1 : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have hterm2 : (1 / (s - (starRingEnd ℂ) ρ)).re
      = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
    have hre2 : (s - (starRingEnd ℂ) ρ).re = σ - ρ.re := by
      rw [hsdef]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    have him2 : (s - (starRingEnd ℂ) ρ).im = 2 * ρ.im := by
      rw [hsdef]
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
      ring
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre2, him2]
    ring
  have hpairsub : ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ) ⊆ Z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hρZ
    · rw [Finset.mem_singleton] at hx; subst hx; exact hρcZ
  have hpair_le : ∑ ρ' ∈ ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ), (m ρ' : ℝ) * (1 / (s - ρ')).re
      ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hpairsub
      (fun x hxZ _ => term_re_nonneg m hpos x hxZ)
  have hpair_eq : ∑ ρ' ∈ ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ), (m ρ' : ℝ) * (1 / (s - ρ')).re
      = (m ρ : ℝ) * (1 / (s - ρ)).re
        + (m ((starRingEnd ℂ) ρ) : ℝ) * (1 / (s - (starRingEnd ℂ) ρ)).re := by
    rw [Finset.sum_insert (by simpa using hρne), Finset.sum_singleton]
  have hv1 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by
    have h1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have h2 : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    rw [hterm1]; nlinarith only [h1, h2, hβ1, hβge]
  have hv2 : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2)
      ≤ (m ((starRingEnd ℂ) ρ) : ℝ) * (1 / (s - (starRingEnd ℂ) ρ)).re := by
    have h1 : (1 : ℝ) ≤ (m ((starRingEnd ℂ) ρ) : ℝ) := by exact_mod_cast hmρc
    have hden : (0 : ℝ) < (σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2 := by
      linarith only [pow_pos hσρpos 2, sq_nonneg ρ.im]
    have h2 : (0 : ℝ) ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) :=
      le_of_lt (div_pos hσρpos hden)
    rw [hterm2]; nlinarith only [h1, h2, hβ1, hβge]
  have hlow : 1 / (σ - ρ.re) + (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2)
      ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    rw [hpair_eq] at hpair_le
    linarith [hv1, hv2, hpair_le]
  linarith [hre, hlow]
lemma zero_free_extraction2 {θ β A B : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hβ : β < 1)
    (hchain : A / (θ + (1 - β)) ≤ B / θ) :
    (A - B) / B * θ ≤ 1 - β := by
  have hη : 0 < θ + (1 - β) := by linarith
  rw [div_le_div_iff₀ hη hθ] at hchain
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  linarith only [hchain]
set_option maxHeartbeats 800000 in
theorem zero_free_region_real_at :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.im ≠ 0 →
        ρ.re ≤ 1 - 1 / 126848 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  intro q hNe χ hχ hsq hχ1 ρ hzero _hre hγ0
  have hcond : χ.conductor = q := hχ
  have hq2 : 2 ≤ q := by
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lval : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLdef
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) * (|ρ.im| + 2) := by
    linarith only [hqR2,
        mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
  have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4 : (1 : ℝ) ≤ Real.log 4 := le_log_of_exp_le hexp4
  have hL1 : (1 : ℝ) ≤ Lval := le_trans h4 (Real.log_le_log (by norm_num) hQ4)
  have hLpos : (0 : ℝ) < Lval := by linarith
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hzero
  rcases le_or_gt ρ.re (3 / 4) with hβle | hβgt
  ·
    have hc0 : (1 / 126848 : ℝ) / Lval ≤ 1 / 126848 := by
      rw [div_le_iff₀ hLpos]; linarith only [hL1]
    linarith [hc0, hβle]
  ·
    set dd : ℝ := 1 / 15856 with hdddef
    have hddpos : (0 : ℝ) < dd := by norm_num
    have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
    set σ : ℝ := 1 + dd / Lval with hσdef
    have hddL : dd / Lval ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith only [hL1, hddpos]
    have hθpos : 0 < dd / Lval := div_pos hddpos hLpos
    have hσ1 : 1 < σ := by rw [hσdef]; linarith
    have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
    have h341 := three_four_one_logDeriv χ hσ1 ρ.im
    rw [hsq] at h341
    set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
    set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
    have hσ0C : (1 : ℝ) < ((σ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
    have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
    have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
    rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ0C,
        neg_logDeriv_LSeries_eq χ hσ1C,
        neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ2C] at h341
    set T0 : ℝ := (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ : ℝ) : ℂ)).re
      with hT0def
    set T1 : ℝ := (-logDeriv (LFunction χ) s1).re with hT1def
    set T2 : ℝ := (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s2).re with hT2def
    have hA0 : T0 ≤ 1 / (σ - 1) + 1 := by
      have h := neg_logDeriv_LFunction_trivChar_le q hσ1 hσ2.le
      rwa [← hT0def] at h
    have hpole_eval : (1 / (s2 - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) := by
      have hre2 : (s2 - 1).re = σ - 1 := by
        rw [hs2def]
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      have him2 : (s2 - 1).im = 2 * ρ.im := by
        rw [hs2def]
        simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      rw [one_div, Complex.inv_re, Complex.normSq_apply, hre2, him2]
      ring
    have hA2 : T2 ≤ (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2)
        + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ) := by
      have h := neg_re_logDeriv_trivChar_complex_le q hσ1 hσ2.le (γ := ρ.im)
      rw [← hs2def, hpole_eval] at h
      rwa [← hT2def] at h
    clear_value T0 T1 T2
    have hB1 : 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
        * (1 + Real.log (q : ℝ)))) ≤ 720 * Lval := by
      have := log_four_M0_le (f := q) (q := q) (t := ρ.im) (γ := ρ.im) hq2 le_rfl hq2
        (by linarith [abs_nonneg ρ.im])
      rw [← hLdef] at this; linarith [this]
    have hlogq : Real.log (q : ℝ) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by linarith)
      linarith only [hθpos, hddL, hQ4,
          mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
    have hlogγ : Real.log (|ρ.im| + 2) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg ρ.im, hqR2]
    have hθL : σ - 1 = dd / Lval := by rw [hσdef]; ring
    have hσ1' : (0 : ℝ) < σ - 1 := by linarith
    have hLB : Lval * (σ - 1) = dd := by
      rw [hθL]; field_simp
    have hLdd' : 3964 * Lval = 1 / 4 * (1 / (σ - 1)) := by
      rw [mul_one_div, eq_div_iff (ne_of_gt hσ1')]
      calc 3964 * Lval * (σ - 1) = 3964 * (Lval * (σ - 1)) := by ring
        _ = 3964 * dd := by rw [hLB]
        _ = 1 / 4 := by rw [hdddef]; norm_num
    rcases le_or_gt (σ - 1) |ρ.im| with hcase | hcase
    ·
      have hA1 : T1 ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
          * (1 + Real.log (q : ℝ)))) - 1 / (σ - ρ.re) := by
        have h := neg_reLogDeriv_le_keep χ hχ hq2 hzero (by linarith : 1 / 2 < ρ.re)
          hβ1 hσ1 hσ2
        rw [← hs1def] at h
        rwa [← hT1def] at h
      have hγsq : (σ - 1) * (σ - 1) ≤ ρ.im * ρ.im := by
        have h1 := mul_self_le_mul_self hσ1'.le hcase
        rwa [abs_mul_abs_self] at h1
      have hpole : (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) ≤ 1 / 4 * (1 / (σ - 1)) := by
        have hden : (0 : ℝ) < (σ - 1) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [hγsq, pow_pos hσ1' 2]
        rw [mul_one_div, div_le_div_iff₀ hden hσ1']
        linarith only [hden, hγsq]
      have hA2' : T2 ≤ 1 / 4 * (1 / (σ - 1)) + 1080 * Real.log (|ρ.im| + 2)
          + Real.log (q : ℝ) := by
        linarith [hA2, hpole]
      have hstep : 4 * (1 / (σ - ρ.re))
          ≤ 3 * (1 / (σ - 1)) + 1 / 4 * (1 / (σ - 1))
            + (3 + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
              + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
                  * (1 + Real.log (q : ℝ)))))) := by
        linarith [h341, hA0, hA1, hA2']
      have hcollapse : (3 : ℝ) + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
          + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
              * (1 + Real.log (q : ℝ))))) ≤ 3964 * Lval := by
        linarith [hB1, hlogq, hlogγ, hL1]
      have hchain : 4 * (1 / (σ - ρ.re)) ≤ 7 / 2 * (1 / (σ - 1)) := by
        linarith [hstep, hcollapse, hLdd']
      have hchain' : 4 / (dd / Lval + (1 - ρ.re)) ≤ (7 / 2) / (dd / Lval) := by
        rw [mul_one_div, mul_one_div] at hchain
        have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
        rw [e1, hθL] at hchain
        exact hchain
      have hext := zero_free_extraction2 hθpos (by norm_num : (0:ℝ) < 7 / 2) hβ1 hchain'
      rw [hdddef] at hext
      have hh : (1 / 126848 : ℝ) / Lval ≤ (4 - 7 / 2) / (7 / 2) * (1 / 15856 / Lval) := by
        have heq : (4 - 7 / 2 : ℝ) / (7 / 2) * (1 / 15856 / Lval) = 1 / 110992 / Lval := by
          ring
        rw [heq, div_le_div_iff_of_pos_right hLpos]
        norm_num
      linarith [hext, hh]
    ·
      have hγ4 : |ρ.im| ≤ 1 / 4 := by
        have hddq : σ - 1 ≤ dd := by rw [hθL]; exact hddL
        rw [hdddef] at hddq
        linarith [hcase]
      have hρc0 : LFunction χ ((starRingEnd ℂ) ρ) = 0 := LFunction_conj_zero hχ1 hsq hzero
      have hA1 : T1 ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
          * (1 + Real.log (q : ℝ)))) - 1 / (σ - ρ.re)
            - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
        have h := neg_reLogDeriv_le_keep_two χ hχ hq2 hzero hρc0 (le_of_lt hβgt) hβ1
          hγ0 hγ4 hσ1 hσ2
        rw [← hs1def] at h
        rwa [← hT1def] at h
      have hηpos : (0 : ℝ) < σ - ρ.re := by linarith
      have hγsq : ρ.im * ρ.im ≤ (σ - 1) * (σ - 1) := by
        have h1 : |ρ.im| * |ρ.im| ≤ (σ - 1) * (σ - 1) :=
          mul_self_le_mul_self (abs_nonneg ρ.im) hcase.le
        rwa [abs_mul_abs_self] at h1
      have hθη : σ - 1 ≤ σ - ρ.re := by linarith
      have hconj_ge : 1 / (5 * (σ - ρ.re))
          ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
        have hden : (0 : ℝ) < (σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [pow_pos hηpos 2, mul_self_nonneg ρ.im]
        rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 5 * (σ - ρ.re)) hden]
        linarith only [hγsq, mul_self_le_mul_self hσ1'.le hθη]
      have hbridge : (1 : ℝ) / 5 * (1 / (σ - ρ.re)) = 1 / (5 * (σ - ρ.re)) := by
        rw [div_mul_div_comm, one_mul]
      have hpole : (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) ≤ 1 / (σ - 1) := by
        have hden : (0 : ℝ) < (σ - 1) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [pow_pos hσ1' 2, mul_self_nonneg ρ.im]
        rw [div_le_div_iff₀ hden hσ1']
        linarith only [mul_self_nonneg ρ.im]
      have hA2' : T2 ≤ 1 / (σ - 1) + 1080 * Real.log (|ρ.im| + 2)
          + Real.log (q : ℝ) := by
        linarith [hA2, hpole]
      have hstep : 24 / 5 * (1 / (σ - ρ.re))
          ≤ 4 * (1 / (σ - 1))
            + (3 + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
              + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
                  * (1 + Real.log (q : ℝ)))))) := by
        linarith [h341, hA0, hA1, hA2', hconj_ge, hbridge]
      have hcollapse : (3 : ℝ) + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
          + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
              * (1 + Real.log (q : ℝ))))) ≤ 3964 * Lval := by
        linarith [hB1, hlogq, hlogγ, hL1]
      have hchain : 24 / 5 * (1 / (σ - ρ.re)) ≤ 17 / 4 * (1 / (σ - 1)) := by
        linarith [hstep, hcollapse, hLdd']
      have hchain' : (24 / 5) / (dd / Lval + (1 - ρ.re)) ≤ (17 / 4) / (dd / Lval) := by
        rw [mul_one_div, mul_one_div] at hchain
        have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
        rw [e1, hθL] at hchain
        exact hchain
      have hext := zero_free_extraction2 hθpos (by norm_num : (0:ℝ) < 17 / 4) hβ1 hchain'
      rw [hdddef] at hext
      have hh : (1 / 126848 : ℝ) / Lval
          ≤ (24 / 5 - 17 / 4) / (17 / 4) * (1 / 15856 / Lval) := by
        have heq : (24 / 5 - 17 / 4 : ℝ) / (17 / 4) * (1 / 15856 / Lval)
            = 11 / 1347760 / Lval := by
          ring
        rw [heq, div_le_div_iff_of_pos_right hLpos]
        norm_num
      linarith [hext, hh]
theorem zero_free_region_real :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.im ≠ 0 →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
  ⟨1 / 126848, by norm_num, zero_free_region_real_at⟩
theorem zero_free_region_all :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := zero_free_region_primitive
  obtain ⟨c₂, hc₂, h₂⟩ := zero_free_region_real
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro q hNe χ hχ hχ1 ρ hzero hre hor
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hLpos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_pos
    nlinarith only [hq1, abs_nonneg ρ.im, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  by_cases hsq : χ ^ 2 = 1
  · have hγ : ρ.im ≠ 0 := by
      rcases hor with h | h
      · exact absurd hsq h
      · exact h
    have hb := h₂ q χ hχ hsq hχ1 hzero hre hγ
    have hmin : min c₁ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2))
        ≤ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
      rw [div_le_div_iff_of_pos_right hLpos]
      exact min_le_right c₁ c₂
    linarith [hb, hmin]
  · have hb := h₁ q χ hχ hsq hzero hre
    have hmin : min c₁ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2))
        ≤ c₁ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
      rw [div_le_div_iff_of_pos_right hLpos]
      exact min_le_left c₁ c₂
    linarith [hb, hmin]
theorem zero_free_region_all' :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        (χ.primitiveCharacter ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_all
  refine ⟨c₀, hc₀pos, ?_⟩
  intro q hNe χ hχ1 ρ hzero hre hor
  have hρre_pos : 0 < ρ.re := by linarith
  have hzero1 : LFunction χ.primitiveCharacter ρ = 0 :=
    (LFunction_eq_zero_iff_primitive χ hρre_pos (Or.inl hχ1)).mp hzero
  have hf1 : χ.primitiveCharacter.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hχ1' : χ.primitiveCharacter ≠ 1 := fun h =>
    hχ1 (by rw [← changeLevel_primitiveCharacter χ, h, changeLevel_one])
  have hbound := hc₀ χ.conductor χ.primitiveCharacter hf1 hχ1' hzero1 hre hor
  have hf1q : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level χ)
  have hf1_1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  set Lf : ℝ := Real.log ((χ.conductor : ℝ) * (|ρ.im| + 2)) with hLfdef
  set Lq : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLqdef
  have hf1R : (1 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hf1_1
  have hcondR : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast hf1q
  have hLf_pos : 0 < Lf := by
    rw [hLfdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1R]
  have hLq_pos : 0 < Lq := by
    rw [hLqdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1R, hcondR]
  have hLfq : Lf ≤ Lq := by
    rw [hLfdef, hLqdef]
    apply Real.log_le_log (by nlinarith [abs_nonneg ρ.im, hf1R])
    exact mul_le_mul_of_nonneg_right hcondR (by positivity)
  have hmono : c₀ / Lq ≤ c₀ / Lf := by
    rw [div_le_div_iff₀ hLq_pos hLf_pos]
    exact mul_le_mul_of_nonneg_left hLfq hc₀pos.le
  linarith [hbound, hmono]
end Salt.SW
end
section
open MeasureTheory Complex Set
noncomputable section
namespace Salt.SW
def kern : ℝ → ℂ := fun t => ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_kern : Continuous kern :=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub continuous_id))
lemma kern_eq_indicator_diff {t : ℝ} (ht : 0 < t) :
    kern t = Set.indicator (Ioc 0 1) (fun _ => (1 : ℂ)) t
           - Set.indicator (Ioc 0 1) (fun u : ℝ => (u : ℂ)) t := by
  simp only [kern]
  by_cases h : t ≤ 1
  · have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨ht, h⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      max_eq_right (by linarith : (0:ℝ) ≤ 1 - t)]
    push_cast; ring
  · rw [not_le] at h
    have hnot : t ∉ Ioc (0:ℝ) 1 := by
      simp only [Set.mem_Ioc, not_and, not_le]; intro _; exact h
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot,
      max_eq_left (by linarith : (1:ℝ) - t ≤ 0)]
    push_cast; ring
lemma hasMellin_kern {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent kern s ∧ mellin kern s = 1 / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre : (s + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (s := s) (1 : ℂ) (by rw [Complex.one_re]; linarith)
  simp only [Complex.cpow_one] at h2
  have hsub := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at hsub
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    refine hsub.1.congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [kern_eq_indicator_diff ht]
  · have hmel : mellin kern s = mellin (fun t => Set.indicator (Ioc 0 1) (fun _ => (1:ℂ)) t
        - Set.indicator (Ioc 0 1) (fun u : ℝ => (u:ℂ)) t) s := by
      simp only [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      simp only [kern_eq_indicator_diff ht]
    rw [hmel, hsub.2]
    field_simp
    ring
lemma s_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : ((c:ℂ) + (t:ℂ) * I) ≠ 0 := by
  have hre : ((c:ℂ) + (t:ℂ) * I).re = c := by simp
  intro h; rw [h] at hre; simp at hre; linarith
lemma s1_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : ((c:ℂ) + (t:ℂ) * I + 1) ≠ 0 := by
  have hre : ((c:ℂ) + (t:ℂ) * I + 1).re = c + 1 := by simp
  intro h; rw [h] at hre; simp at hre; linarith
lemma integrable_inv_c_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have hg : Integrable (fun u : ℝ => (c ^ 2)⁻¹ * (1 + u ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul ((c ^ 2)⁻¹)
  have hcomp : Integrable (fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    (integrable_comp_mul_left_iff (fun u => (c ^ 2)⁻¹ * (1 + u ^ 2)⁻¹)
      (inv_ne_zero hc.ne')).2 hg
  refine hcomp.congr ?_
  filter_upwards with t
  have hcne : c ≠ 0 := hc.ne'
  have hne : c ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp
lemma norm_inv_denom_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(((c:ℂ) + (t:ℂ) * I) * ((c:ℂ) + (t:ℂ) * I + 1))⁻¹‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  have hns : ‖(c:ℂ) + (t:ℂ) * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp
  have hns1 : ‖(c:ℂ) + (t:ℂ) * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp
  have hle : c ^ 2 + t ^ 2 ≤ ‖(c:ℂ) + (t:ℂ) * I‖ * ‖(c:ℂ) + (t:ℂ) * I + 1‖ := by
    rw [hns, hns1]
    calc c ^ 2 + t ^ 2
        = Real.sqrt ((c ^ 2 + t ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((c ^ 2 + t ^ 2) * ((c + 1) ^ 2 + t ^ 2)) := by
            apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg t, hc.le, sq_nonneg c]
      _ = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_mul (by positivity) _
  rw [norm_inv, norm_mul]
  gcongr
lemma integrable_inv_denom {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (((c:ℂ) + (t:ℂ) * I) * ((c:ℂ) + (t:ℂ) * I + 1))⁻¹) := by
  refine (integrable_inv_c_sq_add_sq hc).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · fun_prop
    · intro t; exact mul_ne_zero (s_ne_zero hc t) (s1_ne_zero hc t)
  · filter_upwards with t; exact norm_inv_denom_le hc t
lemma verticalIntegrable_mellin_kern {c : ℝ} (hc : 0 < c) :
    Complex.VerticalIntegrable (mellin kern) c := by
  rw [Complex.VerticalIntegrable]
  refine (integrable_inv_denom hc).congr ?_
  filter_upwards with t
  have hsre : 0 < ((c:ℂ) + (t:ℂ) * I).re := by simp; linarith
  rw [(hasMellin_kern hsre).2, one_div]
lemma reflect {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((1 / y : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  have h1 : ((1 / y : ℝ) : ℂ) = ((y : ℂ))⁻¹ := by push_cast; ring
  have harg : ((y : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
  rw [h1, Complex.cpow_neg, Complex.inv_cpow (y : ℂ) s harg, inv_inv]
lemma kern_value {y : ℝ} (hy : 0 < y) :
    kern (1 / y) = if 1 ≤ y then (1 - 1 / (y : ℂ)) else 0 := by
  simp only [kern]
  by_cases h : 1 ≤ y
  · rw [if_pos h]
    have hle : (1 : ℝ) / y ≤ 1 := by rw [div_le_one hy]; exact h
    rw [max_eq_right (by linarith : (0:ℝ) ≤ 1 - 1 / y)]
    push_cast; ring
  · rw [if_neg h]
    rw [not_le] at h
    have hge : (1 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy]; linarith
    rw [max_eq_left (by linarith : (1:ℝ) - 1 / y ≤ 0)]
    simp
theorem kernel_identity {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
      = if 1 ≤ y then (1 - 1 / (y : ℂ)) else 0 := by
  have hx : (0 : ℝ) < 1 / y := by positivity
  have hcre : 0 < ((c : ℂ)).re := by simpa using hc
  have hMC : MellinConvergent kern (↑c) := (hasMellin_kern hcre).1
  have hVI : Complex.VerticalIntegrable (mellin kern) c := verticalIntegrable_mellin_kern hc
  have hCont : ContinuousAt kern (1 / y) := continuous_kern.continuousAt
  have key := mellinInv_mellin_eq c kern hx hMC hVI hCont
  rw [kern_value hy] at key
  rw [← key, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  set s : ℂ := (c : ℂ) + (t : ℂ) * I with hs_def
  have hsre : 0 < s.re := by rw [hs_def]; simpa using hc
  rw [(hasMellin_kern hsre).2, reflect hy s, smul_eq_mul, mul_one_div]
lemma norm_ofReal_cpow_vert {b : ℝ} (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = b ^ c := by
  rcases eq_or_lt_of_le hb with h | h
  · rw [← h, Complex.ofReal_zero, Complex.zero_cpow (s_ne_zero hc t), norm_zero,
      Real.zero_rpow hc.ne']
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]; simp
lemma integrable_Fterm (w : ℂ) {b : ℝ} (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have : (fun t : ℝ => w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) = fun _ => 0 := by
      funext t
      rw [← hb0, Complex.ofReal_zero, Complex.zero_cpow (s_ne_zero hc t)]; ring
    rw [this]; exact integrable_zero _ _ _
  · refine ((integrable_inv_c_sq_add_sq hc).const_mul (‖w‖ * b ^ c)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      refine Continuous.div (continuous_const.mul (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hbpos.ne')))) (by fun_prop) ?_
      intro t; exact mul_ne_zero (s_ne_zero hc t) (s1_ne_zero hc t)
    · filter_upwards with t
      calc ‖w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
              / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖
          = (‖w‖ * b ^ c) * ‖(((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))⁻¹‖ := by
            rw [norm_div, norm_mul, norm_ofReal_cpow_vert hbpos.le hc, norm_inv]; ring
        _ ≤ (‖w‖ * b ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            gcongr; exact norm_inv_denom_le hc t
theorem kernel_sum_swap (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 < c)
    (hsum : Summable (fun n : ℕ => ‖a n‖ * (x / n) ^ c)) :
    ∑' n : ℕ, (∫ t : ℝ, a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      = ∫ t : ℝ, (∑' n : ℕ, a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
  have hb : ∀ n : ℕ, (0 : ℝ) ≤ x / n := fun n => by positivity
  have hInt : ∀ n : ℕ, Integrable (fun t : ℝ => a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
      / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) :=
    fun n => integrable_Fterm (a n) (hb n) hc
  have hSum : Summable (fun n : ℕ => ∫ t : ℝ, ‖a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
      / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖) := by
    have heq : (fun n : ℕ => ∫ t : ℝ, ‖a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖)
        = fun n : ℕ => (‖a n‖ * (x / n) ^ c)
            * ∫ t : ℝ, ‖(((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))⁻¹‖ := by
      funext n
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
      dsimp only
      rw [norm_div, norm_mul, norm_ofReal_cpow_vert (hb n) hc, norm_inv]; ring
    rw [heq]; exact hsum.mul_right _
  rw [integral_tsum_of_summable_integral_norm hInt hSum]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [tsum_div_const]
end Salt.SW
end
end
section
open MeasureTheory Complex Set ArithmeticFunction
noncomputable section
namespace Salt.SW
lemma ofReal_div_cpow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact (Real.pi_pos).ne
  rw [show (x / (n : ℝ) : ℝ) = x * (n : ℝ)⁻¹ by ring, Complex.ofReal_mul,
    mul_cpow_ofReal_nonneg hx (by positivity), Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow _ _ harg, div_eq_mul_inv]
lemma integral_term_eq {x c : ℝ} {n : ℕ} (w : ℂ) :
    (∫ t : ℝ, w * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      = w * ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [mul_div_assoc]
lemma riesz_tsum_eq (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) {s : ℂ} (hs : s ≠ 0) :
    ∑' n : ℕ, f n * ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * LSeries f s := by
  rw [LSeries, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow hs]
  · rw [LSeries.term_of_ne_zero hn, ofReal_div_cpow_eq hx hn s]; ring
lemma riesz_summable_dom {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ * (x / n) ^ c) := by
  have hcre : 1 < ((c : ℂ)).re := by simpa using hc
  have hLS : LSeriesSummable ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hcre
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) n‖) :=
    summable_norm_iff.mpr hLS
  have hEq : (fun n : ℕ => ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ * (x / n) ^ c)
      = fun n : ℕ => x ^ c * ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) n‖ := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, if_neg hn, Complex.ofReal_re,
        Real.div_rpow hx (Nat.cast_nonneg n)]
      ring
  rw [hEq]
  exact hnorm.mul_left (x ^ c)
theorem psi1_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ
      = (x : ℂ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
            * LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((c : ℂ) + (t : ℂ) * I)) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hc0 : (0 : ℝ) < c := lt_trans one_pos hc
  have hsum := riesz_summable_dom χ hx0.le hc
  have hInt : (∫ t : ℝ,
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
          * LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((c : ℂ) + (t : ℂ) * I))
      = ∑' n : ℕ, ∫ t : ℝ, ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
          / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
    rw [kernel_sum_swap ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) hx0 hc0 hsum]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    dsimp only
    rw [riesz_tsum_eq ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) hx0.le (s_ne_zero hc0 t)]
    ring
  have htail : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (∫ t : ℝ, ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) = 0 := by
    intro n hn
    rw [integral_term_eq (((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n)]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have hn0 : n = 0 := Nat.lt_one_iff.mp h
      subst hn0
      rw [show ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ)) : ℕ → ℂ) 0 = 0 by simp, zero_mul]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0)
      have hypos : (0 : ℝ) < x / n := div_pos hx0 hnR
      have hylt : x / n < 1 := by
        rw [div_lt_one hnR]
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : ((⌊x⌋₊ : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      have hker := kernel_identity hypos hc0
      rw [if_neg (not_le.mpr hylt), Complex.real_smul] at hker
      have hJ0 := (mul_eq_zero.mp hker).resolve_left (by
        simp only [Complex.ofReal_eq_zero]
        exact (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)).ne')
      rw [hJ0, mul_zero]
  rw [hInt, tsum_eq_sum htail, Finset.smul_sum, Finset.mul_sum]
  simp only [psi1Chi]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hxn : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn2) (Nat.floor_le hx0.le)
  have hypos : (0 : ℝ) < x / n := div_pos hx0 hnR
  have hyge : 1 ≤ x / n := by rw [le_div_iff₀ hnR]; linarith
  have hker := kernel_identity hypos hc0
  rw [if_pos hyge] at hker
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [integral_term_eq (((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n), ← mul_smul_comm, hker]
  simp only [Pi.mul_apply]
  push_cast
  field_simp
theorem psi1_eq_integral_logDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ
      = (x : ℂ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
            * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I)
                / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I))) := by
  rw [psi1_eq_integral χ hx hc]
  refine congrArg (fun z : ℂ => (x : ℂ) * ((1 / (2 * Real.pi)) • z)) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
  have hs : 1 < ((c : ℂ) + (t : ℂ) * I).re := by rw [hre]; exact hc
  rw [neg_logDeriv_LSeries_eq_LSeries_twist χ hs]
end Salt.SW
end
end
section
open Complex Set MeasureTheory intervalIntegral
open scoped Topology Interval
noncomputable section
namespace Salt.SW
def rectBI (z w : ℂ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I))
    + I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
def closedRect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]
def openRect (z w : ℂ) : Set ℂ :=
  Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)
lemma isOpen_openRect (z w : ℂ) : IsOpen (openRect z w) :=
  isOpen_Ioo.reProdIm isOpen_Ioo
lemma openRect_subset_closedRect (z w : ℂ) : openRect z w ⊆ closedRect z w := by
  intro s hs
  obtain ⟨hre, him⟩ := hs
  exact ⟨Set.Ioo_subset_Icc_self hre, Set.Ioo_subset_Icc_self him⟩
lemma closedRect_mem_nhds {z w p : ℂ} (hp : p ∈ openRect z w) : closedRect z w ∈ 𝓝 p :=
  Filter.mem_of_superset ((isOpen_openRect z w).mem_nhds hp) (openRect_subset_closedRect z w)
lemma rectBI_eq_zero_off_countable {z w : ℂ} {f : ℂ → ℂ} {s : Set ℂ} (hs : s.Countable)
    (Hc : ContinuousOn f (closedRect z w))
    (Hd : ∀ p ∈ openRect z w \ s, DifferentiableAt ℂ f p) :
    rectBI z w f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w s hs
    Hc Hd
  simpa only [rectBI, smul_eq_mul] using h
lemma rectBI_eq_zero_of_differentiableOn {z w : ℂ} {f : ℂ → ℂ}
    (H : DifferentiableOn ℂ f (closedRect z w)) : rectBI z w f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w H
  simpa only [rectBI, smul_eq_mul] using h
lemma rectBI_dslope_eq_zero {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w)) (hp : p ∈ openRect z w) :
    rectBI z w (dslope φ p) = 0 := by
  have hpc : closedRect z w ∈ 𝓝 p := closedRect_mem_nhds hp
  have hφp : DifferentiableAt ℂ φ p := hφ.differentiableAt hpc
  refine rectBI_eq_zero_off_countable (s := {p}) (countable_singleton p) ?_ ?_
  · exact (continuousOn_dslope hpc).mpr ⟨hφ.continuousOn, hφp⟩
  · intro x hx
    have hxp : x ≠ p := fun h => hx.2 (mem_singleton_iff.mpr h)
    exact (differentiableAt_dslope_of_ne hxp).mpr (hφ.differentiableAt (closedRect_mem_nhds hx.1))
private lemma edge_split {a b : ℝ} {F g h : ℝ → ℂ} (φp : ℂ)
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hpt : Set.EqOn F (fun t => g t + φp * h t) (Set.uIcc a b)) :
    (∫ t in a..b, F t) = (∫ t in a..b, g t) + φp * ∫ t in a..b, h t := by
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add hg (hh.const_mul φp), intervalIntegral.integral_const_mul]
private lemma rect_edge {z w p : ℂ} {φ : ℂ → ℂ} {a b : ℝ}
    (hds : ContinuousOn (dslope φ p) (closedRect z w))
    (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hmaps : Set.MapsTo γ (Set.uIcc a b) (closedRect z w))
    (hne : ∀ t ∈ Set.uIcc a b, γ t ≠ p) :
    (∫ t in a..b, φ (γ t) / (γ t - p))
      = (∫ t in a..b, dslope φ p (γ t)) + φ p * ∫ t in a..b, (γ t - p)⁻¹ := by
  refine edge_split (φ p) ((hds.comp hγ.continuousOn hmaps).intervalIntegrable)
    (((hγ.continuousOn.sub continuousOn_const).inv₀
      (fun t ht => sub_ne_zero.mpr (hne t ht))).intervalIntegrable) ?_
  intro t ht
  have hd : γ t - p ≠ 0 := sub_ne_zero.mpr (hne t ht)
  change φ (γ t) / (γ t - p) = dslope φ p (γ t) + φ p * (γ t - p)⁻¹
  rw [dslope_of_ne φ (hne t ht), slope_def_field]
  field_simp
  ring
theorem rectBI_cif {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w))
    (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => φ s / (s - p)) = φ p * rectBI z w (fun s => (s - p)⁻¹) := by
  have hp : p ∈ openRect z w := by
    rw [openRect, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      min_eq_left hzw_re.le, max_eq_right hzw_re.le,
      min_eq_left hzw_im.le, max_eq_right hzw_im.le]
    exact ⟨hp_re, hp_im⟩
  have hpc : closedRect z w ∈ 𝓝 p := closedRect_mem_nhds hp
  have hφc : ContinuousOn φ (closedRect z w) := hφ.continuousOn
  have hds : ContinuousOn (dslope φ p) (closedRect z w) :=
    (continuousOn_dslope hpc).mpr ⟨hφc, hφ.differentiableAt hpc⟩
  have hmem : ∀ {x y : ℝ}, x ∈ Set.uIcc z.re w.re → y ∈ Set.uIcc z.im w.im →
      (↑x + ↑y * I) ∈ closedRect z w := by
    intro x y hx hy
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · simpa using hx
    · simpa using hy
  have hbot : ∀ t ∈ Set.uIcc z.re w.re, (↑t + ↑z.im * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.im he; simp at h2; linarith [hp_im.1]
  have htop : ∀ t ∈ Set.uIcc z.re w.re, (↑t + ↑w.im * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.im he; simp at h2; linarith [hp_im.2]
  have hrgt : ∀ t ∈ Set.uIcc z.im w.im, (↑w.re + ↑t * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.re he; simp at h2; linarith [hp_re.2]
  have hlft : ∀ t ∈ Set.uIcc z.im w.im, (↑z.re + ↑t * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.re he; simp at h2; linarith [hp_re.1]
  have Ebot := rect_edge hds (fun x => ↑x + ↑z.im * I) (by fun_prop)
    (fun x hx => hmem hx left_mem_uIcc) hbot
  have Etop := rect_edge hds (fun x => ↑x + ↑w.im * I) (by fun_prop)
    (fun x hx => hmem hx right_mem_uIcc) htop
  have Ergt := rect_edge hds (fun y => ↑w.re + ↑y * I) (by fun_prop)
    (fun y hy => hmem right_mem_uIcc hy) hrgt
  have Elft := rect_edge hds (fun y => ↑z.re + ↑y * I) (by fun_prop)
    (fun y hy => hmem left_mem_uIcc hy) hlft
  have h0 := rectBI_dslope_eq_zero hφ hp
  simp only [rectBI] at h0 ⊢
  rw [Ebot, Etop, Ergt, Elft]
  linear_combination h0
private lemma log_sub_log_neg_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = ↑Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
private lemma log_sub_log_neg_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(↑Real.pi * I) := by
  apply Complex.ext
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
private lemma winding_horiz (yc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, ((↑t + ↑yc * I) - p) ∈ slitPlane) :
    (∫ t in a..b, ((↑t + ↑yc * I) - p)⁻¹)
      = Complex.log ((↑b + ↑yc * I) - p) - Complex.log ((↑a + ↑yc * I) - p) := by
  have hcont : ContinuousOn (fun t : ℝ => ((↑t + ↑yc * I) - p)⁻¹) (Set.uIcc a b) :=
    ContinuousOn.inv₀
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
      (fun t ht => slitPlane_ne_zero (hs t ht))
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((↑t + ↑yc * I) - p)) (((↑t + ↑yc * I) - p)⁻¹) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => (v + ↑yc * I) - p) 1 (↑t : ℂ) := by
      simpa using ((hasDerivAt_id (↑t : ℂ)).add_const (↑yc * I)).sub_const p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    rwa [one_div] at h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
private lemma winding_vert (xc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, ((↑xc + ↑t * I) - p) ∈ slitPlane) :
    (∫ t in a..b, ((↑xc + ↑t * I) - p)⁻¹) * I
      = Complex.log ((↑xc + ↑b * I) - p) - Complex.log ((↑xc + ↑a * I) - p) := by
  have hcont : ContinuousOn (fun t : ℝ => ((↑xc + ↑t * I) - p)⁻¹ * I) (Set.uIcc a b) :=
    (ContinuousOn.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn
      (fun t ht => slitPlane_ne_zero (hs t ht))).mul continuousOn_const
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((↑xc + ↑t * I) - p))
        (((↑xc + ↑t * I) - p)⁻¹ * I) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => (↑xc + v * I) - p) I (↑t : ℂ) := by
      simpa using (((hasDerivAt_id (↑t : ℂ)).mul_const I).const_add (↑xc : ℂ)).sub_const p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    rwa [div_eq_inv_mul] at h
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
private lemma winding_vert_left (xc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, (p - (↑xc + ↑t * I)) ∈ slitPlane) :
    (∫ t in a..b, ((↑xc + ↑t * I) - p)⁻¹) * I
      = Complex.log (p - (↑xc + ↑b * I)) - Complex.log (p - (↑xc + ↑a * I)) := by
  have hne : ∀ t ∈ Set.uIcc a b, ((↑xc + ↑t * I) - p) ≠ 0 := fun t ht h =>
    slitPlane_ne_zero (hs t ht)
      (by rw [show p - (↑xc + ↑t * I) = -(((↑xc + ↑t * I) - p)) by ring, h, neg_zero])
  have hcont : ContinuousOn (fun t : ℝ => ((↑xc + ↑t * I) - p)⁻¹ * I) (Set.uIcc a b) :=
    (ContinuousOn.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn hne).mul continuousOn_const
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log (p - (↑xc + ↑t * I)))
        (((↑xc + ↑t * I) - p)⁻¹ * I) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => p - (↑xc + v * I)) (-I) (↑t : ℂ) := by
      simpa using (((hasDerivAt_id (↑t : ℂ)).mul_const I).const_add (↑xc : ℂ)).const_sub p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    have hEq : (p - (↑xc + ↑t * I))⁻¹ * (-I) = ((↑xc + ↑t * I) - p)⁻¹ * I := by
      rw [show p - (↑xc + ↑t * I) = -(((↑xc + ↑t * I) - p)) by ring, inv_neg]; ring
    rw [div_eq_inv_mul, hEq] at h
    exact h
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
theorem rectBI_inv_eq_two_pi_I {z w p : ℂ}
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => (s - p)⁻¹) = 2 * ↑Real.pi * I := by
  have him : ∀ (t yc : ℝ), ((↑t + ↑yc * I) - p).im = yc - p.im := fun t yc => by simp
  have hre : ∀ (xc t : ℝ), ((↑xc + ↑t * I) - p).re = xc - p.re := fun xc t => by simp
  have hreL : ∀ (xc t : ℝ), (p - (↑xc + ↑t * I)).re = p.re - xc := fun xc t => by simp
  have hs_bot : ∀ t ∈ Set.uIcc z.re w.re, ((↑t + ↑z.im * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inr (by rw [him]; intro h; linarith [hp_im.1]))
  have hs_top : ∀ t ∈ Set.uIcc z.re w.re, ((↑t + ↑w.im * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inr (by rw [him]; intro h; linarith [hp_im.2]))
  have hs_rgt : ∀ t ∈ Set.uIcc z.im w.im, ((↑w.re + ↑t * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inl (by rw [hre]; linarith [hp_re.2]))
  have hs_lft : ∀ t ∈ Set.uIcc z.im w.im, (p - (↑z.re + ↑t * I)) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inl (by rw [hreL]; linarith [hp_re.1]))
  have Ebot := winding_horiz z.im p hs_bot
  have Etop := winding_horiz w.im p hs_top
  have Ergt := winding_vert w.re p hs_rgt
  have Elft := winding_vert_left z.re p hs_lft
  have hbTL : Complex.log ((↑z.re + ↑w.im * I) - p) - Complex.log (-((↑z.re + ↑w.im * I) - p))
      = ↑Real.pi * I := log_sub_log_neg_im_pos (by rw [him]; linarith [hp_im.2])
  have hbBL : Complex.log ((↑z.re + ↑z.im * I) - p) - Complex.log (-((↑z.re + ↑z.im * I) - p))
      = -(↑Real.pi * I) := log_sub_log_neg_im_neg (by rw [him]; linarith [hp_im.1])
  rw [show p - (↑z.re + ↑w.im * I) = -(((↑z.re + ↑w.im * I) - p)) by ring,
      show p - (↑z.re + ↑z.im * I) = -(((↑z.re + ↑z.im * I) - p)) by ring] at Elft
  simp only [rectBI]
  rw [Ebot, Etop, mul_comm I _, mul_comm I _, Ergt, Elft]
  linear_combination hbTL - hbBL
theorem rectBI_cif_eq {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w))
    (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => φ s / (s - p)) = 2 * ↑Real.pi * I * φ p := by
  rw [rectBI_cif hφ hzw_re hzw_im hp_re hp_im, rectBI_inv_eq_two_pi_I hp_re hp_im]
  ring
theorem kernel_residue {z w : ℂ} {x : ℝ} (hx : 0 < x) {β : ℂ}
    (hz0 : 0 < z.re) (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hβ_re : z.re < β.re ∧ β.re < w.re) (hβ_im : z.im < β.im ∧ β.im < w.im) :
    rectBI z w (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) / (s - β))
      = 2 * ↑Real.pi * I * ((x : ℂ) ^ (β + 1) / (β * (β + 1))) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hφ : DifferentiableOn ℂ (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))) (closedRect z w) := by
    intro s hs
    have hsre : 0 < s.re := by
      have hmem : s.re ∈ Set.Icc z.re w.re := by
        rw [← Set.uIcc_of_le hzw_re.le]; exact hs.1
      exact lt_of_lt_of_le hz0 hmem.1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
    have hs1 : s + 1 ≠ 0 := fun h => by
      have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith
    have hd : DifferentiableAt ℂ (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))) s := by
      apply DifferentiableAt.div
      · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
      · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
      · exact mul_ne_zero hs0 hs1
    exact hd.differentiableWithinAt
  exact rectBI_cif_eq hφ hzw_re hzw_im hβ_re hβ_im
end Salt.SW
end
end
section
open Complex DirichletCharacter ArithmeticFunction Filter Set Metric MeromorphicOn Function
  MeasureTheory
open scoped Topology
namespace Salt.SW
lemma norm_logDeriv_le_of_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖logDeriv (LFunction χ) s‖ ≤ 1 / (s.re - 1) + 1 := by
  set σ : ℝ := s.re with hσ
  have hσC : (1 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact h1
  have hbridge : -logDeriv (LFunction χ) s = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s :=
    (neg_logDeriv_LSeries_eq χ h1).symm.trans (neg_logDeriv_LSeries_eq_LSeries_twist χ h1)
  rw [← norm_neg, hbridge]
  have hSχ : Summable (fun n => ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖) :=
    summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ h1)
  have hSΛ : Summable (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσC
  have hΛre : ∀ n, ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖
      = (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re := by
    intro n
    rw [term_vonMangoldt_eq σ n, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))]
  have hSΛnorm : Summable (fun n => ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖) :=
    summable_norm_iff.mpr hSΛ
  have hterm_le : ∀ n, ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖
      ≤ ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, if_neg hn, if_neg hn, Complex.ofReal_re, ← hσ]
      have hχn : ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ ≤ ‖((fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ := by
        rw [Pi.mul_apply, norm_mul]
        have h := DirichletCharacter.norm_le_one χ (n : ZMod q)
        have hΛnn : (0 : ℝ) ≤ ‖((fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ := norm_nonneg _
        nlinarith only [h, hΛnn]
      gcongr
  calc ‖LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s‖
      ≤ ∑' n, ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖ := norm_tsum_le_tsum_norm hSχ
    _ ≤ ∑' n, ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := hSχ.tsum_le_tsum hterm_le hSΛnorm
    _ = (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re := by
        rw [show LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) = ∑' n, LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n from rfl,
          Complex.re_tsum hSΛ]
        exact tsum_congr hΛre
    _ ≤ 1 / (σ - 1) + 1 := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC]
        exact neg_logDeriv_zeta_le h1 h2
lemma norm_neg_logDeriv_le_shifted {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {T σ₀ w : ℝ}
    (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False)
    {s : ℂ} (hslb : σ₀ ≤ s.re) (hsub : s.re ≤ 2) (hsim : |s.im| ≤ T)
    (hLs : LFunction χ s ≠ 0) :
    ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
        + (Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6))
          / w := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c₀ : ℂ := 2 + (s.im : ℂ) * I with hc₀
  set M₀ : ℝ := 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) with hM₀
  set M₀T : ℝ := 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) with hM₀T
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtfnn : (0 : ℝ) ≤ Real.sqrt f := by linarith
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |s.im| := by linarith [abs_nonneg s.im]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrtf] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlogf] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hM₀TgeM₀ : M₀ ≤ M₀T := by
    rw [hM₀, hM₀T]
    have : |s.im| ≤ T := hsim
    gcongr
  have hM₀T1 : 1 ≤ M₀T := le_trans hM₀1 hM₀TgeM₀
  have hlog4M₀pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith)
  have hlog4M₀Tpos : 0 < Real.log (4 * M₀T) := Real.log_pos (by linarith)
  have hlog4mono : Real.log (4 * M₀) ≤ Real.log (4 * M₀T) :=
    Real.log_le_log (by linarith) (by linarith)
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, hident, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hf s.im
  have hsc : ‖s - c₀‖ ≤ 23 / 20 := by
    have hre : (s - c₀).re = s.re - 2 := by rw [hc₀]; simp
    have him : (s - c₀).im = 0 := by rw [hc₀]; simp
    have hnorm : ‖s - c₀‖ = |s.re - 2| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, show (0 : ℝ) ^ 2 = 0 by ring, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    have : (9 : ℝ) / 10 ≤ σ₀ := by linarith [hw]
    linarith
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c₀ (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z, (divisor (LFunction χ) (ball c₀ (3 / 2))) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have horder : analyticOrderAt (LFunction χ) ρ = (m ρ : ℕ∞) :=
      analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hρ hρball
    rw [hana32.divisor_apply hρball, horder]; simp
  have hsupp : (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)) ⊆ ↑Z := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρball : ρ ∈ ball c₀ (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hρ0 : LFunction χ ρ = 0 := by
      by_contra hne0
      apply hρ
      rw [hana32.divisor_apply hρball, (hana32 ρ hρball).analyticOrderAt_eq_zero.mpr hne0]; simp
    exact (mem_zeros_of_factorization hne_h hEqOn hρball hρ0).1
  have hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ; rw [hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c₀ (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c₀ (3 / 2)
      · exact le_of_eq
          (by rw [hana32.divisor_apply hu, hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c₀ (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c₀ (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf s.im
    have hcountJ := LFunction_zero_count_le χ hχ1 s.im (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc (∑ ρ ∈ Z, (m ρ : ℝ))
        = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hdist : ∀ ρ ∈ Z, w ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have hρ0 := (hZmem ρ hρ).2
    have hρre1 : ρ.re < 1 := by
      by_contra hc; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ0
    have hρim : |ρ.im| ≤ T + 2 := by
      have himdist : |ρ.im - s.im| ≤ 3 / 2 := by
        have h := Complex.abs_im_le_norm (ρ - c₀)
        have hival : (ρ - c₀).im = ρ.im - s.im := by
          rw [hc₀]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hival] at h
        have hb : ‖ρ - c₀‖ < 3 / 2 := by rw [← dist_eq_norm]; exact hρball
        linarith
      have hh1 := abs_le.mp himdist
      have hh2 := abs_le.mp hsim
      rw [abs_le]; constructor <;> linarith
    have hρre2 : ρ.re ≤ σ₀ - w := by
      by_contra hc
      exact hzf ρ hρ0 (le_of_lt (not_le.mp hc)) hρre1.le hρim
    have hre := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re] at hre
    have hgap : w ≤ s.re - ρ.re := by linarith
    calc w ≤ s.re - ρ.re := hgap
      _ = |s.re - ρ.re| := (abs_of_nonneg (by linarith)).symm
      _ ≤ ‖s - ρ‖ := hre
  have hnumbound := hnum s hsc hLs
  have hSumNorm : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) / w := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hd := hdist ρ hρ
          have hdpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hw hd
          rw [div_le_div_iff₀ hdpos hw]
          nlinarith only [hd, (Nat.cast_nonneg _ : 0 ≤ ↑(m ρ))]
      _ = (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by rw [Finset.sum_div]
  have hsplit : ‖logDeriv (LFunction χ) s‖
      ≤ ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        + ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by
    calc ‖logDeriv (LFunction χ) s‖
        = ‖(logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
            + ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcount' : (∑ ρ ∈ Z, (m ρ : ℝ)) / w ≤ (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
    rw [div_le_div_iff_of_pos_right hw]
    apply le_trans hcount
    rw [div_le_div_iff_of_pos_right h76]
    exact hlog4mono
  have hnum' : ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
      ≤ 120 * Real.log (4 * M₀T) := by
    calc ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ 120 * Real.log (4 * M₀) := hnumbound
      _ ≤ 120 * Real.log (4 * M₀T) := by linarith [hlog4mono]
  calc ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * M₀T) + (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
        linarith [hsplit, hnum', hSumNorm]
    _ ≤ 120 * Real.log (4 * M₀T) + (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
        linarith [hcount']
lemma rectBI_right_split {z w : ℂ} {F : ℂ → ℂ}
    (H : DifferentiableOn ℂ F (closedRect z w)) :
    I * (∫ v in z.im..w.im, F (w.re + v * I))
      = (∫ u in z.re..w.re, F (u + w.im * I)) - (∫ u in z.re..w.re, F (u + z.im * I))
        + I * (∫ v in z.im..w.im, F (z.re + v * I)) := by
  have h0 := rectBI_eq_zero_of_differentiableOn H
  rw [rectBI] at h0
  linear_combination h0
lemma integral_inv_sq_add {c : ℝ} (hc : 0 < c) :
    ∫ v : ℝ, (c ^ 2 + v ^ 2)⁻¹ = Real.pi / c := by
  have hcne : c ≠ 0 := hc.ne'
  have hpt : (fun v : ℝ => (c ^ 2 + v ^ 2)⁻¹) = fun v : ℝ => (c ^ 2)⁻¹ * (1 + (v / c) ^ 2)⁻¹ := by
    funext v
    rw [div_pow, ← mul_inv]
    congr 1
    field_simp
  have hcomp : (∫ v : ℝ, (1 + (v / c) ^ 2)⁻¹) = |c| • ∫ u : ℝ, (1 + u ^ 2)⁻¹ :=
    MeasureTheory.Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) c
  rw [hpt, MeasureTheory.integral_const_mul, hcomp, integral_univ_inv_one_add_sq,
    smul_eq_mul, abs_of_pos hc]
  field_simp
lemma psi1_eq_contour_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 ≤ x) {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ,
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I)) := by
  have hxC : (x : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
  rw [psi1_eq_integral_logDeriv χ hx hc]
  simp only [Complex.real_smul]
  rw [show (x : ℂ) * (↑(1 / (2 * Real.pi)) * ∫ t : ℝ,
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
          * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I) / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I)))
      = ↑(1 / (2 * Real.pi)) * ((x : ℂ) * ∫ t : ℝ,
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
          * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I) / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I))) by
      ring]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  have hre : (1 : ℝ) < ((c : ℂ) + (v : ℂ) * I).re := by simp; linarith
  rw [neg_logDeriv_LSeries_eq χ hre]
  rw [Complex.cpow_add ((c : ℂ) + (v : ℂ) * I) 1 hxC, Complex.cpow_one]
  ring
lemma tail_lorentzian_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ ≤ 2 / T := by
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h; rw [not_and_or, not_lt, not_le] at h; exact h
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro v hv hv'; simp only [Set.mem_Iic] at hv
    simp only [Set.mem_Ioi] at hv'; linarith
  have hInt : IntegrableOn (fun v : ℝ => (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
    (integrable_inv_c_sq_add_sq hc).integrableOn
  have hInt_Ioi : IntegrableOn (fun v : ℝ => v ^ (-2 : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hsubR : Set.Ioi T ⊆ (Set.Ioc (-T) T)ᶜ := by rw [hcompl]; exact Set.subset_union_right
  have hsubL : Set.Iic (-T) ⊆ (Set.Ioc (-T) T)ᶜ := by rw [hcompl]; exact Set.subset_union_left
  have hle_Ioi : ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ ≤ 1 / T := by
    calc ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹
        ≤ ∫ v in Set.Ioi T, v ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (hInt.mono_set hsubR) hInt_Ioi measurableSet_Ioi ?_
          intro v hv
          simp only [Set.mem_Ioi] at hv
          have hvpos : 0 < v := by linarith
          rw [Real.rpow_neg hvpos.le, Real.rpow_two, inv_le_inv₀ (by positivity) (by positivity)]
          linarith only [sq_nonneg c]
      _ = 1 / T := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hT, show (-2 : ℝ) + 1 = -1 by norm_num,
            Real.rpow_neg_one]
          field_simp
  have hle_Iic : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹ ≤ 1 / T := by
    have href : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹
        = ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by
      have h1 : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹
          = ∫ v in Set.Iic (-T), (fun u => (c ^ 2 + u ^ 2)⁻¹) (-v) := by
        refine setIntegral_congr_fun measurableSet_Iic (fun v _ => ?_)
        change (c ^ 2 + v ^ 2)⁻¹ = (c ^ 2 + (-v) ^ 2)⁻¹; rw [neg_sq]
      rw [h1, integral_comp_neg_Iic (-T) (fun u => (c ^ 2 + u ^ 2)⁻¹)]
      simp only [neg_neg]
    rw [href]; exact hle_Ioi
  calc ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹
      = ∫ v in Set.Iic (-T) ∪ Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by rw [hcompl]
    _ = (∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹) + ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by
        rw [setIntegral_union hdisj measurableSet_Ioi (hInt.mono_set hsubL) (hInt.mono_set hsubR)]
    _ ≤ 1 / T + 1 / T := add_le_add hle_Iic hle_Ioi
    _ = 2 / T := by ring
lemma contour_integrand_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    Integrable (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hcpos : (0 : ℝ) < c := by linarith
  have hLcont : Continuous (LFunction χ) := (differentiable_LFunction hχ1).continuous
  have hdL_ana : AnalyticOnNhd ℂ (deriv (LFunction χ)) univ :=
    ((differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ).deriv
  have hdLcont : Continuous (deriv (LFunction χ)) := continuousOn_univ.mp hdL_ana.continuousOn
  have hline : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  have hLne : ∀ v : ℝ, LFunction χ ((c : ℂ) + v * I) ≠ 0 := fun v =>
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith)
  have hdenne : ∀ v : ℝ, ((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1) ≠ 0 := fun v =>
    mul_ne_zero (s_ne_zero hcpos v) (s1_ne_zero hcpos v)
  have hFcont : Continuous (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))) := by
    apply Continuous.mul
    · apply Continuous.div
      · exact (by fun_prop : Continuous fun v : ℝ => ((c : ℂ) + v * I) + 1).const_cpow (Or.inl hxC)
      · fun_prop
      · exact hdenne
    · have hrw : (fun v : ℝ => -logDeriv (LFunction χ) ((c : ℂ) + v * I))
          = fun v : ℝ =>
            -(deriv (LFunction χ) ((c : ℂ) + v * I) / LFunction χ ((c : ℂ) + v * I)) := by
        funext v; rw [logDeriv_apply]
      rw [hrw]
      exact ((hdLcont.comp hline).div (hLcont.comp hline) hLne).neg
  refine (Integrable.mono'
    ((integrable_inv_c_sq_add_sq hcpos).const_mul (x ^ (c + 1) * (1 / (c - 1) + 1)))
    hFcont.aestronglyMeasurable ?_)
  filter_upwards with v
  have h1 : ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ = x ^ (c + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]; congr 1; simp
  have h2 : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
    norm_inv_denom_le hcpos v
  have hre_v : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
  have h3 : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ 1 / (c - 1) + 1 := by
    have hh := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
      (by rw [hre_v]; linarith) (by rw [hre_v]; linarith)
    rwa [hre_v] at hh
  have h3nn : (0 : ℝ) ≤ 1 / (c - 1) + 1 := by positivity
  have hxc1nn : (0 : ℝ) ≤ x ^ (c + 1) := by positivity
  calc ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
          * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))‖
      = ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
          * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ := by
        rw [norm_mul, norm_neg, norm_div, norm_inv, div_eq_mul_inv]
    _ ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (1 / (c - 1) + 1) := by rw [h1]; gcongr
    _ = x ^ (c + 1) * (1 / (c - 1) + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
set_option maxHeartbeats 1600000 in
theorem psi1_contour_shift {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {x : ℝ} (hx : 3 ≤ x) {T σ₀ w : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False) :
    ‖psi1Chi x χ‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀)
          * (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlogx1 : (1 : ℝ) < Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have hc1 : 1 < c := by
    have h : (0 : ℝ) < 1 / Real.log x := by positivity
    rw [hcdef]; linarith
  have hc2 : c < 2 := by
    have h : 1 / Real.log x < 1 := by rw [div_lt_one hlogxpos]; linarith
    rw [hcdef]; linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hc_sub : c - 1 = 1 / Real.log x := by rw [hcdef]; ring
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hσ₀c : σ₀ < c := by linarith
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) with hL4
  set B : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBdef
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hM₀T1 : (1 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) := by
    have hp1 : (30 : ℝ) ≤ 5 * (4 + T) := by linarith
    have hp2 : (30 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f := by
      calc (30 : ℝ) = 30 * 1 := by ring
        _ ≤ 5 * (4 + T) * Real.sqrt f := mul_le_mul hp1 hsqrtf1 (by norm_num) (by linarith)
    calc (1 : ℝ) ≤ 30 * 1 := by norm_num
      _ ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) :=
          mul_le_mul hp2 (by linarith) (by norm_num) (by linarith)
  have hL4nn : (0 : ℝ) ≤ L4 := by rw [hL4]; exact Real.log_nonneg (by nlinarith [hM₀T1])
  have h76 : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hBnn : (0 : ℝ) ≤ B := by rw [hBdef]; positivity
  have hLne_box : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → LFunction χ s ≠ 0 := by
    intro s hsl hsu hsi
    by_cases h1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h1
    · intro hs0; exact hzf s hs0 (by linarith) (not_le.mp h1).le (by linarith)
  set F : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * (-logDeriv (LFunction χ) s) with hF
  have hFnorm : ∀ s : ℂ, ‖F s‖
      = x ^ (s.re + 1) * ‖(s * (s + 1))⁻¹‖ * ‖logDeriv (LFunction χ) s‖ := by
    intro s
    simp only [hF]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.add_re,
      Complex.one_re, div_eq_mul_inv, ← norm_inv]
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hdL_diff : Differentiable ℂ (deriv (LFunction χ)) :=
    differentiableOn_univ.mp hana_univ.deriv.differentiableOn
  have hlogD_diff : ∀ s : ℂ, LFunction χ s ≠ 0 →
      DifferentiableAt ℂ (fun z => -logDeriv (LFunction χ) z) s := by
    intro s hs
    have hrw : (fun z => -logDeriv (LFunction χ) z)
        = fun z => -(deriv (LFunction χ) z / LFunction χ z) := by
      funext z; rw [logDeriv_apply]
    rw [hrw]
    exact (((hdL_diff s).div ((differentiable_LFunction hχ1) s) hs)).neg
  set zc : ℂ := (σ₀ : ℂ) - (T : ℂ) * I with hzc
  set wc : ℂ := (c : ℂ) + (T : ℂ) * I with hwc
  have hzc_re : zc.re = σ₀ := by rw [hzc]; simp
  have hzc_im : zc.im = -T := by rw [hzc]; simp
  have hwc_re : wc.re = c := by rw [hwc]; simp
  have hwc_im : wc.im = T := by rw [hwc]; simp
  have hFana : DifferentiableOn ℂ F (closedRect zc wc) := by
    intro s hs
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm] at hs
    rw [Set.uIcc_of_le hσ₀c.le] at hs
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hsre, hsim⟩ := hs
    simp only [Set.mem_Icc] at hsre hsim
    have hsim' : |s.im| ≤ T := by rw [abs_le]; exact ⟨hsim.1, hsim.2⟩
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre; linarith [hsre.1]
    have hs1 : s + 1 ≠ 0 := fun h => by
      have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hsre.1]
    have hLs : LFunction χ s ≠ 0 := hLne_box s hsre.1 hsre.2 hsim'
    have hker : DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
      apply DifferentiableAt.div
      · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
      · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
      · exact mul_ne_zero hs0 hs1
    have hFs : DifferentiableAt ℂ F s := by
      rw [hF]; exact hker.mul (hlogD_diff s hLs)
    exact hFs.differentiableWithinAt
  have hgour := rectBI_right_split hFana
  rw [hzc_re, hzc_im, hwc_re, hwc_im] at hgour
  set RIGHT : ℂ := ∫ v in (-T)..T, F ((c : ℂ) + v * I) with hRIGHT
  set TOPI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I) with hTOPI
  set BOTI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) with hBOTI
  set LEFT : ℂ := ∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I) with hLEFT
  have hRnorm : ‖RIGHT‖ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
    have heq : ‖RIGHT‖ = ‖TOPI - BOTI + I * LEFT‖ := by
      rw [← hgour, norm_mul, Complex.norm_I, one_mul]
    rw [heq]
    calc ‖TOPI - BOTI + I * LEFT‖
        ≤ ‖TOPI - BOTI‖ + ‖I * LEFT‖ := norm_add_le _ _
      _ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le TOPI BOTI]
  have hFint : Integrable (fun v : ℝ => F ((c : ℂ) + v * I)) := by
    simp only [hF]; exact contour_integrand_integrable χ hχ1 hx1 hc1 hc2.le
  have hbridge : psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    rw [psi1_eq_contour_integral χ hx1 hc1]
  have htrunc : (∫ v : ℝ, F ((c : ℂ) + v * I))
      = RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I) := by
    rw [hRIGHT, intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
      integral_add_compl measurableSet_Ioc hFint]
  set Cbnd : ℝ := x ^ (c + 1) * B / T ^ 2 with hCbnd
  have hTpos : (0 : ℝ) < T := by linarith
  have hxc1pos : (0 : ℝ) < x ^ (c + 1) := by positivity
  have hCbnd_nn : (0 : ℝ) ≤ Cbnd := by rw [hCbnd]; positivity
  have hhoriz : ∀ (τ : ℝ), |τ| = T → ∀ u ∈ Set.uIoc σ₀ c, ‖F ((u : ℂ) + (τ : ℂ) * I)‖ ≤ Cbnd := by
    intro τ hτ u hu
    rw [Set.uIoc_of_le hσ₀c.le, Set.mem_Ioc] at hu
    have hsre : ((u : ℂ) + (τ : ℂ) * I).re = u := by simp
    have hsim : ((u : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hupos : (0 : ℝ) < u := by linarith [hu.1, hσ₀gt]
    have hLs : LFunction χ ((u : ℂ) + (τ : ℂ) * I) ≠ 0 :=
      hLne_box _ (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2]) (by rw [hsim, hτ])
    have hlogb : ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
      rw [hBdef, hL4]
      exact norm_neg_logDeriv_le_shifted χ hχ hf hw hσ₀w hzf (s := (u : ℂ) + (τ : ℂ) * I)
        (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2]) (by rw [hsim, hτ]) hLs
    have hden : ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖ ≤ (u ^ 2 + τ ^ 2)⁻¹ :=
      norm_inv_denom_le hupos τ
    have hττ : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
    have hxexp : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])
    have hinvle : (u ^ 2 + τ ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hττ, sq_nonneg u])
    rw [hFnorm, hsre]
    calc x ^ (u + 1) * ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖
            * ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (u + 1) * (u ^ 2 + τ ^ 2)⁻¹ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
            (norm_nonneg _) (by positivity)
      _ ≤ x ^ (c + 1) * (T ^ 2)⁻¹ * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp hinvle (by positivity) (by positivity)) hBnn
      _ = Cbnd := by rw [hCbnd]; ring
  have hTOPb : ‖TOPI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hTOPI]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz T (abs_of_pos hTpos))
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hBOTb : ‖BOTI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hBOTI]
    have hnegT : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz (-T) hnegT)
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hLEFTb : ‖LEFT‖ ≤ B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    rw [hLEFT]
    have hg_int : Integrable (fun v : ℝ => B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹) :=
      (integrable_inv_c_sq_add_sq hσ₀pos).const_mul _
    have hre : ∀ v : ℝ, ((σ₀ : ℂ) + v * I).re = σ₀ := fun v => by simp
    have him : ∀ v : ℝ, ((σ₀ : ℂ) + v * I).im = v := fun v => by simp
    have hmapsto : Set.MapsTo (fun v : ℝ => (σ₀ : ℂ) + v * I) (Set.uIcc (-T) T)
        (closedRect zc wc) := by
      intro v hv
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T), Set.mem_Icc] at hv
      rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm,
        Set.uIcc_of_le hσ₀c.le, Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)]
      refine ⟨?_, ?_⟩
      · rw [Set.mem_Icc, hre v]; exact ⟨le_refl σ₀, hσ₀c.le⟩
      · rw [Set.mem_Icc, him v]; exact hv
    have hFleft_ii : IntervalIntegrable (fun v : ℝ => F ((σ₀ : ℂ) + v * I)) volume (-T) T :=
      (hFana.continuousOn.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        hmapsto).intervalIntegrable
    have hgnn : ∀ v : ℝ, (0 : ℝ) ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
      fun v => mul_nonneg (mul_nonneg hBnn (by positivity)) (by positivity)
    have hpt : ∀ v ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + v * I)‖ ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
      intro v hv
      simp only [Set.mem_Icc] at hv
      have hvT : |v| ≤ T := by rw [abs_le]; exact ⟨hv.1, hv.2⟩
      have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
      have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
      have hLs : LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 :=
        hLne_box _ hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT)
      have hlogb : ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖ ≤ B := by
        rw [hBdef, hL4]
        exact norm_neg_logDeriv_le_shifted χ hχ hf hw hσ₀w hzf (s := (σ₀ : ℂ) + v * I)
          hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT) hLs
      have hden : ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖ ≤ (σ₀ ^ 2 + v ^ 2)⁻¹ :=
        norm_inv_denom_le hσ₀pos v
      rw [hFnorm, hsre]
      calc x ^ (σ₀ + 1) * ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖
              * ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖
          ≤ x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
              (norm_nonneg _) (by positivity)
        _ = B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by ring
    calc ‖∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I)‖
        ≤ ∫ v in (-T)..T, ‖F ((σ₀ : ℂ) + v * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-T)..T, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            hFleft_ii.norm hg_int.intervalIntegrable hpt
      _ ≤ ∫ v : ℝ, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T)]
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hgnn)
      _ = B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [integral_const_mul, integral_inv_sq_add hσ₀pos]
  have hcompl_meas : MeasurableSet (Set.Ioc (-T) T)ᶜ := measurableSet_Ioc.compl
  have hTAILb : ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
    have hFint_on : IntegrableOn (fun v : ℝ => F ((c : ℂ) + v * I)) (Set.Ioc (-T) T)ᶜ :=
      hFint.integrableOn
    have hg_int : IntegrableOn
        (fun v : ℝ => (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
      ((integrable_inv_c_sq_add_sq hcpos).const_mul _).integrableOn
    calc ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
        ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, ‖F ((c : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by
          refine setIntegral_mono_on hFint_on.norm hg_int hcompl_meas ?_
          intro v _
          have hsre : ((c : ℂ) + v * I).re = c := by simp
          have hLs : LFunction χ ((c : ℂ) + v * I) ≠ 0 :=
            LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hsre]; linarith)
          have hlogb : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ Real.log x + 1 := by
            have hle := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
              (by rw [hsre]; exact hc1) (by rw [hsre]; linarith)
            rw [hsre, hc_sub, one_div_one_div] at hle
            exact hle
          have hden : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
            norm_inv_denom_le hcpos v
          rw [hFnorm, hsre]
          calc x ^ (c + 1) * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
                  * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖
              ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (Real.log x + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
                  (norm_nonneg _) (by positivity)
            _ = (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
      _ = (Real.log x + 1) * x ^ (c + 1) * ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ := by
          rw [integral_const_mul]
      _ ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (tail_lorentzian_le hcpos hTpos)
            (by positivity)
  have hcombine : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
      ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    have hstep : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
      linarith [hTOPb, hBOTb, hLEFTb]
    calc ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := hstep
      _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [hCbnd]; ring
  rw [hbridge, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [htrunc]
  calc ‖RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ ‖RIGHT‖ + ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖ := norm_add_le _ _
    _ ≤ (2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀))
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
        have h1 : ‖RIGHT‖
            ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) :=
          le_trans hRnorm hcombine
        linarith [h1, hTAILb]
    _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀)
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by ring
end Salt.SW
end
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma mem_zeros_of_factorization_gen {F h : ℂ → ℂ} {c : ℂ} {r : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn F (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρball : ρ ∈ ball c r) (hρ0 : F ρ = 0) :
    ρ ∈ Z ∧ 1 ≤ m ρ := by
  have hval : F ρ = (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) * h ρ := hEqOn hρball
  rw [hρ0] at hval
  have hhρ : h ρ ≠ 0 := hne_h ρ hρball
  have hP0 : (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) = 0 :=
    (mul_eq_zero.mp hval.symm).resolve_right hhρ
  rw [Finset.prod_eq_zero_iff] at hP0
  obtain ⟨ρ', hρ'Z, hpow⟩ := hP0
  rw [pow_eq_zero_iff'] at hpow
  obtain ⟨hsub, hm⟩ := hpow
  have hρeq : ρ = ρ' := by rwa [sub_eq_zero] at hsub
  subst hρeq
  exact ⟨hρ'Z, Nat.one_le_iff_ne_zero.mpr hm⟩
lemma log_4M0zeta_le_self (t₀ : ℝ) :
    Real.log (4 * M0zeta t₀) ≤ 9 * Real.log (|t₀| + 2) := by
  have hx : (0 : ℝ) ≤ |t₀| := abs_nonneg t₀
  have hbound4 : 4 * M0zeta t₀ ≤ 100 * (|t₀| + 2) ^ 2 := by rw [M0zeta]; nlinarith [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta t₀ := by have := one_le_M0zeta t₀; linarith
  have hlog2le : Real.log 2 ≤ Real.log (|t₀| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|t₀| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta t₀) ≤ Real.log (100 * (|t₀| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|t₀| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|t₀| + 2) := by linarith [hlog100]
theorem zeta_neg_re_logDeriv_le_keep {ρ : ℂ} (hρ0 : riemannZeta ρ = 0)
    (hβlt : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {σ : ℝ} (h1 : 1 < σ) (h2 : σ < 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + (ρ.im : ℂ) * I) - 1)).re + 1080 * Real.log (|ρ.im| + 2)
        - 1 / (σ - ρ.re) := by
  set γ : ℝ := ρ.im with hγ
  set s : ℂ := (σ : ℂ) + (γ : ℂ) * I with hs
  set c : ℂ := 2 + (γ : ℂ) * I with hc
  have hsre : s.re = σ := by rw [hs]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (by norm_num) hz
  obtain ⟨Z, m, h, hmemb, -, hne_h, hEqOn, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta γ) (Zc_center_lower γ)
      hsphere74 hsphere32
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hs, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]; exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hre := neg_re_logDeriv_le (hnum s hscnorm hZcs)
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hβ1; norm_num at hβ1
  have hZcρ : Zc ρ = 0 := by rw [Zc_eq_of_ne hρ1, hρ0, mul_zero]
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hc, hγ]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization_gen hne_h hEqOn hρball hZcρ
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : Zc ρ' = 0 := (hmemb ρ' hρ').2
    have hρ'1 : ρ' ≠ 1 := fun h => by rw [h, Zc_one] at hρ'0; exact one_ne_zero hρ'0
    have hζρ' : riemannZeta ρ' = 0 := by
      rw [Zc_eq_of_ne hρ'1] at hρ'0
      exact (mul_eq_zero.mp hρ'0).resolve_left (sub_ne_zero.mpr hρ'1)
    have hlt : ρ'.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ'
    rw [Complex.sub_re]; linarith [hσC]
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hs, hγ]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hterm_re : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hsingle : (m ρ : ℝ) * (1 / (s - ρ)).re ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.single_le_sum (term_re_nonneg m hpos) hρZ
  have hlow : 1 / (σ - ρ.re) ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    have hm1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have hnn : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    have h3 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by rw [hterm_re]; nlinarith
    linarith [h3, hsingle]
  have hcollapse : 120 * Real.log (4 * M0zeta γ) ≤ 1080 * Real.log (|γ| + 2) := by
    linarith [log_4M0zeta_le_self γ]
  rw [hsplit]
  linarith [hre, hlow, hcollapse]
theorem zeta_zero_free_strip :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → |ρ.im| ≤ 1 → ρ.re ≤ 1 - ε₀ := by
  have hZne : riemannZetaZeros.Nonempty := by
    refine ⟨-2, ?_⟩
    rw [mem_riemannZetaZeros]
    have h := riemannZeta_neg_two_mul_nat_add_one 0
    simpa using h
  set L₀ : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1 with hL₀
  have hL₀compact : IsCompact L₀ :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hL₀ne : L₀.Nonempty := (Set.nonempty_Icc.mpr (by norm_num)).image _
  have hpos : ∀ x ∈ L₀, 0 < infDist x riemannZetaZeros := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := hx
    have hxre : ((1 : ℂ) + (t : ℂ) * I).re = 1 := by simp
    have hne : (1 : ℂ) + (t : ℂ) * I ∉ riemannZetaZeros := by
      rw [mem_riemannZetaZeros]
      exact riemannZeta_ne_zero_of_one_le_re (le_of_eq hxre.symm)
    exact (isClosed_riemannZetaZeros.notMem_iff_infDist_pos hZne).mp hne
  obtain ⟨x₀, hx₀L, hx₀min⟩ := hL₀compact.exists_isMinOn hL₀ne
    (continuous_infDist_pt (s := riemannZetaZeros)).continuousOn
  refine ⟨infDist x₀ riemannZetaZeros, hpos x₀ hx₀L, ?_⟩
  intro ρ hρ0 hγ
  have hρZ : ρ ∈ riemannZetaZeros := mem_riemannZetaZeros.mpr hρ0
  have hxL : (1 : ℂ) + (ρ.im : ℂ) * I ∈ L₀ := ⟨ρ.im, Set.mem_Icc.mpr (abs_le.mp hγ), rfl⟩
  have hmin : infDist x₀ riemannZetaZeros ≤ infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros :=
    isMinOn_iff.mp hx₀min _ hxL
  have hle : infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros
      ≤ dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ := infDist_le_dist_of_mem hρZ
  have hρre : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ0
  have hdist : dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ = 1 - ρ.re := by
    rw [Complex.dist_eq]
    have hsub : ((1 : ℂ) + (ρ.im : ℂ) * I) - ρ = ((1 - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ.re)]
  rw [hdist] at hle
  linarith [hmin, hle]
set_option maxHeartbeats 800000 in
theorem zeta_zero_free_region :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
      ρ.re ≤ 1 - c₃ / Real.log (|ρ.im| + 2) := by
  obtain ⟨ε₀, hε₀pos, hstrip⟩ := zeta_zero_free_strip
  refine ⟨min (1 / 75712) (ε₀ * Real.log 2),
    lt_min (by norm_num) (mul_pos hε₀pos (Real.log_pos (by norm_num))), ?_⟩
  intro ρ hzero hre
  set c₃ : ℝ := min (1 / 75712) (ε₀ * Real.log 2) with hc₃
  set Lv : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have hLlog2 : Real.log 2 ≤ Lv := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg ρ.im])
  have hLpos : 0 < Lv := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLlog2
  have hβ1 : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hzero
  rcases le_or_gt 1 |ρ.im| with hγ1 | hγ1
  ·
    have hL1 : (1 : ℝ) ≤ Lv := by
      rw [hLdef]
      have hexp : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h3 : (1 : ℝ) ≤ Real.log 3 := le_log_of_exp_le hexp
      exact le_trans h3 (Real.log_le_log (by norm_num) (by linarith [hγ1]))
    rcases le_or_gt ρ.re (1 / 2) with hβ | hβ
    ·
      have hc₃Lv : c₃ / Lv ≤ 1 / 2 := by
        have hc1 : c₃ ≤ 1 / 75712 := min_le_left _ _
        rw [div_le_iff₀ hLpos]; nlinarith [hL1, hc1]
      linarith [hβ, hc₃Lv]
    ·
      set dd : ℝ := 1 / 10816 with hdddef
      have hddpos : (0 : ℝ) < dd := by norm_num
      have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
      set σ : ℝ := 1 + dd / Lv with hσdef
      have hddL : dd / Lv ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith [hL1, hddpos]
      have hσ1 : 1 < σ := by
        rw [hσdef]; have : 0 < dd / Lv := div_pos hddpos hLpos; linarith
      have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
      have h341 := three_four_one_logDeriv (1 : DirichletCharacter ℂ 1) hσ1 ρ.im
      rw [show ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 from one_pow 2] at h341
      set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
      set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
      have hσ0C : (1 : ℝ) < ((σ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
      have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
      have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
      rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ0C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ1C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ2C] at h341
      simp only [LFunction_modOne_eq] at h341
      have hA0 : (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
        rw [logDeriv_apply, ← neg_div]; exact neg_logDeriv_zeta_le hσ1 hσ2.le
      have hA1 : (-logDeriv riemannZeta s1).re
          ≤ (1 / (s1 - 1)).re + 1080 * Real.log (|ρ.im| + 2) - 1 / (σ - ρ.re) := by
        have h := zeta_neg_re_logDeriv_le_keep hzero hβ hβ1 hσ1 hσ2
        rw [← hs1def] at h; exact h
      have hA2 : (-logDeriv riemannZeta s2).re
          ≤ (1 / (s2 - 1)).re + 1080 * Real.log (|ρ.im| + 2) := by
        have h := zeta_neg_re_logDeriv_le hσ1 hσ2.le (γ := ρ.im)
        rw [← hs2def] at h; exact h
      have hP1 : (1 / (s1 - 1)).re ≤ 1 := by
        have him : (s1 - 1).im = ρ.im := by
          rw [hs1def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s1 - 1‖ := by
          have h := Complex.abs_im_le_norm (s1 - 1); rw [him] at h; linarith [hγ1]
        calc (1 / (s1 - 1)).re ≤ ‖1 / (s1 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s1 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s1 - 1‖)]; exact hn
      have hP2 : (1 / (s2 - 1)).re ≤ 1 := by
        have him : (s2 - 1).im = 2 * ρ.im := by
          rw [hs2def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s2 - 1‖ := by
          have h := Complex.abs_im_le_norm (s2 - 1); rw [him] at h
          have h2 : (2 : ℝ) * |ρ.im| = |2 * ρ.im| := by rw [abs_mul]; norm_num
          nlinarith [hγ1, h, h2, abs_nonneg (2 * ρ.im)]
        calc (1 / (s2 - 1)).re ≤ ‖1 / (s2 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s2 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s2 - 1‖)]; exact hn
      have e8 : (8 : ℝ) ≤ 8 * Lv := by nlinarith [hL1]
      have key : 4 * (1 / (σ - ρ.re)) ≤ 3 * (1 / (σ - 1)) + 5408 * Lv := by
        linarith [h341, hA0, hA1, hA2, hP1, hP2, e8, hLdef]
      have hchain' : 4 / (dd / Lv + (1 - ρ.re)) ≤ 3 / (dd / Lv) + 5408 * Lv := by
        rw [mul_one_div, mul_one_div] at key
        have e1 : σ - ρ.re = dd / Lv + (1 - ρ.re) := by rw [hσdef]; ring
        have e2 : σ - 1 = dd / Lv := by rw [hσdef]; ring
        rw [e1, e2] at key; exact key
      have hCdd : (5408 : ℝ) * dd = 1 / 2 := by rw [hdddef]; norm_num
      have hext := zero_free_extraction hLpos hddpos hCdd hβ1 hchain'
      have hfin : c₃ / Lv ≤ dd / (7 * Lv) := by
        rw [show dd / (7 * Lv) = dd / 7 / Lv from (div_div dd 7 Lv).symm,
            div_le_div_iff_of_pos_right hLpos]
        have hval : dd / 7 = 1 / 75712 := by rw [hdddef]; norm_num
        rw [hval]; exact min_le_left _ _
      linarith [hext, hfin]
  ·
    have hst := hstrip hzero (le_of_lt hγ1)
    have hc₃le : c₃ ≤ ε₀ * Lv :=
      le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hLlog2 hε₀pos.le)
    have hc₃Lv : c₃ / Lv ≤ ε₀ := by rw [div_le_iff₀ hLpos]; linarith [hc₃le]
    linarith [hst, hc₃Lv]
end Salt.SW
end
section
open Complex DirichletCharacter ArithmeticFunction Filter Set Metric MeromorphicOn Function
  MeasureTheory
open scoped Topology
namespace Salt.SW
lemma norm_logDeriv_le_of_ball_dist {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {T σ₀ w : ℝ}
    (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w)
    {s : ℂ} (hslb : σ₀ ≤ s.re) (hsub : s.re ≤ 2) (hsim : |s.im| ≤ T)
    (hLs : LFunction χ s ≠ 0)
    (hdist : ∀ ρ : ℂ, LFunction χ ρ = 0 →
      ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) → w ≤ ‖s - ρ‖) :
    ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
        + (Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6))
          / w := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c₀ : ℂ := 2 + (s.im : ℂ) * I with hc₀
  set M₀ : ℝ := 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) with hM₀
  set M₀T : ℝ := 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) with hM₀T
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtfnn : (0 : ℝ) ≤ Real.sqrt f := by linarith
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |s.im| := by linarith [abs_nonneg s.im]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrtf] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlogf] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hM₀TgeM₀ : M₀ ≤ M₀T := by
    rw [hM₀, hM₀T]
    have : |s.im| ≤ T := hsim
    gcongr
  have hM₀T1 : 1 ≤ M₀T := le_trans hM₀1 hM₀TgeM₀
  have hlog4M₀pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith)
  have hlog4M₀Tpos : 0 < Real.log (4 * M₀T) := Real.log_pos (by linarith)
  have hlog4mono : Real.log (4 * M₀) ≤ Real.log (4 * M₀T) :=
    Real.log_le_log (by linarith) (by linarith)
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, hident, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hf s.im
  have hsc : ‖s - c₀‖ ≤ 23 / 20 := by
    have hre : (s - c₀).re = s.re - 2 := by rw [hc₀]; simp
    have him : (s - c₀).im = 0 := by rw [hc₀]; simp
    have hnorm : ‖s - c₀‖ = |s.re - 2| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, show (0 : ℝ) ^ 2 = 0 by ring, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    have : (9 : ℝ) / 10 ≤ σ₀ := by linarith [hw]
    linarith
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c₀ (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z, (divisor (LFunction χ) (ball c₀ (3 / 2))) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have horder : analyticOrderAt (LFunction χ) ρ = (m ρ : ℕ∞) :=
      analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hρ hρball
    rw [hana32.divisor_apply hρball, horder]; simp
  have hsupp : (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)) ⊆ ↑Z := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρball : ρ ∈ ball c₀ (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hρ0 : LFunction χ ρ = 0 := by
      by_contra hne0
      apply hρ
      rw [hana32.divisor_apply hρball, (hana32 ρ hρball).analyticOrderAt_eq_zero.mpr hne0]; simp
    exact (mem_zeros_of_factorization hne_h hEqOn hρball hρ0).1
  have hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ; rw [hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c₀ (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c₀ (3 / 2)
      · exact le_of_eq
          (by rw [hana32.divisor_apply hu, hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c₀ (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c₀ (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf s.im
    have hcountJ := LFunction_zero_count_le χ hχ1 s.im (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc (∑ ρ ∈ Z, (m ρ : ℝ))
        = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hdist' : ∀ ρ ∈ Z, w ≤ ‖s - ρ‖ :=
    fun ρ hρ => hdist ρ (hZmem ρ hρ).2 (hZmem ρ hρ).1
  have hnumbound := hnum s hsc hLs
  have hSumNorm : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) / w := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hd := hdist' ρ hρ
          have hdpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hw hd
          rw [div_le_div_iff₀ hdpos hw]
          nlinarith only [hd, (Nat.cast_nonneg _ : 0 ≤ ↑(m ρ))]
      _ = (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by rw [Finset.sum_div]
  have hsplit : ‖logDeriv (LFunction χ) s‖
      ≤ ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        + ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by
    calc ‖logDeriv (LFunction χ) s‖
        = ‖(logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
            + ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcount' : (∑ ρ ∈ Z, (m ρ : ℝ)) / w ≤ (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
    rw [div_le_div_iff_of_pos_right hw]
    apply le_trans hcount
    rw [div_le_div_iff_of_pos_right h76]
    exact hlog4mono
  have hnum' : ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
      ≤ 120 * Real.log (4 * M₀T) := by
    calc ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ 120 * Real.log (4 * M₀) := hnumbound
      _ ≤ 120 * Real.log (4 * M₀T) := by linarith [hlog4mono]
  calc ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * M₀T) + (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
        linarith [hsplit, hnum', hSumNorm]
    _ ≤ 120 * Real.log (4 * M₀T) + (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
        linarith [hcount']
lemma rectBI_sub_of_edge_eq {z w : ℂ} {F A B : ℂ → ℂ}
    (hA_bot : IntervalIntegrable (fun x : ℝ => A (↑x + ↑z.im * I)) volume z.re w.re)
    (hA_top : IntervalIntegrable (fun x : ℝ => A (↑x + ↑w.im * I)) volume z.re w.re)
    (hA_rgt : IntervalIntegrable (fun y : ℝ => A (↑w.re + ↑y * I)) volume z.im w.im)
    (hA_lft : IntervalIntegrable (fun y : ℝ => A (↑z.re + ↑y * I)) volume z.im w.im)
    (hB_bot : IntervalIntegrable (fun x : ℝ => B (↑x + ↑z.im * I)) volume z.re w.re)
    (hB_top : IntervalIntegrable (fun x : ℝ => B (↑x + ↑w.im * I)) volume z.re w.re)
    (hB_rgt : IntervalIntegrable (fun y : ℝ => B (↑w.re + ↑y * I)) volume z.im w.im)
    (hB_lft : IntervalIntegrable (fun y : ℝ => B (↑z.re + ↑y * I)) volume z.im w.im)
    (hbot : Set.EqOn (fun x : ℝ => F (↑x + ↑z.im * I))
      (fun x : ℝ => A (↑x + ↑z.im * I) - B (↑x + ↑z.im * I)) (Set.uIcc z.re w.re))
    (htop : Set.EqOn (fun x : ℝ => F (↑x + ↑w.im * I))
      (fun x : ℝ => A (↑x + ↑w.im * I) - B (↑x + ↑w.im * I)) (Set.uIcc z.re w.re))
    (hrgt : Set.EqOn (fun y : ℝ => F (↑w.re + ↑y * I))
      (fun y : ℝ => A (↑w.re + ↑y * I) - B (↑w.re + ↑y * I)) (Set.uIcc z.im w.im))
    (hlft : Set.EqOn (fun y : ℝ => F (↑z.re + ↑y * I))
      (fun y : ℝ => A (↑z.re + ↑y * I) - B (↑z.re + ↑y * I)) (Set.uIcc z.im w.im)) :
    rectBI z w F = rectBI z w A - rectBI z w B := by
  simp only [rectBI]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
      intervalIntegral.integral_congr hrgt, intervalIntegral.integral_congr hlft,
      intervalIntegral.integral_sub hA_bot hB_bot, intervalIntegral.integral_sub hA_top hB_top,
      intervalIntegral.integral_sub hA_rgt hB_rgt, intervalIntegral.integral_sub hA_lft hB_lft]
  ring
set_option maxHeartbeats 1600000 in
theorem psi1_contour_shift_exceptional {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {x : ℝ} (hx : 3 ≤ x) {T σ₀ w β₁ : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1)
    (hβsep : σ₀ + w ≤ β₁) (hβ1 : β₁ < 1)
    (hβ_simple : analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 →
      ρ = (β₁ : ℂ)) :
    ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀)
          * (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlogx1 : (1 : ℝ) < Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have hc1 : 1 < c := by
    have h : (0 : ℝ) < 1 / Real.log x := by positivity
    rw [hcdef]; linarith
  have hc2 : c < 2 := by
    have h : 1 / Real.log x < 1 := by rw [div_lt_one hlogxpos]; linarith
    rw [hcdef]; linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hc_sub : c - 1 = 1 / Real.log x := by rw [hcdef]; ring
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hσ₀c : σ₀ < c := lt_trans hσ₀1 hc1
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) with hL4
  set B : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBdef
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hM₀T1 : (1 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) := by
    have hp1 : (30 : ℝ) ≤ 5 * (4 + T) := by linarith
    have hp2 : (30 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f := by
      calc (30 : ℝ) = 30 * 1 := by ring
        _ ≤ 5 * (4 + T) * Real.sqrt f := mul_le_mul hp1 hsqrtf1 (by norm_num) (by linarith)
    calc (1 : ℝ) ≤ 30 * 1 := by norm_num
      _ ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) :=
          mul_le_mul hp2 (by linarith) (by norm_num) (by linarith)
  have hL4nn : (0 : ℝ) ≤ L4 := by rw [hL4]; exact Real.log_nonneg (by nlinarith [hM₀T1])
  have h76 : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hBnn : (0 : ℝ) ≤ B := by rw [hBdef]; positivity
  have hwT : w ≤ T := by linarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hana_β : AnalyticAt ℂ (LFunction χ) (β₁ : ℂ) :=
    ((differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
  obtain ⟨hfac, hfac_ana, hfac_ne, hfac_eq⟩ :=
    (hana_β.analyticOrderAt_eq_natCast (n := 1)).mp (by exact_mod_cast hβ_simple)
  set G : ℂ → ℂ := fun s => -logDeriv (LFunction χ) s + 1 / (s - (β₁ : ℂ)) with hG
  set Gtrue : ℂ → ℂ := Function.update G (β₁ : ℂ) (-logDeriv hfac (β₁ : ℂ)) with hGtrue
  have hGtrue_β : DifferentiableAt ℂ Gtrue (β₁ : ℂ) := by
    have hh_diff : DifferentiableAt ℂ (fun s => -logDeriv hfac s) (β₁ : ℂ) := by
      simp only [logDeriv_apply]
      exact ((hfac_ana.deriv.differentiableAt).div hfac_ana.differentiableAt hfac_ne).neg
    have hpunct : ∀ᶠ z in 𝓝 (β₁ : ℂ), z ≠ (β₁ : ℂ) → G z = -logDeriv hfac z := by
      obtain ⟨U, hU_eq, hU_open, hβU⟩ := _root_.eventually_nhds_iff.mp hfac_eq
      have hh_ne_nhds : ∀ᶠ z in 𝓝 (β₁ : ℂ), hfac z ≠ 0 :=
        hfac_ana.continuousAt.eventually_ne hfac_ne
      obtain ⟨V, hV_ne, hV_open, hβV⟩ := _root_.eventually_nhds_iff.mp hh_ne_nhds
      obtain ⟨W, hW_ana, hW_open, hβW⟩ :=
        _root_.eventually_nhds_iff.mp hfac_ana.eventually_analyticAt
      refine _root_.eventually_nhds_iff.mpr
        ⟨U ∩ V ∩ W, ?_, (hU_open.inter hV_open).inter hW_open, ⟨⟨hβU, hβV⟩, hβW⟩⟩
      intro z hz hzβ
      have hz_ne : hfac z ≠ 0 := hV_ne z hz.1.2
      have hz_diff : DifferentiableAt ℂ hfac z := (hW_ana z hz.2).differentiableAt
      have hzβ' : z - (β₁ : ℂ) ≠ 0 := sub_ne_zero.mpr hzβ
      have hlocal : LFunction χ =ᶠ[𝓝 z] (fun w => (w - (β₁ : ℂ)) * hfac w) := by
        filter_upwards [((hU_open.inter hV_open).inter hW_open).mem_nhds hz] with w hw
        have := hU_eq w hw.1.1; rw [this, pow_one, smul_eq_mul]
      have hlogL : logDeriv (LFunction χ) z = logDeriv (fun w => (w - (β₁ : ℂ)) * hfac w) z := by
        rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => w - (β₁ : ℂ)) z := differentiableAt_id.sub_const _
      have hmul : logDeriv (fun w => (w - (β₁ : ℂ)) * hfac w) z
          = logDeriv (fun w : ℂ => w - (β₁ : ℂ)) z + logDeriv hfac z :=
        logDeriv_mul z hzβ' hz_ne hd1 hz_diff
      have hlin : logDeriv (fun w : ℂ => w - (β₁ : ℂ)) z = 1 / (z - (β₁ : ℂ)) := by
        rw [logDeriv_apply, deriv_sub_const]; simp
      rw [hG]; simp only; rw [hlogL, hmul, hlin]; ring
    have hev : Gtrue =ᶠ[𝓝 (β₁ : ℂ)] (fun s => -logDeriv hfac s) := by
      filter_upwards [hpunct] with z hz
      by_cases hzβ : z = (β₁ : ℂ)
      · rw [hzβ, hGtrue, Function.update_self]
      · rw [hGtrue, Function.update_of_ne hzβ]; exact hz hzβ
    exact hh_diff.congr_of_eventuallyEq hev
  have hLne_box_exc : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ (β₁ : ℂ) →
      LFunction χ s ≠ 0 := by
    intro s hsl hsu hsi hsβ
    by_cases h1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h1
    · intro hs0; exact hsβ (hzf s hs0 (by linarith) (not_le.mp h1).le (by linarith))
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hdL_diff : Differentiable ℂ (deriv (LFunction χ)) :=
    differentiableOn_univ.mp hana_univ.deriv.differentiableOn
  have hlogD_diff : ∀ s : ℂ, LFunction χ s ≠ 0 →
      DifferentiableAt ℂ (fun z => -logDeriv (LFunction χ) z) s := by
    intro s hs
    have hrw : (fun z => -logDeriv (LFunction χ) z)
        = fun z => -(deriv (LFunction χ) z / LFunction χ z) := by
      funext z; rw [logDeriv_apply]
    rw [hrw]
    exact (((hdL_diff s).div ((differentiable_LFunction hχ1) s) hs)).neg
  have hkerAt : ∀ s : ℂ, s ≠ 0 → s + 1 ≠ 0 →
      DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
    intro s hs0 hs1
    apply DifferentiableAt.div
    · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
    · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
    · exact mul_ne_zero hs0 hs1
  have hGtrue_diff : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      DifferentiableAt ℂ Gtrue s := by
    intro s hsl hsu hsi
    by_cases hsβ : s = (β₁ : ℂ)
    · rw [hsβ]; exact hGtrue_β
    · have hGeq : Gtrue =ᶠ[𝓝 s] G := by
        filter_upwards [compl_singleton_mem_nhds hsβ] with z hz
        rw [hGtrue, Function.update_of_ne (show z ≠ (β₁ : ℂ) from by simpa using hz)]
      have hLs : LFunction χ s ≠ 0 := hLne_box_exc s hsl hsu hsi hsβ
      have hGd : DifferentiableAt ℂ G s := by
        rw [hG]
        exact (hlogD_diff s hLs).add
          ((differentiableAt_const 1).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hsβ))
      exact hGd.congr_of_eventuallyEq hGeq
  set F : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * (-logDeriv (LFunction χ) s) with hF
  set A : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * Gtrue s with hA
  set Bfun : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) / (s - (β₁ : ℂ)) with hBfun
  set κ : ℂ := (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1)) with hκ
  have hFnorm : ∀ s : ℂ, ‖F s‖
      = x ^ (s.re + 1) * ‖(s * (s + 1))⁻¹‖ * ‖logDeriv (LFunction χ) s‖ := by
    intro s
    simp only [hF]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.add_re,
      Complex.one_re, div_eq_mul_inv, ← norm_inv]
  have hAFB : ∀ s : ℂ, s ≠ (β₁ : ℂ) → F s = A s - Bfun s := by
    intro s hsβ
    have hGt : Gtrue s = -logDeriv (LFunction χ) s + 1 / (s - (β₁ : ℂ)) := by
      rw [hGtrue, Function.update_of_ne hsβ, hG]
    simp only [hF, hA, hBfun]
    rw [hGt]; ring
  have him_ne : ∀ (a τ : ℝ), τ ≠ 0 → ((a : ℂ) + (τ : ℂ) * I) ≠ (β₁ : ℂ) :=
    fun a τ hτ h => hτ (by simpa using congrArg Complex.im h)
  have hre_ne : ∀ (a b : ℝ), a ≠ β₁ → ((a : ℂ) + (b : ℂ) * I) ≠ (β₁ : ℂ) :=
    fun a b ha h => ha (by simpa using congrArg Complex.re h)
  set zc : ℂ := (σ₀ : ℂ) - (T : ℂ) * I with hzc
  set wc : ℂ := (c : ℂ) + (T : ℂ) * I with hwc
  have hzc_re : zc.re = σ₀ := by rw [hzc]; simp
  have hzc_im : zc.im = -T := by rw [hzc]; simp
  have hwc_re : wc.re = c := by rw [hwc]; simp
  have hwc_im : wc.im = T := by rw [hwc]; simp
  have hA_diff : DifferentiableOn ℂ A (closedRect zc wc) := by
    intro s hs
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm] at hs
    rw [Set.uIcc_of_le hσ₀c.le] at hs
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hsre, hsim⟩ := hs
    simp only [Set.mem_Icc] at hsre hsim
    have hsim' : |s.im| ≤ T := by rw [abs_le]; exact ⟨hsim.1, hsim.2⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hsre; linarith [hsre.1, hσ₀pos]
    have hs1 : s + 1 ≠ 0 := by
      intro h; have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hsre.1, hσ₀pos]
    have hAs : DifferentiableAt ℂ A s := by
      rw [hA]; exact (hkerAt s hs0 hs1).mul (hGtrue_diff s hsre.1 hsre.2 hsim')
    exact hAs.differentiableWithinAt
  have hA0 : rectBI zc wc A = 0 := rectBI_eq_zero_of_differentiableOn hA_diff
  have hBres : rectBI zc wc Bfun = 2 * ↑Real.pi * I * κ := by
    have hres := kernel_residue (z := zc) (w := wc) (x := x) hxpos (β := (β₁ : ℂ))
      (by rw [hzc_re]; exact hσ₀pos)
      (by rw [hzc_re, hwc_re]; exact hσ₀c)
      (by rw [hzc_im, hwc_im]; linarith)
      ⟨show zc.re < (β₁ : ℂ).re by rw [hzc_re, Complex.ofReal_re]; linarith,
        show (β₁ : ℂ).re < wc.re by rw [hwc_re, Complex.ofReal_re]; linarith⟩
      ⟨show zc.im < (β₁ : ℂ).im by rw [hzc_im, Complex.ofReal_im]; linarith,
        show (β₁ : ℂ).im < wc.im by rw [hwc_im, Complex.ofReal_im]; linarith⟩
    rw [hBfun, hκ]; exact hres
  have hedge_int : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
      Set.MapsTo γ (Set.uIcc a b) (closedRect zc wc) →
      (∀ t ∈ Set.uIcc a b, γ t ≠ (β₁ : ℂ)) →
      IntervalIntegrable (fun t => A (γ t)) volume a b ∧
        IntervalIntegrable (fun t => Bfun (γ t)) volume a b := by
    intro γ a b hγ hmaps hne
    refine ⟨(hA_diff.continuousOn.comp hγ.continuousOn hmaps).intervalIntegrable, ?_⟩
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hmem := hmaps ht
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm, Set.uIcc_of_le hσ₀c.le,
        Set.uIcc_of_le (by linarith : -T ≤ T)] at hmem
    obtain ⟨hre, _⟩ := hmem
    simp only [Set.mem_Icc] at hre
    have h0 : γ t ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith [hre.1, hσ₀pos]
    have h1 : γ t + 1 ≠ 0 := by
      intro h; have : (γ t + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hre.1, hσ₀pos]
    have hβ : γ t ≠ (β₁ : ℂ) := hne t ht
    have hBd : DifferentiableAt ℂ Bfun (γ t) := by
      rw [hBfun]
      exact (hkerAt (γ t) h0 h1).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hβ)
    exact ((hBd.continuousAt).comp hγ.continuousAt).continuousWithinAt
  have hmaps_bot : Set.MapsTo (fun x : ℝ => (↑x + ↑zc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑zc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑zc.im * I : ℂ).im = zc.im by simp]; exact left_mem_uIcc
  have hmaps_top : Set.MapsTo (fun x : ℝ => (↑x + ↑wc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑wc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑wc.im * I : ℂ).im = wc.im by simp]; exact right_mem_uIcc
  have hmaps_rgt : Set.MapsTo (fun y : ℝ => (↑wc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑wc.re + ↑v * I : ℂ).re = wc.re by simp]; exact right_mem_uIcc
    · rw [show (↑wc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hmaps_lft : Set.MapsTo (fun y : ℝ => (↑zc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑zc.re + ↑v * I : ℂ).re = zc.re by simp]; exact left_mem_uIcc
    · rw [show (↑zc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hne_bot : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑zc.im * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => him_ne t zc.im (by rw [hzc_im]; linarith)
  have hne_top : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑wc.im * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => him_ne t wc.im (by rw [hwc_im]; linarith)
  have hne_rgt : ∀ t ∈ Set.uIcc zc.im wc.im, (↑wc.re + ↑t * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => hre_ne wc.re t (by rw [hwc_re]; linarith)
  have hne_lft : ∀ t ∈ Set.uIcc zc.im wc.im, (↑zc.re + ↑t * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => hre_ne zc.re t (by rw [hzc_re]; linarith)
  obtain ⟨hA_bot, hB_bot⟩ :=
    hedge_int _ zc.re wc.re (by fun_prop) hmaps_bot hne_bot
  obtain ⟨hA_top, hB_top⟩ :=
    hedge_int _ zc.re wc.re (by fun_prop) hmaps_top hne_top
  obtain ⟨hA_rgt, hB_rgt⟩ :=
    hedge_int _ zc.im wc.im (by fun_prop) hmaps_rgt hne_rgt
  obtain ⟨hA_lft, hB_lft⟩ :=
    hedge_int _ zc.im wc.im (by fun_prop) hmaps_lft hne_lft
  have hlin : rectBI zc wc F = rectBI zc wc A - rectBI zc wc Bfun :=
    rectBI_sub_of_edge_eq hA_bot hA_top hA_rgt hA_lft hB_bot hB_top hB_rgt hB_lft
      (fun t ht => hAFB _ (hne_bot t ht)) (fun t ht => hAFB _ (hne_top t ht))
      (fun t ht => hAFB _ (hne_rgt t ht)) (fun t ht => hAFB _ (hne_lft t ht))
  have hrectF : rectBI zc wc F = -(2 * ↑Real.pi * I) * κ := by
    rw [hlin, hA0, hBres]; ring
  rw [rectBI, hzc_re, hzc_im, hwc_re, hwc_im] at hrectF
  set RIGHT : ℂ := ∫ v in (-T)..T, F ((c : ℂ) + v * I) with hRIGHT
  set TOPI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I) with hTOPI
  set BOTI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) with hBOTI
  set LEFT : ℂ := ∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I) with hLEFT
  have hgour2 : I * (RIGHT + (2 * ↑Real.pi : ℂ) * κ) = TOPI - BOTI + I * LEFT := by
    linear_combination hrectF
  have hRnorm : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
    have heq : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖ = ‖TOPI - BOTI + I * LEFT‖ := by
      rw [← hgour2, norm_mul, Complex.norm_I, one_mul]
    rw [heq]
    calc ‖TOPI - BOTI + I * LEFT‖
        ≤ ‖TOPI - BOTI‖ + ‖I * LEFT‖ := norm_add_le _ _
      _ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le TOPI BOTI]
  have hFint : Integrable (fun v : ℝ => F ((c : ℂ) + v * I)) := by
    simp only [hF]; exact contour_integrand_integrable χ hχ1 hx1 hc1 hc2.le
  have hbridge : psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    rw [psi1_eq_contour_integral χ hx1 hc1]
  have htrunc : (∫ v : ℝ, F ((c : ℂ) + v * I))
      = RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I) := by
    rw [hRIGHT, intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
      integral_add_compl measurableSet_Ioc hFint]
  have hdist_edge : ∀ (s : ℂ), (s.re = σ₀ ∨ |s.im| = T) → σ₀ ≤ s.re → |s.im| ≤ T →
      ∀ ρ : ℂ, LFunction χ ρ = 0 → ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) →
        w ≤ ‖s - ρ‖ := by
    intro s hedge hsl hsi ρ hρ0 hρball
    have hρre1 : ρ.re < 1 := by
      by_contra hc; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ0
    have hρim : |ρ.im| ≤ T + 2 := by
      have himdist : |ρ.im - s.im| ≤ 3 / 2 := by
        have h := Complex.abs_im_le_norm (ρ - (2 + (s.im : ℂ) * I))
        have hival : (ρ - (2 + (s.im : ℂ) * I)).im = ρ.im - s.im := by simp
        rw [hival] at h
        have hb : ‖ρ - (2 + (s.im : ℂ) * I)‖ < 3 / 2 := by rw [← dist_eq_norm]; exact hρball
        linarith
      have hh1 := abs_le.mp himdist
      have hh2 := abs_le.mp hsi
      rw [abs_le]; constructor <;> linarith
    by_cases hρβ : ρ = (β₁ : ℂ)
    · subst hρβ
      rcases hedge with hre | him
      · have h := Complex.abs_re_le_norm (s - (β₁ : ℂ))
        rw [Complex.sub_re, hre, Complex.ofReal_re] at h
        have hb : |σ₀ - β₁| = β₁ - σ₀ := by rw [abs_of_nonpos (by linarith)]; ring
        rw [hb] at h; linarith
      · have h := Complex.abs_im_le_norm (s - (β₁ : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero, him] at h
        linarith
    · have hρre2 : ρ.re ≤ σ₀ - w := by
        by_contra hc
        exact hρβ (hzf ρ hρ0 (le_of_lt (not_le.mp hc)) hρre1.le hρim)
      have hre := Complex.abs_re_le_norm (s - ρ)
      rw [Complex.sub_re] at hre
      calc w ≤ s.re - ρ.re := by linarith
        _ = |s.re - ρ.re| := (abs_of_nonneg (by linarith)).symm
        _ ≤ ‖s - ρ‖ := hre
  set Cbnd : ℝ := x ^ (c + 1) * B / T ^ 2 with hCbnd
  have hxc1pos : (0 : ℝ) < x ^ (c + 1) := by positivity
  have hCbnd_nn : (0 : ℝ) ≤ Cbnd := by rw [hCbnd]; positivity
  have hhoriz : ∀ (τ : ℝ), |τ| = T → ∀ u ∈ Set.uIoc σ₀ c, ‖F ((u : ℂ) + (τ : ℂ) * I)‖ ≤ Cbnd := by
    intro τ hτ u hu
    rw [Set.uIoc_of_le hσ₀c.le, Set.mem_Ioc] at hu
    have hsre : ((u : ℂ) + (τ : ℂ) * I).re = u := by simp
    have hsim : ((u : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hupos : (0 : ℝ) < u := by linarith [hu.1, hσ₀gt]
    have hτ0 : τ ≠ 0 := by intro h; rw [h, abs_zero] at hτ; linarith
    have hsβ : ((u : ℂ) + (τ : ℂ) * I) ≠ (β₁ : ℂ) := him_ne u τ hτ0
    have hLs : LFunction χ ((u : ℂ) + (τ : ℂ) * I) ≠ 0 :=
      hLne_box_exc _ (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2])
        (by rw [hsim]; exact le_of_eq hτ) hsβ
    have hlogb : ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
      rw [hBdef, hL4]
      exact norm_logDeriv_le_of_ball_dist χ hχ hf hw hσ₀w
        (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2])
        (by rw [hsim]; exact le_of_eq hτ) hLs
        (hdist_edge _ (Or.inr (by rw [hsim]; exact hτ)) (by rw [hsre]; linarith [hu.1])
          (by rw [hsim]; exact le_of_eq hτ))
    have hden : ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖ ≤ (u ^ 2 + τ ^ 2)⁻¹ :=
      norm_inv_denom_le hupos τ
    have hττ : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
    have hxexp : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])
    have hinvle : (u ^ 2 + τ ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hττ, sq_nonneg u])
    rw [hFnorm, hsre]
    calc x ^ (u + 1) * ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖
            * ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (u + 1) * (u ^ 2 + τ ^ 2)⁻¹ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
            (norm_nonneg _) (by positivity)
      _ ≤ x ^ (c + 1) * (T ^ 2)⁻¹ * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp hinvle (by positivity) (by positivity)) hBnn
      _ = Cbnd := by rw [hCbnd]; ring
  have hTOPb : ‖TOPI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hTOPI]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz T (abs_of_pos hTpos))
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hBOTb : ‖BOTI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hBOTI]
    have hnegT : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz (-T) hnegT)
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hLEFTb : ‖LEFT‖ ≤ B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    rw [hLEFT]
    have hg_int : Integrable (fun v : ℝ => B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹) :=
      (integrable_inv_c_sq_add_sq hσ₀pos).const_mul _
    have hFleft_ii : IntervalIntegrable (fun v : ℝ => F ((σ₀ : ℂ) + v * I)) volume (-T) T := by
      simp only [hF]
      apply ContinuousOn.intervalIntegrable
      have hLcont : Continuous (LFunction χ) := (differentiable_LFunction hχ1).continuous
      have hdLcont : Continuous (deriv (LFunction χ)) := hdL_diff.continuous
      have hline : Continuous (fun v : ℝ => (σ₀ : ℂ) + v * I) := by fun_prop
      have hLne : ∀ v ∈ Set.uIcc (-T) T, LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 := by
        intro v hv
        rw [Set.uIcc_of_le (by linarith : -T ≤ T), Set.mem_Icc] at hv
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
        exact hLne_box_exc _ hsre.ge (by rw [hsre]; linarith)
          (by rw [hsim, abs_le]; exact ⟨hv.1, hv.2⟩) (hre_ne σ₀ v (by linarith))
      have hden : ∀ v ∈ Set.uIcc (-T) T,
          ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1) ≠ 0 := by
        intro v _
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        refine mul_ne_zero ?_ ?_
        · intro h; rw [h, Complex.zero_re] at hsre; linarith [hσ₀pos]
        · intro h; have : (((σ₀ : ℂ) + v * I) + 1).re = 0 := by rw [h]; simp
          rw [Complex.add_re, Complex.one_re, hsre] at this; linarith [hσ₀pos]
      apply ContinuousOn.mul
      · apply ContinuousOn.div
        · exact ((by fun_prop : Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) + 1).const_cpow
            (Or.inl hxC)).continuousOn
        · exact (by fun_prop :
            Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1)).continuousOn
        · exact hden
      · have hrw : (fun v : ℝ => -logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I))
            = fun v : ℝ =>
              -(deriv (LFunction χ) ((σ₀ : ℂ) + v * I) / LFunction χ ((σ₀ : ℂ) + v * I)) := by
          funext v; rw [logDeriv_apply]
        rw [hrw]
        exact (((hdLcont.comp hline).continuousOn.div (hLcont.comp hline).continuousOn hLne)).neg
    have hgnn : ∀ v : ℝ, (0 : ℝ) ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
      fun v => mul_nonneg (mul_nonneg hBnn (by positivity)) (by positivity)
    have hpt : ∀ v ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + v * I)‖ ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
      intro v hv
      simp only [Set.mem_Icc] at hv
      have hvT : |v| ≤ T := by rw [abs_le]; exact ⟨hv.1, hv.2⟩
      have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
      have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
      have hsβ : ((σ₀ : ℂ) + v * I) ≠ (β₁ : ℂ) := hre_ne σ₀ v (by linarith)
      have hLs : LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 :=
        hLne_box_exc _ hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT) hsβ
      have hlogb : ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖ ≤ B := by
        rw [hBdef, hL4]
        exact norm_logDeriv_le_of_ball_dist χ hχ hf hw hσ₀w hsre.ge (by rw [hsre]; linarith)
          (by rw [hsim]; exact hvT) hLs
          (hdist_edge _ (Or.inl hsre) hsre.ge (by rw [hsim]; exact hvT))
      have hden : ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖ ≤ (σ₀ ^ 2 + v ^ 2)⁻¹ :=
        norm_inv_denom_le hσ₀pos v
      rw [hFnorm, hsre]
      calc x ^ (σ₀ + 1) * ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖
              * ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖
          ≤ x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
              (norm_nonneg _) (by positivity)
        _ = B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by ring
    calc ‖∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I)‖
        ≤ ∫ v in (-T)..T, ‖F ((σ₀ : ℂ) + v * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-T)..T, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            hFleft_ii.norm hg_int.intervalIntegrable hpt
      _ ≤ ∫ v : ℝ, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T)]
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hgnn)
      _ = B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [integral_const_mul, integral_inv_sq_add hσ₀pos]
  have hcompl_meas : MeasurableSet (Set.Ioc (-T) T)ᶜ := measurableSet_Ioc.compl
  have hTAILb : ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
    have hFint_on : IntegrableOn (fun v : ℝ => F ((c : ℂ) + v * I)) (Set.Ioc (-T) T)ᶜ :=
      hFint.integrableOn
    have hg_int : IntegrableOn
        (fun v : ℝ => (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
      ((integrable_inv_c_sq_add_sq hcpos).const_mul _).integrableOn
    calc ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
        ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, ‖F ((c : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by
          refine setIntegral_mono_on hFint_on.norm hg_int hcompl_meas ?_
          intro v _
          have hsre : ((c : ℂ) + v * I).re = c := by simp
          have hLs : LFunction χ ((c : ℂ) + v * I) ≠ 0 :=
            LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hsre]; linarith)
          have hlogb : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ Real.log x + 1 := by
            have hle := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
              (by rw [hsre]; exact hc1) (by rw [hsre]; linarith)
            rw [hsre, hc_sub, one_div_one_div] at hle
            exact hle
          have hden : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
            norm_inv_denom_le hcpos v
          rw [hFnorm, hsre]
          calc x ^ (c + 1) * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
                  * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖
              ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (Real.log x + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
                  (norm_nonneg _) (by positivity)
            _ = (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
      _ = (Real.log x + 1) * x ^ (c + 1) * ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ := by
          rw [integral_const_mul]
      _ ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (tail_lorentzian_le hcpos hTpos)
            (by positivity)
  have hcombine : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
      ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    have hstep : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
      linarith [hTOPb, hBOTb, hLEFTb]
    calc ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := hstep
      _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [hCbnd]; ring
  have hπℂ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkappa : (1 / (2 * Real.pi) : ℝ) • ((2 * ↑Real.pi : ℂ) * κ) = κ := by
    rw [Complex.real_smul]; push_cast; field_simp
  have hcollect : psi1Chi x χ + κ
      = (1 / (2 * Real.pi)) • ((RIGHT + (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)) := by
    have e1 : (1 / (2 * Real.pi) : ℝ) • ((RIGHT + (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
        = (1 / (2 * Real.pi)) • (RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
          + (1 / (2 * Real.pi)) • ((2 * ↑Real.pi : ℂ) * κ) := by
      simp only [Complex.real_smul]; ring
    rw [e1, hkappa, ← htrunc, ← hbridge]
  rw [hcollect, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(RIGHT + (2 * ↑Real.pi : ℂ) * κ) + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖
          + ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖ := norm_add_le _ _
    _ ≤ (2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀))
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
        have h1 : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖
            ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) :=
          le_trans hRnorm hcombine
        linarith [h1, hTAILb]
    _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀)
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by ring
end Salt.SW
end
section
open Complex DirichletCharacter Filter
open scoped Topology
namespace Salt.SW
theorem sq_le_C_exp (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 1 ≤ s) :
    s ^ 2 ≤ 27 / β ^ 3 * Real.exp (β * s) := by
  have hs0 : 0 ≤ s := by linarith
  have hstep : (1 + β * s / 3) ≤ Real.exp (β * s / 3) := by
    have := Real.add_one_le_exp (β * s / 3); linarith
  have hnn : 0 ≤ 1 + β * s / 3 := by positivity
  have hcube : (1 + β * s / 3) ^ 3 ≤ (Real.exp (β * s / 3)) ^ 3 :=
    pow_le_pow_left₀ hnn hstep 3
  have hexp3 : (Real.exp (β * s / 3)) ^ 3 = Real.exp (β * s) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlb : (β * s / 3) ^ 3 ≤ (1 + β * s / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hchain : β ^ 3 * s ^ 3 / 27 ≤ Real.exp (β * s) := by
    have hEq : (β * s / 3) ^ 3 = β ^ 3 * s ^ 3 / 27 := by ring
    rw [← hEq]
    calc (β * s / 3) ^ 3 ≤ (1 + β * s / 3) ^ 3 := hlb
      _ ≤ (Real.exp (β * s / 3)) ^ 3 := hcube
      _ = Real.exp (β * s) := hexp3
  have hs3 : s ^ 3 ≤ 27 / β ^ 3 * Real.exp (β * s) := by
    have hβ3 : (0:ℝ) < β ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ3]; linarith only [hlb, hexp3, hcube]
  nlinarith only [hs, hs3, sq_nonneg (1 * s)]
theorem E_shape_bound {a Kb : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hKb : 0 < Kb) :
    ∃ K₄ : ℝ, 0 < K₄ ∧ ∀ {x T σ' B : ℝ}, 3 ≤ x →
      T = Real.exp (Real.sqrt (Real.log x)) →
      9 / 10 ≤ σ' → σ' ≤ 1 - a / Real.sqrt (Real.log x) → 0 ≤ B → B ≤ Kb * Real.log x →
      (1 / (2 * Real.pi)) *
        (2 * ((1 + 1 / Real.log x) - σ') * B * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
          + B * x ^ (σ' + 1) * (Real.pi / σ')
          + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T))
        ≤ K₄ * x ^ 2 * Real.exp (-(a / 2 * Real.sqrt (Real.log x))) := by
  set C0 : ℝ := 216 / a ^ 3 with hC0def
  have hC0pos : 0 < C0 := by rw [hC0def]; positivity
  set e := Real.exp 1 with he
  have hepos : 0 < e := Real.exp_pos 1
  set M1 : ℝ := (11 / 5) * Kb * C0 * e with hM1
  set M2 : ℝ := (10 * Real.pi / 9) * Kb * C0 with hM2
  set M3 : ℝ := 4 * e * C0 with hM3
  refine ⟨(1 / (2 * Real.pi)) * (M1 + M2 + M3), by positivity, ?_⟩
  intro x T σ' B hx hT hσ'lo hσ'dec hB0 hBs
  have hxpos : 0 < x := by linarith
  have hlogx1 : (1:ℝ) < Real.log x := by
    have : Real.log (Real.exp 1) < Real.log x :=
      Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  set s := Real.sqrt L with hs
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hs1 : 1 ≤ s := by
    rw [hs, show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hL1
  have hss : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hab : ∀ γ : ℝ, a ≤ γ → s ^ 2 * Real.exp (-(γ * s)) ≤ C0 * Real.exp (-(a / 2 * s)) := by
    intro γ hγ
    have hC0e : s ^ 2 ≤ C0 * Real.exp (a / 2 * s) := by
      have h := sq_le_C_exp (a / 2) (by positivity) s hs1
      have heq : (27 : ℝ) / (a / 2) ^ 3 = C0 := by rw [hC0def, div_pow]; field_simp; ring
      rwa [heq] at h
    calc s ^ 2 * Real.exp (-(γ * s))
        ≤ (C0 * Real.exp (a / 2 * s)) * Real.exp (-(γ * s)) :=
          mul_le_mul_of_nonneg_right hC0e (Real.exp_pos _).le
      _ = C0 * Real.exp (a / 2 * s - γ * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2
      _ ≤ C0 * Real.exp (-(a / 2 * s)) := by
          apply mul_le_mul_of_nonneg_left _ hC0pos.le
          exact Real.exp_le_exp.mpr (by nlinarith only [hspos, hγ])
  have hxc1 : x ^ ((1 + 1 / L) + 1) = e * x ^ 2 := by
    have hL0 : L ≠ 0 := by positivity
    rw [show (1 + 1 / L) + 1 = (2:ℝ) + 1 / L by ring, Real.rpow_add hxpos, Real.rpow_two]
    have hxL : x ^ (1 / L) = e := by rw [he, Real.rpow_def_of_pos hxpos, mul_one_div, div_self hL0]
    rw [hxL]; ring
  have hxσ : x ^ (σ' + 1) ≤ Real.exp (-(a * s)) * x ^ 2 := by
    have hsplit : x ^ (σ' + 1) = x ^ (2:ℝ) * x ^ (σ' - 1) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hx2 : x ^ (2:ℝ) = x ^ 2 := by rw [Real.rpow_two]
    have hexp : x ^ (σ' - 1) = Real.exp ((σ' - 1) * L) := by
      rw [Real.rpow_def_of_pos hxpos, ← hL]; congr 1; ring
    have hle : (σ' - 1) * L ≤ -(a * s) := by
      have h1 : σ' - 1 ≤ -(a / s) := by linarith [hσ'dec]
      have hstep : (σ' - 1) * L ≤ -(a / s) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
      have heq : -(a / s) * L = -(a * s) := by rw [← hss]; field_simp
      linarith [hstep, heq.le, heq.ge]
    rw [hsplit, hx2, hexp, mul_comm (x^2) _]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (by positivity)
  have hT2 : T ^ 2 = Real.exp (2 * s) := by rw [hT, sq, ← Real.exp_add]; congr 1; ring
  have hc2 : (1 + 1 / L) - σ' ≤ 11 / 10 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
    linarith [hσ'lo]
  have hπσ : Real.pi / σ' ≤ 10 * Real.pi / 9 := by
    have hσ'pos : 0 < σ' := by linarith
    rw [div_le_div_iff₀ hσ'pos (by norm_num)]
    nlinarith only [hσ'lo, Real.pi_pos]
  set W : ℝ := x ^ 2 * Real.exp (-(a / 2 * s)) with hW
  have hx2nn : (0:ℝ) ≤ x ^ 2 := by positivity
  have hP1 : 2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2 ≤ M1 * W := by
    rw [hxc1, hT2, div_eq_mul_inv, ← Real.exp_neg]
    have hprod : 2 * ((1 + 1 / L) - σ') * B ≤ (11 / 5) * (Kb * s ^ 2) := by
      have hb : B ≤ Kb * s ^ 2 := by rw [hss]; exact hBs
      calc 2 * ((1 + 1 / L) - σ') * B = 2 * (((1 + 1 / L) - σ') * B) := by ring
        _ ≤ 2 * ((11 / 10) * B) := by linarith [mul_le_mul_of_nonneg_right hc2 hB0]
        _ = (11 / 5) * B := by ring
        _ ≤ (11 / 5) * (Kb * s ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 11 / 5)]
    calc 2 * ((1 + 1 / L) - σ') * B * (e * x ^ 2) * Real.exp (-(2 * s))
        ≤ (11 / 5) * (Kb * s ^ 2) * (e * x ^ 2) * Real.exp (-(2 * s)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (11 / 5) * Kb * e * x ^ 2 * (s ^ 2 * Real.exp (-(2 * s))) := by ring
      _ ≤ (11 / 5) * Kb * e * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab 2 (by linarith)) (by positivity)
      _ = M1 * W := by rw [hM1, hW]; ring
  have hP2 : B * x ^ (σ' + 1) * (Real.pi / σ') ≤ M2 * W := by
    calc B * x ^ (σ' + 1) * (Real.pi / σ')
        ≤ (Kb * s ^ 2) * (Real.exp (-(a * s)) * x ^ 2) * (10 * Real.pi / 9) := by
          have hb : B ≤ Kb * s ^ 2 := by rw [hss]; exact hBs
          apply mul_le_mul (mul_le_mul hb hxσ (by positivity) (by positivity)) hπσ
            (by positivity) (by positivity)
      _ = (10 * Real.pi / 9) * Kb * x ^ 2 * (s ^ 2 * Real.exp (-(a * s))) := by ring
      _ ≤ (10 * Real.pi / 9) * Kb * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab a (le_refl a)) (by positivity)
      _ = M2 * W := by rw [hM2, hW]; ring
  have hP3 : (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T) ≤ M3 * W := by
    rw [hxc1, hT, div_eq_mul_inv, ← Real.exp_neg]
    have hs2 : L + 1 ≤ 2 * s ^ 2 := by rw [hss]; linarith [hL1]
    calc (L + 1) * (e * x ^ 2) * (2 * Real.exp (-s))
        ≤ (2 * s ^ 2) * (e * x ^ 2) * (2 * Real.exp (-s)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (by positivity))
            (by positivity)
      _ = 4 * e * x ^ 2 * (s ^ 2 * Real.exp (-(1 * s))) := by rw [one_mul]; ring
      _ ≤ 4 * e * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab 1 ha1) (by positivity)
      _ = M3 * W := by rw [hM3, hW]; ring
  have hsum : (2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2
      + B * x ^ (σ' + 1) * (Real.pi / σ') + (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T))
      ≤ (M1 + M2 + M3) * W := by
    have := add_le_add (add_le_add hP1 hP2) hP3; linarith [this]
  calc (1 / (2 * Real.pi)) *
        (2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2
          + B * x ^ (σ' + 1) * (Real.pi / σ') + (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T))
      ≤ (1 / (2 * Real.pi)) * ((M1 + M2 + M3) * W) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (2 * Real.pi)) * (M1 + M2 + M3) * x ^ 2 * Real.exp (-(a / 2 * s)) := by
        rw [hW]; ring
theorem logL4_le (q : ℕ) {s T : ℝ} (hq1 : 1 ≤ q) (hs1 : 1 ≤ s) (hT : T = Real.exp s)
    (hlogq : Real.log (q : ℝ) ≤ 2 * s) :
    Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤ 9 * s := by
  have hqR : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  have hlogqnn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT]; exact hexps
  have hT1 : 1 ≤ T := by
    rw [hT]; calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
                  _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
  have hb1 : 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [hT1, hT]
  have hsqrtq : Real.sqrt (q : ℝ) ≤ Real.exp s := by
    have hqle : (q : ℝ) ≤ (Real.exp s) ^ 2 := by
      calc (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqpos).symm
        _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr hlogq
        _ = (Real.exp s) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((Real.exp s) ^ 2) := Real.sqrt_le_sqrt hqle
      _ = Real.exp s := Real.sqrt_sq hexps.le
  have hb3 : 1 + Real.log (q : ℝ) ≤ 3 * s := by linarith [hlogq, hs1]
  have harg : 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))
      ≤ 300 * s * Real.exp (2 * s) := by
    have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
    calc 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))
        ≤ 4 * (5 * (5 * Real.exp s) * Real.exp s * (3 * s)) := by gcongr
      _ = 300 * s * (Real.exp s * Real.exp s) := by ring
      _ = 300 * s * Real.exp (2 * s) := by rw [he2]
  have hargpos : 0 < 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have h1 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
    have h2 : 0 < 4 + T := by linarith
    positivity
  calc Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
      ≤ Real.log (300 * s * Real.exp (2 * s)) := Real.log_le_log hargpos harg
    _ = Real.log 300 + Real.log s + 2 * s := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (by linarith), Real.log_exp]
    _ ≤ 9 * s := by
        have h300 : Real.log 300 ≤ 6 := by
          exact_mod_cast Salt.Tactic.log_le_nat_of_le_pow 6 (by norm_num) (by norm_num)
        have hlogs : Real.log s ≤ s := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < s); linarith
        linarith only [hlogs, h300, hs1]
theorem logM0_le {s T : ℝ} (hs1 : 1 ≤ s) (hT : T = Real.exp s) :
    Real.log (4 * M0zeta T) ≤ 9 * s := by
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT]; exact hexps
  have h2es : (2:ℝ) ≤ Real.exp s :=
    le_trans (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)) (Real.exp_le_exp.mpr hs1)
  have hM0eq : M0zeta T = 1 + 5 * (19 / 4 + T) * (15 / 4 + T) := by
    unfold M0zeta; rw [abs_of_pos hTpos]
  rw [hM0eq]
  have hes2 : (Real.exp s) ^ 2 = Real.exp (2 * s) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hb1 : 19 / 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [h2es]
  have hb2 : 15 / 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [h2es]
  have hprod : (19 / 4 + T) * (15 / 4 + T) ≤ 25 * (Real.exp s) ^ 2 := by
    linarith only [mul_le_mul hb1 hb2 (by positivity) (by positivity)]
  have harg : 4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)) ≤ 504 * Real.exp (2 * s) := by
    rw [← hes2]; nlinarith only [hT, hexps, hprod, h2es]
  have hargpos : 0 < 4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)) := by
    have : 0 < 19 / 4 + T := by linarith
    have : 0 < 15 / 4 + T := by linarith
    positivity
  calc Real.log (4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)))
      ≤ Real.log (504 * Real.exp (2 * s)) := Real.log_le_log hargpos harg
    _ = Real.log 504 + 2 * s := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 9 * s := by
        have h504 : Real.log 504 ≤ 7 := by
          exact_mod_cast Salt.Tactic.log_le_nat_of_le_pow 7 (by norm_num) (by norm_num)
        linarith [h504, hs1]
theorem dispatch_zero_re_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c₀ s T : ℝ}
    (hc₀pos : 0 < c₀)
    (hc₀ : ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
      ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)))
    (hq1 : 1 ≤ q) (hspos : 0 < s) (hq : Real.log ((q : ℝ) * (T + 4)) ≤ 2 * s)
    {ρ : ℂ} (hρ0 : LFunction χ ρ = 0) (hρhalf : 1 / 2 ≤ ρ.re) (hρim : |ρ.im| ≤ T + 2)
    (hor : χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) :
    ρ.re ≤ 1 - c₀ / (2 * s) := by
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  have hb := hc₀ hρ0 hρhalf hor
  have hlogρ : Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 2 * s := by
    have hmono : Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log (by positivity)
      have : |ρ.im| + 2 ≤ T + 4 := by linarith [hρim]
      linarith only [mul_le_mul_of_nonneg_left this hqpos.le]
    linarith [hmono, hq]
  have hlogρpos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_pos; nlinarith only [hqR1, abs_nonneg ρ.im, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  have hc0div : c₀ / (2 * s) ≤ c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    rw [div_le_div_iff_of_pos_left hc₀pos (by positivity) hlogρpos]; exact hlogρ
  linarith [hb, hc0div]
set_option maxHeartbeats 4000000 in
theorem psi1_char_bound :
    ∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
          Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
          (‖psi1Chi x χ‖ ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
          ∨ (∃ β₁ : ℝ, LFunction χ (β₁ : ℂ) = 0 ∧
              analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 ∧ χ ^ 2 = 1 ∧
              (9 / 10 ≤ β₁ ∧ β₁ < 1) ∧
              1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ ∧
              ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖
                ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x)))) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_all
  obtain ⟨c₃, hc₃pos, _hc₃⟩ := zeta_zero_free_region
  set c₀' : ℝ := min (min c₀ c₃) (1 / 3750) with hc₀'def
  have hc₀'pos : 0 < c₀' := lt_min (lt_min hc₀pos hc₃pos) (by norm_num)
  have hc₀'c₀ : c₀' ≤ c₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₀'3750 : c₀' ≤ 1 / 3750 := min_le_right _ _
  set a : ℝ := c₀' / 8 with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  have ha30000 : a ≤ 1 / 30000 := by rw [hadef]; linarith [hc₀'3750]
  have ha1 : a ≤ 1 := by linarith [ha30000]
  set Kb : ℝ := 1080 + 18 / (a * Real.log (7 / 6)) with hKbdef
  have hlog76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hden : 0 < a * Real.log (7 / 6) := by positivity
  have hKbpos : 0 < Kb := by rw [hKbdef]; positivity
  obtain ⟨K₄, hK₄pos, hE⟩ := E_shape_bound ha ha1 hKbpos
  refine ⟨a / 2, K₄, by positivity, hK₄pos, ?_⟩
  intro q iq χ hχprim hχ1 x T hx hT hq
  have hxpos : 0 < x := by linarith
  have hlogx1 : (1:ℝ) < Real.log x := by
    have : Real.log (Real.exp 1) < Real.log x :=
      Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  set s := Real.sqrt L with hs
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hs1 : 1 ≤ s := by
    rw [hs, show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]; exact Real.sqrt_le_sqrt hL1
  have hss : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsL : s ≤ L := by rw [← hss]; nlinarith only [hspos, hs1]
  have hT_eq : T = Real.exp s := hT
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT_eq]; exact hexps
  have hTge2 : (2:ℝ) ≤ T := by
    rw [hT_eq]
    exact le_trans (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)) (Real.exp_le_exp.mpr hs1)
  have hq2 : 2 ≤ q := by
    have hcond : χ.conductor = q := hχprim
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1; have := NeZero.ne q; omega
  have hq1 : 1 ≤ q := by omega
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  set w : ℝ := a / (2 * s) with hwdef
  set σ₀ : ℝ := 1 - a / s with hσ₀def
  have hwpos : 0 < w := by rw [hwdef]; positivity
  have h2w : 2 * w = a / s := by rw [hwdef]; field_simp
  have h2ws : 2 * w * s = a := by rw [hwdef]; field_simp
  have hasa : a / s ≤ a := div_le_self ha.le hs1
  have hw_bound : w ≤ 1 / 60000 := by linarith only [hasa, h2w, hadef, hc₀'3750]
  have hσ₀_2w : σ₀ = 1 - 2 * w := by rw [hσ₀def, ← h2w]
  have hσ₀1 : σ₀ < 1 := by rw [hσ₀_2w]; linarith [hwpos]
  have hσ₀lo : 9 / 10 ≤ σ₀ := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀w : 9 / 10 ≤ σ₀ - w := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀dec : σ₀ ≤ 1 - a / s := le_of_eq hσ₀def
  have hlogq : Real.log (q : ℝ) ≤ 2 * s := by
    have hmono : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log hqpos
      linarith only [mul_nonneg hqpos.le (show (0 : ℝ) ≤ T + 3 by linarith)]
    linarith [hmono, hq]
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
    with hL4def
  have hL4_9s : L4 ≤ 9 * s := logL4_le q hq1 hs1 hT_eq hlogq
  have hL4nn : 0 ≤ L4 := by
    rw [hL4def]; apply Real.log_nonneg
    have hp1 : (4:ℝ) ≤ 4 + T := by linarith [hTpos]
    have hsq1 : (1:ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hqR1
    have hlq : (1:ℝ) ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg hqR1]
    have h1 : (4:ℝ) ≤ (4 + T) * Real.sqrt (q : ℝ) := by
      calc (4:ℝ) = 4 * 1 := by ring
        _ ≤ (4 + T) * Real.sqrt (q : ℝ) := mul_le_mul hp1 hsq1 (by norm_num) (by linarith [hp1])
    have step : (1:ℝ) ≤ (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      calc (1:ℝ) ≤ 4 * 1 := by norm_num
        _ ≤ (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul h1 hlq (by norm_num) (by linarith [h1])
    linarith only [step]
  set Bexpr : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBexprdef
  have hB0 : 0 ≤ Bexpr := by rw [hBexprdef]; positivity
  have hBs : Bexpr ≤ Kb * L := by
    have hBform : Bexpr = 120 * L4 + 2 * s * L4 / (a * Real.log (7 / 6)) := by
      rw [hBexprdef, hwdef]; field_simp
    have hnum : 2 * s * L4 ≤ 18 * L := by rw [← hss]; nlinarith [hL4_9s, hs1, hL4nn]
    have hd2 : 2 * s * L4 / (a * Real.log (7 / 6)) ≤ 18 * L / (a * Real.log (7 / 6)) := by
      rw [div_le_div_iff_of_pos_right hden]; exact hnum
    have ht1 : 120 * L4 ≤ 1080 * L := by linarith only [hL4_9s, hsL]
    rw [hBform, hKbdef]
    have hsplit : (1080 + 18 / (a * Real.log (7 / 6))) * L
        = 1080 * L + 18 * L / (a * Real.log (7 / 6)) := by field_simp
    rw [hsplit]; linarith [ht1, hd2]
  by_cases hbox : ∃ ρ : ℂ, LFunction χ ρ = 0 ∧ σ₀ - w ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T + 2
  ·
    obtain ⟨ρ₀, hρ₀0, hρ₀re1, hρ₀re2, hρ₀im⟩ := hbox
    have hρ₀half : 1 / 2 ≤ ρ₀.re := by linarith [hρ₀re1, hσ₀w]
    have hforce : χ ^ 2 = 1 ∧ ρ₀.im = 0 := by
      by_contra hcon
      have hor : χ ^ 2 ≠ 1 ∨ ρ₀.im ≠ 0 := by
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hb2 : ρ₀.re ≤ 1 - c₀ / (2 * s) :=
        dispatch_zero_re_le χ hc₀pos (hc₀ q χ hχprim hχ1) hq1 hspos hq hρ₀0 hρ₀half hρ₀im hor
      have hc0_3a : 3 * a < c₀ := by rw [hadef]; linarith only [hc₀'c₀, hc₀pos]
      have h3ac : 3 * a / (2 * s) < c₀ / (2 * s) := by
        rw [div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * s)]; exact hc0_3a
      have hσ₀wval : σ₀ - w = 1 - 3 * a / (2 * s) := by
        rw [hσ₀def, hwdef]; ring
      linarith [hρ₀re1, hb2, hσ₀wval, h3ac]
    obtain ⟨hsq, hρ₀im0⟩ := hforce
    set β₁ : ℝ := ρ₀.re with hβ₁def
    have hρ₀eq : ρ₀ = (β₁ : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact hρ₀im0
    have hz : LFunction χ (β₁ : ℂ) = 0 := hρ₀eq ▸ hρ₀0
    have hβ1lt : β₁ < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
        (by rw [Complex.ofReal_re]; exact not_lt.mp hc) hz
    have hβ90 : 9 / 10 ≤ β₁ := by linarith [hρ₀re1, hσ₀w]
    have hlog4q : 0 < Real.log (4 * (q : ℝ)) := by apply Real.log_pos; linarith only [hqR1]
    have hlog4q_le : Real.log (4 * (q : ℝ)) ≤ 2 * s := by
      have hmono : Real.log (4 * (q : ℝ)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
        apply Real.log_le_log (by positivity)
        linarith only [mul_nonneg hqpos.le hTpos.le]
      linarith [hmono, hq]
    have hβ1_ge : 1 - 3 * w ≤ β₁ := by
      have hσ₀wval : σ₀ - w = 1 - 3 * w := by rw [hσ₀_2w]; ring
      linarith [hρ₀re1, hσ₀wval]
    have hβwin : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ := by
      have hkey : 3 * w ≤ (1 / 5000) / Real.log (4 * (q : ℝ)) := by
        rw [le_div_iff₀ hlog4q]
        linarith only [hasa, h2ws, h2w, hwpos, hadef, hc₀'3750,
            mul_le_mul_of_nonneg_left hlog4q_le (show (0 : ℝ) ≤ 3 * w by positivity)]
      linarith [hβ1_ge, hkey]
    have hsimple : analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 :=
      (landau_one_exceptional_at hχprim hχ1 hz hz hβwin hβwin).2
    set σ₀'' : ℝ := min σ₀ (β₁ - 2 * w) with hσ''def
    have hσ''le : σ₀'' ≤ σ₀ := min_le_left _ _
    have hσ''le2 : σ₀'' ≤ β₁ - 2 * w := min_le_right _ _
    have hσ''βsep : σ₀'' + w ≤ β₁ := by linarith [hσ''le2, hwpos]
    have hσ''dec : σ₀'' ≤ 1 - a / s := le_trans hσ''le hσ₀dec
    have hσ''1 : σ₀'' < 1 := lt_of_le_of_lt hσ''le hσ₀1
    have hσ''w : 9 / 10 ≤ σ₀'' - w := by
      have hA : 9 / 10 + w ≤ σ₀ := by rw [hσ₀_2w]; linarith [hw_bound]
      have hB : 9 / 10 + w ≤ β₁ - 2 * w := by linarith [hβ1_ge, hw_bound]
      have := le_min hA hB; rw [hσ''def]; linarith [this]
    have hσ''lo : 9 / 10 ≤ σ₀'' := by linarith [hσ''w, hwpos]
    have hzfexc : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀'' - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 →
        ρ = (β₁ : ℂ) := by
      intro ρ hρ0 hρre1 _hρre2 hρim
      have hρhalf : 1 / 2 ≤ ρ.re := by linarith [hρre1, hσ''w]
      have hσ''w_ge : 1 - 6 * w ≤ σ₀'' - w := by
        have hA : 1 - 6 * w + w ≤ σ₀ := by rw [hσ₀_2w]; linarith
        have hB : 1 - 6 * w + w ≤ β₁ - 2 * w := by linarith [hβ1_ge]
        have := le_min hA hB; rw [hσ''def]; linarith [this]
      have hρim0 : ρ.im = 0 := by
        by_contra hne
        have hor : χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0 := Or.inr hne
        have hb2 : ρ.re ≤ 1 - c₀ / (2 * s) :=
          dispatch_zero_re_le χ hc₀pos (hc₀ q χ hχprim hχ1) hq1 hspos hq hρ0 hρhalf hρim hor
        have hc0_6a : 6 * a < c₀ := by rw [hadef]; linarith only [hc₀'c₀, hc₀pos]
        have h6as : 6 * w < c₀ / (2 * s) := by
          rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * s)]; nlinarith [hc0_6a, h2ws]
        linarith [hρre1, hb2, hσ''w_ge, h6as]
      have hρeq : ρ = (ρ.re : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]
        · rw [Complex.ofReal_im]; exact hρim0
      have hzρ : LFunction χ (ρ.re : ℂ) = 0 := hρeq ▸ hρ0
      have hρwin : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ ρ.re := by
        have hρ_ge : 1 - 6 * w ≤ ρ.re := by linarith [hρre1, hσ''w_ge]
        have hkey : 6 * w ≤ (1 / 5000) / Real.log (4 * (q : ℝ)) := by
          rw [le_div_iff₀ hlog4q]
          linarith only [h2ws, hadef, hc₀'3750, mul_le_mul_of_nonneg_left
              hlog4q_le (show (0 : ℝ) ≤ 6 * w by positivity)]
        linarith [hρ_ge, hkey]
      have heqβ : ρ.re = β₁ := (landau_one_exceptional_at hχprim hχ1 hzρ hz hρwin hβwin).1
      rw [hρeq, heqβ]
    refine Or.inr ⟨β₁, hz, hsimple, hsq, ⟨hβ90, hβ1lt⟩, hβwin, ?_⟩
    exact le_trans
      (psi1_contour_shift_exceptional χ hχprim hq2 hx hTge2 hwpos hσ''w hσ''1 hσ''βsep hβ1lt
        hsimple hzfexc)
      (hE hx hT hσ''lo hσ''dec hB0 hBs)
  ·
    have hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False :=
      fun ρ h1 h2 h3 h4 => hbox ⟨ρ, h1, h2, h3, h4⟩
    refine Or.inl (le_trans (psi1_contour_shift χ hχprim hq2 hx hTge2 hwpos hσ₀w hσ₀1 hzf) ?_)
    exact hE hx hT hσ₀lo hσ₀dec hB0 hBs
end Salt.SW
end
section
namespace Salt.SW
open Salt.LS ArithmeticFunction Finset
theorem sum_vonMangoldt_multiples_le_log {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if p ∣ n then vonMangoldt n else 0) ≤ Real.log x := by
  set m := ⌊x⌋₊ with hm
  have hxpos : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hm0 : m ≠ 0 := by omega
  set K := Nat.log p m with hK
  have hpK_le : p ^ K ≤ m := Nat.pow_log_le_self p hm0
  have hsub : (p ^ K).divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_mem_divisors hd, ?_⟩
    exact le_trans (Nat.le_of_dvd (pow_pos hp.pos K) (Nat.dvd_of_mem_divisors hd)) hpK_le
  have hzero : ∀ n ∈ Finset.Icc 1 m, n ∉ (p ^ K).divisors →
      (if p ∣ n then vonMangoldt n else 0) = 0 := by
    intro n hn hnd
    by_cases hpn : p ∣ n
    · rw [if_pos hpn]
      by_contra hΛ
      apply hnd
      obtain ⟨r, k, hr, hk, hrk⟩ := vonMangoldt_ne_zero_iff.mp hΛ
      have hrp : r.Prime := Nat.prime_iff.mpr hr
      have hpr : p = r :=
        (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow (hrk ▸ hpn))
      have hnpk : n = p ^ k := by rw [hpr, hrk]
      have hkK : k ≤ K := by
        rw [hK]
        exact (Nat.le_log_iff_pow_le hp.one_lt hm0).mpr (hnpk ▸ (Finset.mem_Icc.mp hn).2)
      exact (Nat.mem_divisors_prime_pow hp K).mpr ⟨k, hkK, hnpk⟩
    · rw [if_neg hpn]
  rw [← Finset.sum_subset hsub hzero]
  have hcongr : ∑ d ∈ (p ^ K).divisors, (if p ∣ d then vonMangoldt d else 0)
      = ∑ d ∈ (p ^ K).divisors, vonMangoldt d := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨j, hjK, rfl⟩ := (Nat.mem_divisors_prime_pow hp K).mp hd
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [pow_zero, if_neg (by simp [Nat.dvd_one, hp.ne_one]), vonMangoldt_apply_one]
    · rw [if_pos (dvd_pow_self p hjpos.ne')]
  rw [hcongr, vonMangoldt_sum]
  have hle : ((p ^ K : ℕ) : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hpK_le) (Nat.floor_le hxpos)
  exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) hle
theorem norm_char_sub_primitiveCharacter_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) :
    ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖
      ≤ (if Nat.Coprime n q then (0 : ℝ) else 1) := by
  by_cases hcop : Nat.Coprime n q
  · rw [if_pos hcop]
    have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hcop.isCoprime
    simp only [Int.cast_natCast] at h
    rw [← h, sub_self, norm_zero]
  · rw [if_neg hcop]
    have hnu : ¬ IsUnit (n : ZMod q) := fun h => hcop ((ZMod.isUnit_iff_coprime n q).mp h)
    rw [MulChar.map_nonunit χ hnu, zero_sub, norm_neg]
    exact χ.primitiveCharacter.norm_le_one _
theorem sum_vonMangoldt_not_coprime_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
      ≤ (q.primeFactors.card : ℝ) * Real.log x := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hnn : ∀ (p' k : ℕ), (0 : ℝ) ≤ if p' ∣ k then vonMangoldt k else 0 := by
    intro p' k; split_ifs with h
    · exact vonMangoldt_nonneg
    · exact le_refl 0
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
        ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) := by
    intro n _
    by_cases hcop : Nat.Coprime n q
    · rw [if_pos hcop]
      exact Finset.sum_nonneg (fun p _ => hnn p n)
    · rw [if_neg hcop]
      have hg1 : Nat.gcd n q ≠ 1 := hcop
      have hpp : (Nat.gcd n q).minFac.Prime := Nat.minFac_prime hg1
      have hpg : (Nat.gcd n q).minFac ∣ Nat.gcd n q := Nat.minFac_dvd _
      have hpn : (Nat.gcd n q).minFac ∣ n := hpg.trans (Nat.gcd_dvd_left n q)
      have hpq : (Nat.gcd n q).minFac ∣ q := hpg.trans (Nat.gcd_dvd_right n q)
      have hpmem : (Nat.gcd n q).minFac ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpq, hq0⟩
      calc vonMangoldt n
          = (if (Nat.gcd n q).minFac ∣ n then vonMangoldt n else 0) := (if_pos hpn).symm
        _ ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) :=
            Finset.single_le_sum (fun p _ => hnn p n) hpmem
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if p ∣ n then vonMangoldt n else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log x :=
        Finset.sum_le_sum (fun p hp =>
          sum_vonMangoldt_multiples_le_log (Nat.prime_of_mem_primeFactors hp) hx)
    _ = (q.primeFactors.card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]
theorem psi1_transfer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖
      ≤ (q.primeFactors.card : ℝ) * Real.log x * x := by
  have hxpos : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hcomb : psi1Chi x χ - psi1Chi x χ.primitiveCharacter
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n) := by
    simp only [psi1Chi]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hcomb]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖(vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          vonMangoldt n * (if Nat.Coprime n q then (0 : ℝ) else 1) * x := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hxpos)
        have hxn0 : 0 ≤ x - (n : ℝ) := by linarith
        rw [norm_mul, norm_mul]
        have hΛnorm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
          rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        have hxnnorm : ‖((x : ℂ) - (n : ℂ))‖ = x - n := by
          rw [show ((x : ℂ) - (n : ℂ)) = (((x - n : ℝ)) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hxn0]
        rw [hΛnorm, hxnnorm]
        have hind : 0 ≤ (if Nat.Coprime n q then (0 : ℝ) else 1) := by
          split_ifs <;> norm_num
        have h1 : vonMangoldt n
              * ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖ * (x - n)
            ≤ vonMangoldt n * (if Nat.Coprime n q then (0 : ℝ) else 1) * (x - n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_char_sub_primitiveCharacter_le χ n)
              vonMangoldt_nonneg) hxn0
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg vonMangoldt_nonneg hind))
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n) * x := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        split_ifs <;> ring
    _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)) * x := by
        rw [Finset.sum_mul]
    _ ≤ (q.primeFactors.card : ℝ) * Real.log x * x :=
        mul_le_mul_of_nonneg_right (sum_vonMangoldt_not_coprime_le hx) hxpos
end Salt.SW
end
section
open Complex Filter DirichletCharacter Asymptotics
open scoped Topology
namespace Salt.SW
theorem primeFactors_card_le_self (q : ℕ) [NeZero q] : (q.primeFactors.card : ℝ) ≤ q := by
  have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
    intro p hp
    rw [Finset.mem_Icc]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp.one_lt.le,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hle : q.primeFactors.card ≤ q := by omega
  exact_mod_cast hle
theorem card_dirichletCharacter_le (q : ℕ) [NeZero q] :
    (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
  have h1 : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h1
  rw [show Fintype.card (DirichletCharacter ℂ q) = q.totient from h1]
  exact_mod_cast Nat.totient_le q
theorem norm_exc_term (x β : ℝ) (hx : 0 < x) (hβ : 0 < β) :
    ‖(x : ℂ) ^ ((β : ℂ) + 1) / ((β : ℂ) * ((β : ℂ) + 1))‖
      = x ^ (β + 1) / (β * (β + 1)) := by
  have hnum : ‖(x:ℂ)^((β:ℂ)+1)‖ = x^(β+1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hden : ‖(β:ℂ)*((β:ℂ)+1)‖ = β*(β+1) := by
    rw [norm_mul]
    have h1 : ‖(β:ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]
    have h2 : ‖(β:ℂ)+1‖ = β+1 := by
      rw [show (β:ℂ)+1 = ((β+1:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h1, h2]
  rw [norm_div, hnum, hden]
end Salt.SW
end
def Gap970 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
        ∀ β : ℝ,
          (0 < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
            c ≤ (1 - β) * Real.log (q : ℝ)
def EffectivePsi : Prop := ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))
def PrimeAP : Prop := ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |(((Finset.range (⌊max (0+X) 0⌋₊+1)).filter (fun p : ℕ =>
        p.Prime ∧ 0 < (p:ℝ) ∧ (p:ℝ) ≤ 0+X ∧ Int.ModEq (q:ℤ) (p:ℤ) r)).card:ℝ)-
        (∫ t in (2:ℝ)..X, 1 / Real.log t)/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3))
namespace OAI
namespace Erdos970
section
namespace Erdos970Dependency.SiegelWalfisz
open Finset
noncomputable def intervalPrimes (x H : ℝ) (q : ℕ) (r : ℤ) : Finset ℕ :=
  (range (⌊max (x+H) 0⌋₊+1)).filter (fun p =>
    p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+H ∧ Int.ModEq (q:ℤ) (p:ℤ) r)
theorem mem_intervalPrimes (x H : ℝ) (q : ℕ) (r : ℤ) (p : ℕ) :
    p ∈ intervalPrimes x H q r ↔
      p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+H ∧ Int.ModEq (q:ℤ) (p:ℤ) r := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),h⟩
    exact (Nat.le_floor_iff (le_max_right _ _)).mpr (h.2.2.1.trans (le_max_left _ _))
end Erdos970Dependency.SiegelWalfisz
end
end Erdos970
end OAI
section
namespace Erdos970
open Real Set MeasureTheory Filter
lemma continuousOn_log0 :
    ContinuousOn (fun x ↦ -1 / (x * log x ^ 2)) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)
lemma integral_log_inv (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in a..b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in a..b, ((log t)^2)⁻¹ := by
  rw [le_iff_lt_or_eq] at hb
  rcases hb with hb | rfl; swap
  · simp only [intervalIntegral.integral_same, sub_self, add_zero]
  · have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (log x)⁻¹)
      (u' := fun x => -1 / (x * (log x)^2))
      (v := fun x => x)
      (v' := fun _ => 1) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_eq_union, Set.Icc_eq_empty (lt_iff_not_ge |>.1 hb), Set.union_empty] at hx
        obtain ⟨hx1, _⟩ := hx
        rw [show (-1 / (x * log x ^ 2)) = (-1 / log x ^ 2) * (x⁻¹) by
          rw [mul_comm x]; field_simp]
        apply HasDerivAt.comp
          (h := fun t => log t) (h₂ := fun t => t⁻¹) (x := x)
        · simpa using! HasDerivAt.inv (c := fun t : ℝ => t) (c' := 1) (x := log x)
            (hasDerivAt_id' (log x))
            (by simp only [ne_eq, log_eq_zero, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        · apply hasDerivAt_log; linarith)
      (fun x _ => hasDerivAt_id' x)
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hb)]
        apply ContinuousOn.integrableOn_Icc
        refine continuousOn_log0.mono fun x hx ↦ ?_
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hx ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by
        constructor <;>
        apply MeasureTheory.integrable_const)
    simp only [mul_one] at this
    rw [this]
    simp_rw [neg_div, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (le_of_lt hb),
      intervalIntegral.integral_of_le (le_of_lt hb),
      ← MeasureTheory.integral_neg]
    simp_rw [neg_neg]
    refine integral_congr_ae ?_
    · rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
      · refine .of_forall fun x hx => ?_
        simp only [Set.mem_Ioc, one_div, mul_inv_rev, mul_assoc] at hx ⊢
        rw [inv_mul_cancel₀, mul_one]
        linarith
      exact measurableSet_Ioc
end Erdos970
end
namespace OAI
namespace Erdos970
section
namespace Erdos970Dependency.SiegelWalfisz
noncomputable def rieszWeight (x : ℝ) : ℝ := max (1-x) 0
lemma rieszWeight_nonneg (x : ℝ) : 0 ≤ rieszWeight x := le_max_right _ _
lemma rieszWeight_le_one {x : ℝ} (hx : 0 ≤ x) : rieszWeight x ≤ 1 := by
  unfold rieszWeight
  exact max_le (by linarith) zero_le_one
lemma rieszWeight_eq_zero {x : ℝ} (hx : 1 ≤ x) : rieszWeight x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)
noncomputable def rieszSum (f : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊X⌋₊+1), f n*(rieszWeight ((n:ℝ)/X):ℂ)
lemma tsum_riesz_eq_finite (f : ℕ → ℂ) {X : ℝ} (hX : 0 < X) :
    (∑' n:ℕ, f n*(rieszWeight ((n:ℝ)/X):ℂ)) = rieszSum f X := by
  unfold rieszSum
  apply tsum_eq_sum
  intro n hn
  have hn' : ⌊X⌋₊ < n := by simp only [Finset.mem_range] at hn; omega
  have hXn : X < (n:ℝ) := (Nat.floor_lt hX.le).mp hn'
  have hw : rieszWeight ((n:ℝ)/X) = 0 := rieszWeight_eq_zero
    ((le_div_iff₀ hX).mpr (by linarith))
  rw [hw,Complex.ofReal_zero,mul_zero]
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
noncomputable def rieszDifferenceWeight (delta u : ℝ) : ℝ :=
  (max (1+delta-u) 0-max (1-u) 0)/delta
lemma rieszWeight_scaled {delta : ℝ} (hd : 0 < delta) (u : ℝ) :
    (1+delta)*rieszWeight (u/(1+delta)) = max (1+delta-u) 0 := by
  have hp : 0 < 1+delta := by linarith
  by_cases hu : u ≤ 1+delta
  · have hratio : u/(1+delta) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    simp only [rieszWeight,max_eq_left (sub_nonneg.mpr hratio),max_eq_left (sub_nonneg.mpr hu)]
    field_simp
  · have hratio : 1 ≤ u/(1+delta) := (le_div_iff₀ hp).mpr (by linarith)
    simp only [rieszWeight,max_eq_right (sub_nonpos.mpr hratio),
      max_eq_right (show 1+delta-u ≤ 0 by linarith),mul_zero]
lemma rieszDifferenceWeight_eq {delta : ℝ} (hd : 0 < delta) (u : ℝ) :
    rieszDifferenceWeight delta u =
      ((1+delta)*rieszWeight (u/(1+delta))-rieszWeight u)/delta := by
  rw [rieszWeight_scaled hd]
  rfl
lemma rieszDifferenceWeight_nonneg {delta : ℝ} (hd : 0 < delta) (u : ℝ) :
    0 ≤ rieszDifferenceWeight delta u := by
  unfold rieszDifferenceWeight
  apply div_nonneg _ hd.le
  exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
lemma rieszDifferenceWeight_le_one {delta : ℝ} (hd : 0 < delta) (u : ℝ) :
    rieszDifferenceWeight delta u ≤ 1 := by
  have hm : max (1+delta-u) 0 ≤ max (1-u) 0+delta := by
    apply max_le
    · have h := le_max_left (1-u) 0
      linarith
    · have h := le_max_right (1-u) 0
      linarith
  unfold rieszDifferenceWeight
  exact (div_le_iff₀ hd).mpr (by linarith)
lemma rieszDifferenceWeight_eq_one {delta u : ℝ} (hd : 0 < delta) (hu : u ≤ 1) :
    rieszDifferenceWeight delta u = 1 := by
  unfold rieszDifferenceWeight
  rw [max_eq_left (show 0 ≤ 1+delta-u by linarith),max_eq_left (show 0 ≤ 1-u by linarith)]
  have he : 1+delta-u-(1-u) = delta := by ring
  rw [he,div_self hd.ne']
lemma rieszDifferenceWeight_eq_zero {delta u : ℝ} (hd : 0 < delta) (hu : 1+delta ≤ u) :
    rieszDifferenceWeight delta u = 0 := by
  simp only [rieszDifferenceWeight,max_eq_right (show 1+delta-u ≤ 0 by linarith),
    max_eq_right (show 1-u ≤ 0 by linarith),sub_self,zero_div]
lemma riesz_rescaled_difference {delta X : ℝ} (hd : 0 < delta) (_hX : 0 < X) (n : ℝ) :
    ((1+delta)*rieszWeight (n/((1+delta)*X))-rieszWeight (n/X))/delta =
      rieszDifferenceWeight delta (n/X) := by
  rw [rieszDifferenceWeight_eq hd]
  have he : n/((1+delta)*X) = (n/X)/(1+delta) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
open scoped BigOperators
noncomputable def sharpSum (f : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊X⌋₊+1), f n
noncomputable def rieszRecovery (f : ℕ → ℂ) (X delta : ℝ) : ℂ :=
  (((1+delta:ℝ):ℂ)*rieszSum f ((1+delta)*X)-rieszSum f X)/(delta:ℂ)
lemma rieszSum_extend (f : ℕ → ℂ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    rieszSum f X = ∑ n ∈ Finset.range (⌊Y⌋₊+1), f n*(rieszWeight ((n:ℝ)/X):ℂ) := by
  rw [← tsum_riesz_eq_finite f hX]
  apply tsum_eq_sum
  intro n hn
  have hn' : ⌊Y⌋₊ < n := by simp only [Finset.mem_range] at hn; omega
  have hYn : Y < (n:ℝ) := (Nat.floor_lt (hX.le.trans hXY)).mp hn'
  have hw := rieszWeight_eq_zero (x := (n:ℝ)/X) ((le_div_iff₀ hX).mpr (by linarith))
  rw [hw,Complex.ofReal_zero,mul_zero]
lemma rieszRecovery_eq_sum (f : ℕ → ℂ) {X delta : ℝ} (hX : 0 < X) (hd : 0 < delta) :
    rieszRecovery f X delta =
      ∑ n ∈ Finset.range (⌊(1+delta)*X⌋₊+1), f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ) := by
  have hXY : X ≤ (1+delta)*X := by nlinarith [mul_pos hd hX]
  unfold rieszRecovery
  rw [rieszSum_extend f hX hXY]
  unfold rieszSum
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  have hw := congrArg Complex.ofReal (riesz_rescaled_difference hd hX (n:ℝ))
  push_cast at hw
  calc
    _ = f n * ((((1+delta:ℝ):ℂ)*(rieszWeight ((n:ℝ)/((1+delta)*X)):ℂ)-
        (rieszWeight ((n:ℝ)/X):ℂ))/(delta:ℂ)) := by ring
    _ = _ := by push_cast; rw [hw]
lemma rieszRecovery_sub_sharp (f : ℕ → ℂ) {X delta : ℝ} (hX : 0 < X) (hd : 0 < delta) :
    rieszRecovery f X delta-sharpSum f X =
      ∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊(1+delta)*X⌋₊+1),
        f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ) := by
  have hXY : X ≤ (1+delta)*X := by nlinarith [mul_pos hd hX]
  have hfloor : ⌊X⌋₊+1 ≤ ⌊(1+delta)*X⌋₊+1 := Nat.add_le_add_right (Nat.floor_mono hXY) 1
  have hprefix : (∑ n ∈ Finset.range (⌊X⌋₊+1),
      f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ)) = sharpSum f X := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ ⌊X⌋₊ := by simp only [Finset.mem_range] at hn; omega
    have hnX : (n:ℝ) ≤ X := (show (n:ℝ) ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hn').trans (Nat.floor_le hX.le)
    rw [rieszDifferenceWeight_eq_one hd ((div_le_iff₀ hX).mpr (by linarith)),Complex.ofReal_one,mul_one]
  have hs := Finset.sum_range_add_sum_Ico (fun n:ℕ => f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ)) hfloor
  rw [hprefix] at hs
  rw [rieszRecovery_eq_sum f hX hd,← hs,add_sub_cancel_left]
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open scoped BigOperators
theorem norm_rieszRecovery_sub_sharp (f : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ Real.log (n:ℝ))
    {X delta : ℝ} (hX : 1 ≤ X) (hd : 0 < delta) :
    ‖rieszRecovery f X delta-sharpSum f X‖ ≤ (delta*X+1)*Real.log ((1+delta)*X) := by
  have hXp : 0 < X := by linarith
  let Y : ℝ := (1+delta)*X
  have hXY : X ≤ Y := by dsimp only [Y]; nlinarith [mul_pos hd hXp]
  have hY1 : 1 ≤ Y := hX.trans hXY
  have hYp : 0 < Y := by linarith
  have hfloor : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hXY
  let S := Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1)
  have hcard : (S.card:ℝ) ≤ delta*X+1 := by
    dsimp only [S]
    rw [Nat.card_Ico,Nat.cast_sub (Nat.add_le_add_right hfloor 1)]
    push_cast
    have hy := Nat.floor_le hYp.le
    have hx := Nat.lt_floor_add_one X
    dsimp only [Y] at hy
    nlinarith
  have hpoint (n:ℕ) (hn : n ∈ S) :
      ‖f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ)‖ ≤ Real.log Y := by
    have hn' := Finset.mem_Ico.mp hn
    have hnp : 0 < n := by omega
    have hnf : n ≤ ⌊Y⌋₊ := by omega
    have hnY : (n:ℝ) ≤ Y := (show (n:ℝ) ≤ (⌊Y⌋₊:ℝ) by exact_mod_cast hnf).trans (Nat.floor_le hYp.le)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (rieszDifferenceWeight_nonneg hd _)]
    calc
      _ ≤ ‖f n‖ := by
        have h := mul_le_mul_of_nonneg_left (rieszDifferenceWeight_le_one hd ((n:ℝ)/X)) (norm_nonneg (f n))
        simpa only [mul_one] using h
      _ ≤ Real.log (n:ℝ) := hcoeff n hnp
      _ ≤ Real.log Y := Real.log_le_log (by exact_mod_cast hnp) hnY
  rw [rieszRecovery_sub_sharp f hXp hd]
  change ‖∑ n ∈ S, f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ)‖ ≤ (delta*X+1)*Real.log Y
  calc
    _ ≤ ∑ n ∈ S, ‖f n*(rieszDifferenceWeight delta ((n:ℝ)/X):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log Y := Finset.sum_le_sum hpoint
    _ = (S.card:ℝ)*Real.log Y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hY1)
lemma norm_rieszRecovery_le (f : ℕ → ℂ) (X : ℝ) {delta : ℝ} (hd : 0 < delta) :
    ‖rieszRecovery f X delta‖ ≤
      ((1+delta)*‖rieszSum f ((1+delta)*X)‖+‖rieszSum f X‖)/delta := by
  unfold rieszRecovery
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ ‖((1+delta:ℝ):ℂ)*rieszSum f ((1+delta)*X)‖+‖rieszSum f X‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+delta)]
theorem sharpSum_norm_le_riesz (f : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ Real.log (n:ℝ))
    {X delta : ℝ} (hX : 1 ≤ X) (hd : 0 < delta) :
    ‖sharpSum f X‖ ≤
      ((1+delta)*‖rieszSum f ((1+delta)*X)‖+‖rieszSum f X‖)/delta +
        (delta*X+1)*Real.log ((1+delta)*X) := by
  have he := norm_rieszRecovery_sub_sharp f hcoeff hX hd
  have hr := norm_rieszRecovery_le f X hd
  have ht := norm_add_le (sharpSum f X-rieszRecovery f X delta) (rieszRecovery f X delta)
  rw [sub_add_cancel,norm_sub_rev] at ht
  linarith
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
lemma character_vonMangoldt_norm_le {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (n : ℕ) :
    ‖chi n*(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤ Real.log (n:ℝ) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
  calc
    _ ≤ ArithmeticFunction.vonMangoldt n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (chi.norm_le_one n)
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    _ ≤ _ := ArithmeticFunction.vonMangoldt_le_log
lemma isUnit_intCast_of_isCoprime {q : ℕ} {r : ℤ} (hr : IsCoprime r (q:ℤ)) :
    IsUnit (r:ZMod q) := by
  obtain ⟨u,v,huv⟩ := hr
  have hc : (u:ZMod q)*(r:ZMod q)+(v:ZMod q)*(q:ZMod q)=1 := by
    have h := congrArg (fun z:ℤ => (z:ZMod q)) huv
    push_cast at h
    exact h
  simp only [ZMod.natCast_self,mul_zero,add_zero] at hc
  apply isUnit_of_dvd_one
  exact ⟨(u:ZMod q),by simpa only [mul_comm] using hc.symm⟩
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open scoped BigOperators
open scoped Classical
noncomputable def principalDifference (q : ℕ) [NeZero q] (n : ℕ) : ℂ :=
  (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)-
    (ArithmeticFunction.vonMangoldt n:ℂ)
lemma principalDifference_norm_le (q : ℕ) [NeZero q] (n : ℕ) :
    ‖principalDifference q n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  unfold principalDifference
  by_cases hu : IsUnit (n:ZMod q)
  · rw [MulChar.one_apply hu,one_mul,sub_self,norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · rw [MulChar.map_nonunit _ hu,zero_mul,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
lemma excluded_primePower_dvd_power (q : ℕ) [NeZero q] {N n : ℕ}
    (hn : n ≤ N) (hLambda : ArithmeticFunction.vonMangoldt n ≠ 0)
    (hu : ¬IsUnit (n:ZMod q)) : n ∣ q^(Nat.log 2 N) := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLambda)
  have hpq : p ∣ q := by
    by_contra h
    apply hu
    rw [← he,Nat.cast_pow]
    exact ((ZMod.isUnit_prime_iff_not_dvd hp).mpr h).pow k
  have h2 : 2^k ≤ n := by rw [← he]; gcongr; exact hp.two_le
  have hkN : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (h2.trans hn)
  rw [← he]
  exact (pow_dvd_pow p hkN).trans (pow_dvd_pow_of_dvd hpq _)
lemma principalDifference_eq_zero_of_not_dvd (q : ℕ) [NeZero q] {N n : ℕ}
    (hn : n ≤ N) (hnd : ¬n ∣ q^(Nat.log 2 N)) : principalDifference q n = 0 := by
  by_cases hl : ArithmeticFunction.vonMangoldt n = 0
  · simp only [principalDifference,hl,Complex.ofReal_zero,mul_zero,sub_self]
  · by_cases hu : IsUnit (n:ZMod q)
    · simp only [principalDifference,MulChar.one_apply hu,one_mul,sub_self]
    · exact (hnd (excluded_primePower_dvd_power q hn hl hu)).elim
theorem norm_principal_sharp_difference (q : ℕ) [NeZero q] (X : ℝ) :
    ‖sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
      sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
      (Nat.log 2 ⌊X⌋₊:ℝ)*Real.log (q:ℝ) := by
  let K : ℕ := Nat.log 2 ⌊X⌋₊
  let N := Finset.range (⌊X⌋₊+1)
  let D := (q^K).divisors
  let S := N ∩ D
  have hqpow : q^K ≠ 0 := pow_ne_zero _ (NeZero.ne q)
  have hsub : S ⊆ N := Finset.inter_subset_left
  have hsum : (∑ n ∈ S, principalDifference q n) = ∑ n ∈ N, principalDifference q n := by
    apply Finset.sum_subset hsub
    intro n hn hnS
    have hn' : n ≤ ⌊X⌋₊ := by simpa only [N,Finset.mem_range,Nat.lt_add_one_iff] using hn
    apply principalDifference_eq_zero_of_not_dvd q hn'
    intro hd
    apply hnS
    exact Finset.mem_inter.mpr ⟨hn,Nat.mem_divisors.mpr ⟨hd,hqpow⟩⟩
  unfold sharpSum
  rw [← Finset.sum_sub_distrib]
  change ‖∑ n ∈ N, principalDifference q n‖ ≤ (K:ℝ)*Real.log (q:ℝ)
  rw [← hsum]
  calc
    _ ≤ ∑ n ∈ S, ‖principalDifference q n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum (fun n _ => principalDifference_norm_le q n)
    _ ≤ ∑ n ∈ D, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^K:ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]
lemma natLog_floor_le_realLog {X : ℝ} (hX : 1 ≤ X) :
    (Nat.log 2 ⌊X⌋₊:ℝ) ≤ Real.log X/Real.log 2 := by
  have hfloor : ⌊X⌋₊ ≠ 0 := by
    intro hz
    have h := Nat.lt_floor_add_one X
    rw [hz] at h
    norm_num at h
    linarith
  have hNat := Nat.pow_log_le_self 2 hfloor
  have hp : (2:ℝ)^(Nat.log 2 ⌊X⌋₊) ≤ X :=
    (show (2:ℝ)^(Nat.log 2 ⌊X⌋₊) ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hNat).trans
      (Nat.floor_le (by linarith))
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 ⌊X⌋₊)) hp
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog
theorem norm_principal_sharp_difference_real (q : ℕ) [NeZero q] {X : ℝ} (hX : 1 ≤ X) :
    ‖sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
      sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
      (Real.log X/Real.log 2)*Real.log (q:ℝ) := by
  apply (norm_principal_sharp_difference q X).trans
  exact mul_le_mul_of_nonneg_right (natLog_floor_le_realLog hX)
    (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)))
end Erdos970Dependency.SiegelWalfisz
end
section
namespace ErdosPrimeInputs.PrimeCountAbel
open MeasureTheory Set
noncomputable def logarithmicIntegral (x : ℝ) : ℝ := ∫ t in 2..x, 1 / Real.log t
noncomputable def mainKernel (t : ℝ) : ℝ := 1 / Real.log t ^ 2
lemma mainKernel_continuous {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn mainKernel (Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  apply ContinuousAt.continuousWithinAt
  unfold mainKernel
  fun_prop (disch := simp [hlt0])
lemma mainKernel_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable mainKernel volume a b :=
  (mainKernel_continuous ha).intervalIntegrable_of_Icc hab
end ErdosPrimeInputs.PrimeCountAbel
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology BigOperators
noncomputable def residuePsi {q : ℕ} (a : ZMod q) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊X⌋₊+1), ArithmeticFunction.vonMangoldt.residueClass a n
lemma residuePsi_character_sum {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) (X : ℝ) :
    (residuePsi a X:ℂ) = (q.totient:ℂ)⁻¹ *
      ∑ chi : DirichletCharacter ℂ q, chi a⁻¹ *
        sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X := by
  classical
  unfold residuePsi
  rw [Complex.ofReal_sum]
  simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro chi _
  unfold sharpSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring
lemma residuePsi_error_le {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) (X E : ℝ)
    (herror : ∀ chi : DirichletCharacter ℂ q,
      ‖sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0)‖ ≤ E) :
    ‖(residuePsi a X:ℂ)-(X:ℂ)/(q.totient:ℂ)‖ ≤ E := by
  classical
  have hai : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  have hmain : (∑ chi : DirichletCharacter ℂ q,
      chi a⁻¹ * (if chi=1 then (X:ℂ) else 0)) = (X:ℂ) := by
    simp [MulChar.one_apply hai]
  have hsum : (∑ chi : DirichletCharacter ℂ q, chi a⁻¹ *
      (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0))) =
      (∑ chi : DirichletCharacter ℂ q, chi a⁻¹ *
        sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X)-(X:ℂ) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,hmain]
  have he : (residuePsi a X:ℂ)-(X:ℂ)/(q.totient:ℂ) =
      (q.totient:ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ q, chi a⁻¹ *
      (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0)) := by
    rw [residuePsi_character_sum a ha X,hsum]
    ring
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hterm (chi : DirichletCharacter ℂ q) :
      ‖chi a⁻¹ * (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0))‖ ≤ E := by
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_right (chi.norm_le_one a⁻¹)
      (norm_nonneg (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0)))
    simp only [one_mul] at h
    exact h.trans (herror chi)
  have hnorm : ‖∑ chi : DirichletCharacter ℂ q, chi a⁻¹ *
      (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0))‖ ≤ (q.totient:ℝ)*E := by
    calc
      _ ≤ ∑ chi : DirichletCharacter ℂ q, ‖chi a⁻¹ *
          (sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
            (if chi=1 then (X:ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _chi : DirichletCharacter ℂ q, E := Finset.sum_le_sum (fun chi _ => hterm chi)
      _ = _ := by simp [hcard]
  rw [he,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (q.totient:ℝ)⁻¹*((q.totient:ℝ)*E) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = E := by rw [← mul_assoc,inv_mul_cancel₀ hphi.ne',one_mul]
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology BigOperators
noncomputable def residuePrimeWeight {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0
noncomputable def residueTheta {q : ℕ} (a : ZMod q) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊X⌋₊+1), residuePrimeWeight a n
lemma residuePrimeWeight_eq {q : ℕ} (a : ZMod q) (n : ℕ) :
    residuePrimeWeight a n = if n.Prime ∧ (n:ZMod q)=a then Real.log n else 0 := by
  classical
  by_cases hp : n.Prime
  · by_cases ha : (n:ZMod q)=a
    · simp [residuePrimeWeight,ArithmeticFunction.vonMangoldt.residueClass,hp,ha,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [residuePrimeWeight,ArithmeticFunction.vonMangoldt.residueClass,hp,ha]
  · simp [residuePrimeWeight,hp]
lemma residuePsi_sub_theta_bounds {q : ℕ} (a : ZMod q) (X : ℝ) :
    0 ≤ residuePsi a X-residueTheta a X ∧
    residuePsi a X-residueTheta a X ≤ Chebyshev.psi X-Chebyshev.theta X := by
  classical
  rw [residuePsi,residueTheta,← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro n _
    unfold residuePrimeWeight
    split_ifs
    · simp only [sub_self,le_refl]
    · simpa only [sub_zero] using ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  · rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Finset.sum_filter,
      ← Finset.sum_sub_distrib,← Nat.range_succ_eq_Icc_zero]
    apply Finset.sum_le_sum
    intro n _
    unfold residuePrimeWeight
    by_cases hp : n.Prime
    · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa only [hp,ite_false,sub_zero] using ArithmeticFunction.vonMangoldt.residueClass_le a n
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Finset _root_.MeasureTheory
open scoped Topology BigOperators
lemma intervalPrimes_zero_eq {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (r : ℤ) :
    intervalPrimes 0 X q r = (range (⌊X⌋₊+1)).filter
      (fun n:ℕ => n.Prime ∧ (n:ZMod q)=(r:ZMod q)) := by
  classical
  ext n
  have hm : (n:ZMod q)=(r:ZMod q) ↔ Int.ModEq (q:ℤ) (n:ℤ) r := by
    simpa using (ZMod.intCast_eq_intCast_iff (n:ℤ) r q)
  rw [mem_intervalPrimes,mem_filter,mem_range,hm]
  constructor
  · rintro ⟨hp,_,hn,hr⟩
    refine ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hX).mpr ?_),hp,hr⟩
    simpa only [zero_add] using hn
  · rintro ⟨hn,hp,hr⟩
    refine ⟨hp,by exact_mod_cast hp.pos,?_,hr⟩
    simpa only [zero_add] using (Nat.le_floor_iff hX).mp (Nat.le_of_lt_succ hn)
lemma intervalPrimes_card_eq_sum_weight {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (r : ℤ) :
    ((intervalPrimes 0 X q r).card:ℝ) =
      ∑ n ∈ Icc 0 ⌊X⌋₊, (Real.log n)⁻¹ * residuePrimeWeight (r:ZMod q) n := by
  classical
  rw [intervalPrimes_zero_eq hX,card_eq_sum_ones,Nat.range_succ_eq_Icc_zero,sum_filter]
  push_cast
  apply sum_congr rfl
  intro n _
  rw [residuePrimeWeight_eq]
  by_cases hp : n.Prime ∧ (n:ZMod q)=(r:ZMod q)
  · have hl : Real.log (n:ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one
      (by exact_mod_cast hp.1.pos) (by exact_mod_cast hp.1.ne_one)
    simp [hp,hl]
  · simp [hp]
lemma residueTheta_kernel_integrable (q : ℕ) (a : ZMod q) (X : ℝ) :
    IntegrableOn (fun t => residueTheta a t/(t*Real.log t^2)) (Set.Icc 2 X) volume := by
  conv => arg 1; ext; rw [residueTheta,Nat.range_succ_eq_Icc_zero,div_eq_mul_one_div,mul_comm]
  refine integrableOn_mul_sum_Icc _ (by norm_num) <| ContinuousOn.integrableOn_Icc ?_
  intro x hx
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hl0 : Real.log x ≠ 0 := (Real.log_pos (by linarith [hx.1])).ne'
  have hd : x*Real.log x^2 ≠ 0 := mul_ne_zero hx0 (pow_ne_zero 2 hl0)
  exact ContinuousAt.continuousWithinAt (by fun_prop)
theorem intervalPrimes_card_eq_theta {X : ℝ} (hX : 2 ≤ X) (q : ℕ) (r : ℤ) :
    ((intervalPrimes 0 X q r).card:ℝ) =
      residueTheta (r:ZMod q) X/Real.log X +
        ∫ t in 2..X, residueTheta (r:ZMod q) t/(t*Real.log t^2) := by
  rw [intervalPrimes_card_eq_sum_weight (by linarith) q r]
  rw [sum_mul_eq_sub_integral_mul₁ (residuePrimeWeight (r:ZMod q))
    (f := fun n => (Real.log n)⁻¹) (by simp [residuePrimeWeight])
    (by simp [residuePrimeWeight]),← intervalIntegral.integral_of_le hX]
  · have hi (f : ℝ → ℝ) :
        ∫ u in 2..X, deriv (fun x => (Real.log x)⁻¹) u*f u =
        ∫ u in 2..X, f u * -(u*Real.log u^2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ => by simp [field]
    rw [hi]
    simp only [residueTheta,Nat.range_succ_eq_Icc_zero,div_eq_mul_inv,mul_neg,
      intervalIntegral.integral_neg,sub_neg_eq_add]
    ring
  · intro z hz
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hl0 : Real.log z ≠ 0 := (Real.log_pos (by linarith [hz.1])).ne'
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z hz => ContinuousWithinAt.congr ?_
      (fun _ _ => Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hl0 : Real.log z^2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [hz.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.MeasureTheory
open scoped Topology BigOperators
open ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral mainKernel)
noncomputable def residueErrorKernel {q : ℕ} (a : ZMod q) (t : ℝ) : ℝ :=
  residueTheta a t/(t*Real.log t^2)-mainKernel t/(q.totient:ℝ)
lemma residueErrorKernel_integrable {q : ℕ} (a : ZMod q) {u v : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) : IntervalIntegrable (residueErrorKernel a) volume u v := by
  apply IntervalIntegrable.sub
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    exact (residueTheta_kernel_integrable q a v).mono_set (Set.Icc_subset_Icc_left hu)
  · exact (ErdosPrimeInputs.PrimeCountAbel.mainKernel_integrable hu huv).div_const _
lemma residueErrorKernel_eq {q : ℕ} (a : ZMod q) {t : ℝ} (ht : 0 < t) :
    residueErrorKernel a t = (residueTheta a t-t/(q.totient:ℝ))/(t*Real.log t^2) := by
  unfold residueErrorKernel mainKernel
  field_simp
theorem intervalPrimes_error_eq {X : ℝ} (hX : 2 ≤ X) (q : ℕ) (r : ℤ) :
    ((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ) =
      2/((q.totient:ℝ)*Real.log 2) +
        (residueTheta (r:ZMod q) X-X/(q.totient:ℝ))/Real.log X +
          ∫ t in 2..X, residueErrorKernel (r:ZMod q) t := by
  have hli := _root_.Erdos970.integral_log_inv 2 X (by norm_num) hX
  have hi : (∫ t in 2..X, residueErrorKernel (r:ZMod q) t) =
      (∫ t in 2..X, residueTheta (r:ZMod q) t/(t*Real.log t^2)) -
        (∫ t in 2..X, mainKernel t)/(q.totient:ℝ) := by
    unfold residueErrorKernel
    rw [intervalIntegral.integral_sub,
      intervalIntegral.integral_div]
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
        (residueTheta_kernel_integrable q _ X)
    · exact (ErdosPrimeInputs.PrimeCountAbel.mainKernel_integrable (by norm_num) hX).div_const _
  rw [intervalPrimes_card_eq_theta hX,hi]
  unfold logarithmicIntegral mainKernel
  simp only [one_div]
  rw [hli]
  ring
lemma residueTheta_nonneg {q : ℕ} (a : ZMod q) (t : ℝ) : 0 ≤ residueTheta a t := by
  apply Finset.sum_nonneg
  intro n _
  unfold residuePrimeWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  · exact le_refl 0
lemma residueTheta_le_theta {q : ℕ} (a : ZMod q) (t : ℝ) :
    residueTheta a t ≤ Chebyshev.theta t := by
  classical
  rw [residueTheta,Chebyshev.theta_eq_sum_Icc,Finset.sum_filter,Nat.range_succ_eq_Icc_zero]
  apply Finset.sum_le_sum
  intro n _
  unfold residuePrimeWeight
  by_cases hp : n.Prime
  · simpa only [hp,ite_true,ArithmeticFunction.vonMangoldt_apply_prime hp] using
      ArithmeticFunction.vonMangoldt.residueClass_le a n
  · simp [hp]
lemma residueErrorKernel_coarse {q : ℕ} [NeZero q] (a : ZMod q) {t : ℝ} (ht : 2 ≤ t) :
    |residueErrorKernel a t| ≤ (Real.log 4+1)/(Real.log 2)^2 := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have hphi : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdiv : t/(q.totient:ℝ) ≤ t := div_le_self ht0.le hphi
  have hnum : |residueTheta a t-t/(q.totient:ℝ)| ≤ (Real.log 4+1)*t := by
    calc
      _ ≤ |residueTheta a t|+|t/(q.totient:ℝ)| := abs_sub _ _
      _ = residueTheta a t+t/(q.totient:ℝ) := by rw [abs_of_nonneg (residueTheta_nonneg a t),abs_of_nonneg (by positivity)]
      _ ≤ Real.log 4*t+t := add_le_add ((residueTheta_le_theta a t).trans
        (Chebyshev.theta_le_log4_mul_x ht0.le)) hdiv
      _ = _ := by ring
  rw [residueErrorKernel_eq a ht0,abs_div,abs_of_pos (by positivity : 0 < t*Real.log t^2)]
  calc
    _ ≤ ((Real.log 4+1)*t)/(t*Real.log t^2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.log 4+1)/Real.log t^2 := by field_simp
    _ ≤ _ := by
      have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (sq_le_sq₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).le hl.le |>.mpr hlog)
lemma residueErrorKernel_low_integral {q : ℕ} [NeZero q] (a : ZMod q) {Y : ℝ} (hY : 2 ≤ Y) :
    |∫ t in 2..Y, residueErrorKernel a t| ≤ (Real.log 4+1)/(Real.log 2)^2*Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=2) (b:=Y)
    (f:=residueErrorKernel a) (C:=(Real.log 4+1)/(Real.log 2)^2) (fun t ht => by
      rw [Set.uIoc_of_le hY] at ht
      simpa only [Real.norm_eq_abs] using residueErrorKernel_coarse a ht.1.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Y-2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
noncomputable def cubeHeight (X : ℝ) : ℝ := (Real.log X)^((1:ℝ)/3)
lemma cubeHeight_pos {X : ℝ} (hX : 1 < X) : 0 < cubeHeight X :=
  Real.rpow_pos_of_pos (Real.log_pos hX) _
lemma cubeHeight_pow_three {X : ℝ} (hX : 1 ≤ X) : (cubeHeight X)^3 = Real.log X := by
  unfold cubeHeight
  rw [← Real.rpow_mul_natCast (Real.log_nonneg hX)]
  norm_num
lemma cubeHeight_mono {X Y : ℝ} (hX : 1 < X) (hXY : X ≤ Y) : cubeHeight X ≤ cubeHeight Y :=
  Real.rpow_le_rpow (Real.log_pos hX).le (Real.log_le_log (by linarith) hXY) (by norm_num)
lemma cubeHeight_tendsto : Tendsto cubeHeight atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Real.tendsto_log_atTop
lemma eventually_polynomial_le_exp (K : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ K*h^n ≤ Real.exp (c*h) := by
  have hl : Tendsto (fun h:ℝ => K*h^n*Real.exp (-c*h)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_assoc,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc).const_mul K
  filter_upwards [eventually_ge_atTop (1:ℝ),hl.eventually (gt_mem_nhds zero_lt_one)] with h hh hsmall
  refine ⟨hh,?_⟩
  have hm := mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos (c*h)).le
  have he : Real.exp (-c*h)*Real.exp (c*h)=1 := by rw [← Real.exp_add,show -c*h+c*h=0 by ring,Real.exp_zero]
  simpa only [mul_assoc,he,mul_one,one_mul] using hm
lemma eventually_polynomial_le_X_exp (K : ℝ) (n : ℕ) (d : ℝ) :
    ∀ᶠ X : ℝ in atTop, K*(cubeHeight X)^n ≤ X*Real.exp (-d*cubeHeight X) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    cubeHeight_tendsto.eventually (eventually_ge_atTop (d+1)),
    cubeHeight_tendsto.eventually (eventually_polynomial_le_exp K n (by norm_num : (0:ℝ)<1))]
    with X hX hd hp
  let h := cubeHeight X
  have hh : 0 ≤ h := by linarith [hp.1]
  have hh2 : h ≤ h^2 := by nlinarith [hp.1]
  have hsq : d+1 ≤ h^2 := hd.trans hh2
  have hm := mul_le_mul_of_nonneg_right hsq hh
  have hcube : h^3=Real.log X := cubeHeight_pow_three (by linarith)
  have he : h ≤ Real.log X-d*h := by rw [← hcube]; nlinarith
  calc
    _ ≤ Real.exp h := by simpa only [one_mul] using hp.2
    _ ≤ Real.exp (Real.log X-d*h) := Real.exp_le_exp.mpr he
    _ = X*Real.exp (-d*h) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by linarith : 0< X)]; congr 1; congr 1; ring
end Erdos970Dependency.SiegelWalfisz
end
variable [hg : Fact Gap970] [ep : Fact EffectivePsi]
include hg ep
section
namespace Erdos970Dependency.SiegelWalfisz
open Salt.SW DirichletCharacter Filter
set_option maxHeartbeats 1600000 in
theorem riesz_character_exponential :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      ‖rieszSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
        K*X*Real.exp (-c*cubeHeight X) := by
  obtain ⟨Cₛ,hCs,hgap⟩ := (Fact.out : Gap970)
  obtain ⟨cc,Kc,hcc,hKc,hchar⟩ := Salt.SW.psi1_char_bound
  let c5 := min cc Cₛ
  let Kbig := Kc
  have hKcKbig : Kc ≤ Kbig := le_rfl
  have hc5cc : c5 ≤ cc := min_le_left .. 
  have hc5Cs : c5 ≤ Cₛ := min_le_right ..
  let c := min c5 (1/2)
  have hc : 0 < c := lt_min (lt_min hcc hCs) (by norm_num)
  have hc5 : 0 < c5 := lt_min hcc hCs
  refine ⟨c,Kc+2,hc,min_le_right ..,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),cubeHeight_tendsto.eventually (eventually_ge_atTop 4),
    eventually_polynomial_le_X_exp 1 3 (c+1)] with x hX3' hH hpoly
  intro q _ χ' hχ' hq
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLognn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs2 : 2*cubeHeight x ≤ Real.sqrt (Real.log x) := by
    apply (Real.le_sqrt (by linarith) hLognn).mpr
    rw [← cubeHeight_pow_three hx1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg (cubeHeight x))]
  have hspos : 0 < Real.sqrt (Real.log x) := by linarith
  let T := Real.exp (Real.sqrt (Real.log x))
  have hTdef : T = Real.exp (Real.sqrt (Real.log x)) := rfl
  have hTge4 : 4 ≤ T := by linarith [Real.add_one_le_exp (Real.sqrt (Real.log x))]
  have hqpos_nat : 0 < q := NeZero.pos q
  have hqpos : 0 < (q:ℝ) := by positivity
  have hlq := Real.log_le_log hqpos hq
  rw [Real.log_exp] at hlq
  have hsmall : Real.log ((q:ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) := by
    rw [Real.log_mul hqpos.ne' (by linarith)]
    have hh := Real.log_le_log (by linarith : 0 < T+4) (show T+4 ≤ 2*T by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0),hTdef,Real.log_exp] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hpsi1_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖psi1Chi x χ‖ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
        + (q:ℝ) * Real.log x * x := by
    intro χ hχ1
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hχp_prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχp_ne1 : χ.primitiveCharacter ≠ 1 := fun h =>
      hχ1 (by rw [← changeLevel_primitiveCharacter χ, h, changeLevel_one])
    have hcond_le : χ.conductor ≤ q := Nat.le_of_dvd hqpos_nat χ.conductor_dvd_level
    have hcondR : (χ.conductor : ℝ) ≤ (q:ℝ) := by exact_mod_cast hcond_le
    have hcondpos : 0 < (χ.conductor : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne χ.conductor)
    have hsmall_p : Real.log ((χ.conductor : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) := by
      have hmono : Real.log ((χ.conductor : ℝ) * (T + 4)) ≤ Real.log ((q:ℝ) * (T + 4)) :=
        Real.log_le_log (mul_pos hcondpos (by linarith [hTge4]))
          (mul_le_mul_of_nonneg_right hcondR (by linarith [hTge4]))
      linarith [hmono, hsmall]
    have hdisp := hchar χ.conductor χ.primitiveCharacter hχp_prim hχp_ne1 hX3' hTdef hsmall_p
    have hchip_bound : ‖psi1Chi x χ.primitiveCharacter‖
        ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
      rcases hdisp with hclean | ⟨β₁, hz, _horder, hsq, ⟨hβlo, hβhi⟩, _hβwin, hbnd⟩
      ·
        calc ‖psi1Chi x χ.primitiveCharacter‖
            ≤ Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x))) := hclean
          _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              · exact Real.exp_le_exp.mpr (by nlinarith [hc5cc, hspos])
              · positivity
              · positivity
      ·
        have hβpos : 0 < β₁ := by linarith
        have hcond3 : 3 ≤ χ.conductor := by
          by_contra! h
          have hcp := NeZero.pos χ.conductor
          have hc₁ : Nat.card (DirichletCharacter ℂ χ.conductor) = 1 := by
            rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ χ.conductor]
            rcases (show χ.conductor=1 ∨ χ.conductor=2 by omega) with hh|hh <;> rw [hh] <;> decide
          exact hχp_ne1 ((Nat.card_eq_one_iff_unique.mp hc₁).1.elim _ _)
        have hreal : ∀ a, (χ.primitiveCharacter a).im = 0 := by
          intro a
          have h := congrArg Complex.im (conj_apply_eq_of_sq_eq_one hsq a)
          simp only [Complex.conj_im] at h
          linarith
        have hβ := hgap χ.conductor hcond3 χ.primitiveCharacter hχp_prim hχp_ne1 hreal
          β₁ ⟨hβpos,hβhi,hz⟩
        have hlc : Real.log (χ.conductor:ℝ) ≤ Real.sqrt (Real.log x) :=
          (Real.log_le_log hcondpos hcondR).trans (by linarith)
        have hstep : Cₛ * Real.sqrt (Real.log x) ≤ (1-β₁) * Real.log x := by
          have h := mul_le_mul_of_nonneg_right
            (hβ.trans (mul_le_mul_of_nonneg_left hlc (by linarith))) hspos.le
          rwa [mul_assoc,Real.mul_self_sqrt hLognn] at h
        have hden1 : (1:ℝ) ≤ β₁ * (β₁ + 1) := by nlinarith [hβlo]
        have hnorm_exc : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
            = x ^ (β₁ + 1) / (β₁ * (β₁ + 1)) := norm_exc_term x β₁ hxpos hβpos
        have hexc1 : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ ≤ x ^ (β₁ + 1) := by
          rw [hnorm_exc]; exact div_le_self (Real.rpow_nonneg hxpos.le _) hden1
        have hxβ : x ^ (β₁ + 1) = x ^ 2 * Real.exp (-((1 - β₁) * Real.log x)) := by
          rw [show β₁ + 1 = (2:ℝ) + (β₁ - 1) by ring, Real.rpow_add hxpos]
          congr 1
          · rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          · rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
        have hexc_le : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
            ≤ x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
          have hxβ_le : x ^ (β₁ + 1) ≤ x ^ 2 * Real.exp (-(Cₛ * Real.sqrt (Real.log x))) := by
            rw [hxβ]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp.mpr (by linarith [hstep])
          have hstep2 : x ^ 2 * Real.exp (-(Cₛ * Real.sqrt (Real.log x)))
              ≤ x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp.mpr (by nlinarith [hc5Cs, hspos])
          linarith [hexc1, hxβ_le, hstep2]
        have heq2 : psi1Chi x χ.primitiveCharacter
            = (psi1Chi x χ.primitiveCharacter
                + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)))
              - (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)) := by abel
        calc ‖psi1Chi x χ.primitiveCharacter‖
            = ‖(psi1Chi x χ.primitiveCharacter
                  + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)))
                - (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ := by rw [← heq2]
          _ ≤ ‖psi1Chi x χ.primitiveCharacter
                  + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
                + ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ := norm_sub_le _ _
          _ ≤ Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x)))
                + x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := add_le_add hbnd hexc_le
          _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
              have hkc : Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x)))
                  ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right hKcKbig (by positivity)
                · exact Real.exp_le_exp.mpr (by nlinarith [hc5cc, hspos])
                · positivity
                · positivity
              nlinarith [hkc]
    have htransfer := psi1_transfer χ (by linarith : (1:ℝ) ≤ x)
    have htr2 : ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖ ≤ (q:ℝ) * Real.log x * x := by
      calc ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖
          ≤ (q.primeFactors.card : ℝ) * Real.log x * x := htransfer
        _ ≤ (q:ℝ) * Real.log x * x := by
            apply mul_le_mul_of_nonneg_right _ hxpos.le
            exact mul_le_mul_of_nonneg_right (primeFactors_card_le_self q) hLognn
    have heq1 : psi1Chi x χ.primitiveCharacter
        + (psi1Chi x χ - psi1Chi x χ.primitiveCharacter) = psi1Chi x χ := by abel
    calc ‖psi1Chi x χ‖
        = ‖psi1Chi x χ.primitiveCharacter
            + (psi1Chi x χ - psi1Chi x χ.primitiveCharacter)‖ := by rw [heq1]
      _ ≤ ‖psi1Chi x χ.primitiveCharacter‖
            + ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖ := norm_add_le _ _
      _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
            + (q:ℝ) * Real.log x * x := add_le_add hchip_bound htr2
  have he : (x:ℂ)*rieszSum (fun n:ℕ => χ' n*(ArithmeticFunction.vonMangoldt n:ℂ)) x =
      psi1Chi x χ' := by
    rw [rieszSum,psi1Chi,Finset.mul_sum]
    have heq : Finset.Icc 1 ⌊x⌋₊ = (Finset.range (⌊x⌋₊+1)).erase 0 := by
      ext n
      simp only [Finset.mem_Icc,Finset.mem_erase,Finset.mem_range]
      omega
    rw [heq,← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (⌊x⌋₊+1) by simp)]
    simp only [show ArithmeticFunction.vonMangoldt 0 = 0 by simp, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : (n:ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hn).2))).trans
      (Nat.floor_le hxpos.le)
    rw [rieszWeight,max_eq_left (sub_nonneg.mpr ((div_le_one hxpos).mpr hn'))]
    push_cast
    have hxC : (x:ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    field_simp
    <;> ring
  rw [one_mul,cubeHeight_pow_three hx1] at hpoly
  have ht : (q:ℝ)*Real.log x ≤ x*Real.exp (-c*cubeHeight x) := by
    calc
      _ ≤ Real.exp (cubeHeight x)*(x*Real.exp (-(c+1)*cubeHeight x)) :=
        mul_le_mul hq hpoly hLognn (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        ring
  have hdec : Real.exp (-(c5 * Real.sqrt (Real.log x))) ≤ Real.exp (-c*cubeHeight x) := by
    rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul (min_le_left _ _) (by linarith) (by linarith) hc5.le
  apply le_of_mul_le_mul_left _ hxpos
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  change ‖(x:ℂ)*rieszSum (fun n:ℕ => χ' n*(ArithmeticFunction.vonMangoldt n:ℂ)) x‖ = ‖psi1Chi x χ'‖ at hn
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hxpos.le] at hn
  rw [hn]
  refine (hpsi1_bound χ' hχ').trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hdec (show 0 ≤ (Kbig+1)*x^2 by unfold Kbig; positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht hxpos.le
  dsimp only [Kbig] at *
  linarith
end Erdos970Dependency.SiegelWalfisz
end
section
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
lemma cubeHeight_le_log {X : ℝ} (hX : 1 ≤ X) (hh : 1 ≤ cubeHeight X) :
    cubeHeight X ≤ Real.log X := by
  have hp : 1 ≤ (cubeHeight X)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ cubeHeight X by linarith)
  rw [← cubeHeight_pow_three hX]
  nlinarith
lemma exponential_recovery_scale {d X : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hX : 3 ≤ X) (hh : 1 ≤ cubeHeight X) :
    let delta := Real.exp (-d*cubeHeight X)
    let Y := (1+delta)*X
    0 < delta ∧ delta ≤ 1 ∧ 1 ≤ delta*X ∧ X ≤ Y ∧ Y ≤ 2*X ∧
      cubeHeight X ≤ cubeHeight Y ∧ Real.log Y ≤ 2*Real.log X := by
  let delta := Real.exp (-d*cubeHeight X)
  let Y := (1+delta)*X
  have hx0 : 0 < X := by linarith
  have hx1 : 1 < X := by linarith
  have hh0 : 0 < cubeHeight X := cubeHeight_pos hx1
  have hdpos : 0 < delta := Real.exp_pos _
  have hdle : delta ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsmall : d*cubeHeight X ≤ Real.log X := by
    calc
      _ ≤ cubeHeight X := by nlinarith
      _ ≤ _ := cubeHeight_le_log hx1.le hh
  have hpower : Real.exp (d*cubeHeight X) ≤ X := by
    simpa only [Real.exp_log hx0] using Real.exp_le_exp.mpr hsmall
  have hid : delta*Real.exp (d*cubeHeight X)=1 := by
    dsimp [delta]
    rw [← Real.exp_add,show -d*cubeHeight X+d*cubeHeight X=0 by ring,Real.exp_zero]
  have hdX : 1 ≤ delta*X := by
    have hm := mul_le_mul_of_nonneg_left hpower hdpos.le
    rwa [hid] at hm
  have hXY : X ≤ Y := by dsimp [Y]; nlinarith
  have hY2 : Y ≤ 2*X := by dsimp [Y]; nlinarith
  have hY0 : 0 < Y := hx0.trans_le hXY
  have hhY : cubeHeight X ≤ cubeHeight Y := cubeHeight_mono hx1 hXY
  have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hlogY : Real.log Y ≤ 2*Real.log X := by
    have h := Real.log_le_log hY0 hY2
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hx0.ne'] at h
    linarith
  exact ⟨hdpos,hdle,hdX,hXY,hY2,hhY,hlogY⟩
lemma exponential_recovery_tail {c X : ℝ} (hc : 0 < c) (hc2 : c ≤ 1/2)
    (hX : 3 ≤ X) (hh : 1 ≤ cubeHeight X)
    (hpoly : (cubeHeight X)^3 ≤ Real.exp ((c/4)*cubeHeight X)) :
    let delta := Real.exp (-(c/2)*cubeHeight X)
    (delta*X+1)*Real.log ((1+delta)*X) ≤ 4*X*Real.exp (-(c/4)*cubeHeight X) := by
  let delta := Real.exp (-(c/2)*cubeHeight X)
  obtain ⟨hd,_,hdX,hXY,_,_,hlogY⟩ := exponential_recovery_scale (d:=c/2)
    (by positivity) (by linarith) hX hh
  have hx0 : 0 < X := by linarith
  have hY0 : 0 < (1+delta)*X := by positivity
  have hlogY0 : 0 ≤ Real.log ((1+delta)*X) := Real.log_nonneg (by linarith)
  have hprod : delta*Real.log X ≤ Real.exp (-(c/4)*cubeHeight X) := by
    calc
      _ = delta*(cubeHeight X)^3 := by rw [cubeHeight_pow_three (by linarith : 1≤ X)]
      _ ≤ delta*Real.exp ((c/4)*cubeHeight X) := mul_le_mul_of_nonneg_left hpoly hd.le
      _ = _ := by dsimp [delta]; rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (2*delta*X)*(2*Real.log X) := mul_le_mul (by nlinarith) hlogY hlogY0 (by positivity)
    _ = 4*X*(delta*Real.log X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
theorem sharp_character_exponential :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      ‖sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
        K*X*Real.exp (-c*cubeHeight X) := by
  obtain ⟨c,C,hc,hc2,hC,hRiesz⟩ := riesz_character_exponential
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hRiesz
  refine ⟨c/4,5*C+4,by positivity,by linarith,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X0,eventually_ge_atTop (3:ℝ),
    cubeHeight_tendsto.eventually (eventually_polynomial_le_exp 1 3 (by positivity : 0< c/4))]
    with X hthreshold hX hpoly
  intro q _ chi hchi hq
  let h := cubeHeight X
  let delta := Real.exp (-(c/2)*h)
  let Y := (1+delta)*X
  let f : ℕ → ℂ := fun n => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)
  have hx0 : 0 < X := by linarith
  have hx1 : 1 < X := by linarith
  have hh0 : 0 < h := cubeHeight_pos hx1
  obtain ⟨hd,hd1,hdX,hXY,hY2,hhY,_⟩ := exponential_recovery_scale (d:=c/2)
    (by positivity) (by linarith) hX hpoly.1
  have hqY : (q:ℝ) ≤ Real.exp (cubeHeight Y) := hq.trans (Real.exp_le_exp.mpr hhY)
  have hx := hX0 X hthreshold q chi hchi hq
  have hy := hX0 Y (hthreshold.trans hXY) q chi hchi hqY
  have hdecay : Real.exp (-c*cubeHeight Y) ≤ Real.exp (-c*h) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hy' : ‖rieszSum f Y‖ ≤ 2*C*X*Real.exp (-c*h) := by
    calc
      _ ≤ C*Y*Real.exp (-c*cubeHeight Y) := hy
      _ ≤ C*Y*Real.exp (-c*h) := mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ ≤ C*(2*X)*Real.exp (-c*h) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY2 hC.le) (Real.exp_pos _).le
      _ = _ := by ring
  have hnum : (1+delta)*‖rieszSum f Y‖+‖rieszSum f X‖ ≤ 5*C*X*Real.exp (-c*h) := by
    have h1 := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 1+delta by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1+delta ≤ 2 by linarith)
      (show 0 ≤ 2*C*X*Real.exp (-c*h) by positivity)
    apply (add_le_add (h1.trans h2) hx).trans_eq
    ring
  have hterm : ((1+delta)*‖rieszSum f Y‖+‖rieszSum f X‖)/delta ≤
      5*C*X*Real.exp (-(c/4)*h) := by
    calc
      _ ≤ (5*C*X*Real.exp (-c*h))/delta := div_le_div_of_nonneg_right hnum hd.le
      _ = 5*C*X*Real.exp (-(c/2)*h) := by
        dsimp [delta]
        rw [mul_div_assoc,← Real.exp_sub]
        congr 1
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have htail := exponential_recovery_tail hc hc2 hX hpoly.1 (by simpa only [one_mul] using hpoly.2)
  have hcoeff : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ Real.log (n:ℝ) :=
    fun n _ => character_vonMangoldt_norm_le chi n
  have hsharp := sharpSum_norm_le_riesz f hcoeff (show 1 ≤ X by linarith) hd
  apply (hsharp.trans (add_le_add hterm htail)).trans_eq
  ring
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
lemma eventually_sqrt_le_X_exp (d : ℝ) :
    ∀ᶠ X : ℝ in atTop, Real.sqrt X ≤ X*Real.exp (-d*cubeHeight X) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    cubeHeight_tendsto.eventually (eventually_ge_atTop (max 1 (2*d)))] with X hX hh
  let h := cubeHeight X
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hhd : 2*d ≤ h := (le_max_right _ _).trans hh
  have hsq : 2*d ≤ h^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hsq (show 0 ≤ h by linarith)
  have hcube : h^3=Real.log X := cubeHeight_pow_three (by linarith)
  have he : Real.log X*((1:ℝ)/2) ≤ Real.log X-d*h := by rw [← hcube]; nlinarith
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by linarith : 0< X)]
  calc
    _ ≤ Real.exp (Real.log X-d*h) := Real.exp_le_exp.mpr he
    _ = X*Real.exp (-d*h) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by linarith : 0< X)]; congr 1; congr 1; ring
lemma eventually_exp_sqrt_log_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop,
      Real.exp (-a*Real.sqrt (Real.log X)) ≤ Real.exp (-d*cubeHeight X) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    cubeHeight_tendsto.eventually (eventually_ge_atTop (max 1 ((d/a)^2)))] with X hX hh
  let h := cubeHeight X
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hh0 : 0 ≤ h := by linarith
  have hsq : (d/a)^2 ≤ h := (le_max_right _ _).trans hh
  have hda : d/a ≤ Real.sqrt h := (Real.le_sqrt (by positivity) hh0).mpr hsq
  have hmul : d ≤ a*Real.sqrt h := by
    have he := (div_le_iff₀ ha).mp hda
    simpa only [mul_comm] using he
  have hsqrt : Real.sqrt (Real.log X) = h*Real.sqrt h := by
    rw [← cubeHeight_pow_three (by linarith : 1≤ X),show (cubeHeight X)^3=(cubeHeight X)^2*cubeHeight X by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hh0]
  have hm := mul_le_mul_of_nonneg_right hmul hh0
  apply Real.exp_le_exp.mpr
  rw [hsqrt]
  nlinarith
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
lemma ordinary_psi_exponential {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ‖sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X-(X:ℂ)‖ ≤
        K*X*Real.exp (-d*cubeHeight X) := by
  obtain ⟨a,ha,K,hK,hbound⟩ := (Fact.out : EffectivePsi)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_exp_sqrt_log_le ha hd,eventually_ge_atTop (3:ℝ)] with X he hX
  have hx0 : 0 < X := by linarith
  have heq : sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X =
      (Chebyshev.psi X : ℂ) := by
    rw [sharpSum,Chebyshev.psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero,Complex.ofReal_sum]
  rw [heq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (hbound X (by linarith)).trans (mul_le_mul_of_nonneg_left he (by positivity))
lemma principal_difference_exponential (d : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ Real.exp (cubeHeight X) →
      ‖sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤ X*Real.exp (-d*cubeHeight X) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_polynomial_le_X_exp (1/Real.log 2) 4 d]
    with X hX hpoly
  intro q _ hq
  have hx1 : 1 < X := by linarith
  have hL : 0 ≤ Real.log X := (Real.log_pos hx1).le
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hql : Real.log (q:ℝ) ≤ cubeHeight X := by
    have he := Real.log_le_log hq0 hq
    simpa only [Real.log_exp] using he
  calc
    _ ≤ (Real.log X/Real.log 2)*Real.log (q:ℝ) := norm_principal_sharp_difference_real q hx1.le
    _ ≤ (Real.log X/Real.log 2)*cubeHeight X := mul_le_mul_of_nonneg_left hql (by positivity)
    _ = (1/Real.log 2)*(cubeHeight X)^4 := by rw [← cubeHeight_pow_three hx1.le]; ring
    _ ≤ _ := hpoly
theorem principal_character_exponential {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      ‖sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-(X:ℂ)‖ ≤
        K*X*Real.exp (-d*cubeHeight X) := by
  obtain ⟨K,hK,hOrd⟩ := ordinary_psi_exponential hd
  refine ⟨1+K,by positivity,?_⟩
  filter_upwards [principal_difference_exponential d,hOrd] with X hDiff hOrd
  intro q _ hq
  have hn := norm_add_le
    (sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
      sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X)
    (sharpSum (fun n:ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X-(X:ℂ))
  rw [sub_add_sub_cancel] at hn
  apply (hn.trans (add_le_add (hDiff q hq) hOrd)).trans_eq
  ring
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter
open scoped Topology
theorem all_character_exponential :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      ‖sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X-
        (if chi=1 then (X:ℂ) else 0)‖ ≤ K*X*Real.exp (-c*cubeHeight X) := by
  classical
  obtain ⟨c,C,hc,hc2,hC,hNon⟩ := sharp_character_exponential
  obtain ⟨D,hD,hPrin⟩ := principal_character_exponential hc
  refine ⟨c,C+D,hc,hc2,by positivity,?_⟩
  filter_upwards [hNon,hPrin,eventually_ge_atTop (3:ℝ)] with X hNon hPrin hX
  intro q _ chi hq
  have hx0 : 0 ≤ X := by linarith
  have hcb : C*X*Real.exp (-c*cubeHeight X) ≤ (C+D)*X*Real.exp (-c*cubeHeight X) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) (Real.exp_pos _).le
  have hdb : D*X*Real.exp (-c*cubeHeight X) ≤ (C+D)*X*Real.exp (-c*cubeHeight X) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) (Real.exp_pos _).le
  by_cases hchi : chi=1
  · subst chi
    simpa using! (hPrin q hq).trans hdb
  · simpa [hchi] using! (hNon q chi hchi hq).trans hcb
theorem residuePsi_exponential :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      |residuePsi a X-X/(q.totient:ℝ)| ≤ K*X*Real.exp (-c*cubeHeight X) := by
  obtain ⟨c,K,hc,hc2,hK,hall⟩ := all_character_exponential
  refine ⟨c,K,hc,hc2,hK,?_⟩
  filter_upwards [hall] with X hX
  intro q _ a ha hq
  have h := residuePsi_error_le a ha X (K*X*Real.exp (-c*cubeHeight X)) (fun chi => hX q chi hq)
  have he : ‖(residuePsi a X:ℂ)-(X:ℂ)/(q.totient:ℂ)‖ =
      |residuePsi a X-X/(q.totient:ℝ)| := by
    rw [show (q.totient:ℂ) = ((q.totient:ℝ):ℂ) by simp,
      ← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rwa [he] at h
theorem residueTheta_exponential :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      (q:ℝ) ≤ Real.exp (cubeHeight X) →
      |residueTheta a X-X/(q.totient:ℝ)| ≤ K*X*Real.exp (-c*cubeHeight X) := by
  obtain ⟨c,K,hc,hc2,hK,hpsi⟩ := residuePsi_exponential
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C : ℝ := max D 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c,K+C,hc,hc2,by positivity,?_⟩
  filter_upwards [hpsi,eventually_sqrt_le_X_exp c] with X hX hsqrt
  intro q _ a ha hq
  have hgap := residuePsi_sub_theta_bounds a X
  have hb : residuePsi a X-residueTheta a X ≤ C*X*Real.exp (-c*cubeHeight X) := by
    calc
      _ ≤ D*Real.sqrt X := hgap.2.trans (hD X)
      _ ≤ C*Real.sqrt X := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ C*(X*Real.exp (-c*cubeHeight X)) := mul_le_mul_of_nonneg_left hsqrt hC.le
      _ = _ := by ring
  calc
    _ ≤ |residuePsi a X-X/(q.totient:ℝ)|+|residuePsi a X-residueTheta a X| := by
      have h := abs_sub_le (residueTheta a X) (residuePsi a X) (X/(q.totient:ℝ))
      rw [abs_sub_comm (residueTheta a X) (residuePsi a X),add_comm] at h
      exact h
    _ ≤ K*X*Real.exp (-c*cubeHeight X)+C*X*Real.exp (-c*cubeHeight X) := by
      rw [abs_of_nonneg hgap.1]
      exact add_le_add (hX q a ha hq) hb
    _ = _ := by ring
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter _root_.MeasureTheory
open scoped Topology
lemma cubeHeight_above_sqrt {X t : ℝ} (hX : 3 ≤ Real.sqrt X) (ht : Real.sqrt X ≤ t) :
    cubeHeight X/2 ≤ cubeHeight t := by
  have hs : 0 < Real.sqrt X := by linarith
  have hx0 : 0 < X := Real.sqrt_pos.mp hs
  have hx1 : 1 < X := by nlinarith [Real.sq_sqrt hx0.le]
  have ht1 : 1 < t := by linarith
  have hhX : 0 < cubeHeight X := cubeHeight_pos hx1
  have hht : 0 < cubeHeight t := cubeHeight_pos ht1
  have hcompare : Real.log X ≤ 2*Real.log t := by
    have he := Real.log_le_log hs ht
    rw [Real.log_sqrt hx0.le] at he
    linarith
  apply (pow_le_pow_iff_left₀ (show 0 ≤ cubeHeight X/2 by positivity) hht.le (by decide : (3:ℕ)≠0)).mp
  rw [show (cubeHeight X/2)^3=(cubeHeight X)^3/8 by ring,
    cubeHeight_pow_three hx1.le,cubeHeight_pow_three ht1.le]
  have hlog := Real.log_pos hx1
  linarith
lemma modulus_exponential_above_sqrt {c X t : ℝ} (hc : c ≤ 1/2)
    (hX : 3 ≤ Real.sqrt X) (ht : Real.sqrt X ≤ t) {q : ℕ}
    (hq : (q:ℝ) ≤ Real.exp (c*cubeHeight X)) :
    (q:ℝ) ≤ Real.exp (cubeHeight t) := by
  have hx0 : 0 < X := Real.sqrt_pos.mp (by linarith)
  have hhX : 0 < cubeHeight X := cubeHeight_pos (by nlinarith [Real.sq_sqrt hx0.le])
  apply hq.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ cubeHeight X/2 := by nlinarith
    _ ≤ _ := cubeHeight_above_sqrt hX ht
lemma residueErrorKernel_exp_upper {q : ℕ} (a : ZMod q) {K d X t : ℝ}
    (hK : 0 ≤ K) (hd : 0 < d) (hX : 3 ≤ Real.sqrt X) (ht : Real.sqrt X ≤ t)
    (herror : |residueTheta a t-t/(q.totient:ℝ)| ≤ K*t*Real.exp (-d*cubeHeight t)) :
    |residueErrorKernel a t| ≤ K*Real.exp (-(d/2)*cubeHeight X) := by
  have ht3 : 3 ≤ t := hX.trans ht
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ Real.log t :=
    ((Real.lt_log_iff_exp_lt ht0).mpr (Real.exp_one_lt_three.trans_le ht3)).le
  have hcompare := cubeHeight_above_sqrt hX ht
  rw [residueErrorKernel_eq a ht0,abs_div,abs_of_pos (by positivity : 0< t*Real.log t^2)]
  calc
    _ ≤ (K*t*Real.exp (-d*cubeHeight t))/(t*Real.log t^2) :=
      div_le_div_of_nonneg_right herror (by positivity)
    _ = (K*Real.exp (-d*cubeHeight t))/(Real.log t)^2 := by field_simp
    _ ≤ K*Real.exp (-d*cubeHeight t) := div_le_self (by positivity) (by nlinarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK
lemma residueErrorKernel_exp_high_integral {q : ℕ} (a : ZMod q) {K d X : ℝ}
    (hK : 0 ≤ K) (hd : 0 < d) (hX : 3 ≤ Real.sqrt X)
    (herror : ∀ t, Real.sqrt X ≤ t →
      |residueTheta a t-t/(q.totient:ℝ)| ≤ K*t*Real.exp (-d*cubeHeight t)) :
    |∫ t in Real.sqrt X..X, residueErrorKernel a t| ≤
      K*X*Real.exp (-(d/2)*cubeHeight X) := by
  have hs : 0 < Real.sqrt X := by linarith
  have hx0 : 0 < X := Real.sqrt_pos.mp hs
  have hsX : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hx0.le]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=Real.sqrt X) (b:=X)
    (f:=residueErrorKernel a) (C:=K*Real.exp (-(d/2)*cubeHeight X)) (fun t ht => by
      rw [Set.uIoc_of_le hsX] at ht
      simpa only [Real.norm_eq_abs] using
        residueErrorKernel_exp_upper a hK hd hX ht.1.le (herror t ht.1.le))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsX)] at he
  calc
    _ ≤ K*Real.exp (-(d/2)*cubeHeight X)*(X-Real.sqrt X) := he
    _ ≤ K*Real.exp (-(d/2)*cubeHeight X)*X :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring
end Erdos970Dependency.SiegelWalfisz
namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter _root_.MeasureTheory
open scoped Topology
open ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)
lemma large_modulus_siegel_walfisz_eventually :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (r : ℤ), IsUnit (r:ZMod q) →
      (q:ℝ) ≤ Real.exp (c*cubeHeight X) →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*cubeHeight X) := by
  obtain ⟨d,K,hd,hd2,hK,hθ⟩ := residueTheta_exponential
  obtain ⟨b,hb⟩ := eventually_atTop.mp hθ
  let c : ℝ := d/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ≤ 1/2 := by dsimp [c]; linarith
  let D : ℝ := (Real.log 4+1)/(Real.log 2)^2
  let E : ℝ := 2/Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨c,E+2*K+D,hc,hc2,by positivity,?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (max 3 b)),
    eventually_ge_atTop (3:ℝ),eventually_sqrt_le_X_exp c,
    eventually_polynomial_le_X_exp 1 0 c] with X hs hX hroot hscale
  intro q _ r hr hq
  have hs3 : 3 ≤ Real.sqrt X := (le_max_left _ _).trans hs
  have hsb : b ≤ Real.sqrt X := (le_max_right _ _).trans hs
  have hx0 : 0 < X := by linarith
  have hsX : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hx0.le]
  have hhX : 0 < cubeHeight X := cubeHeight_pos (by linarith)
  have hL1 : 1 ≤ Real.log X :=
    ((Real.lt_log_iff_exp_lt hx0).mpr (Real.exp_one_lt_three.trans_le hX)).le
  have hL : 0 < Real.log X := by linarith
  have hscale1 : 1 ≤ X*Real.exp (-c*cubeHeight X) := by simpa only [pow_zero,mul_one] using hscale
  have herror : ∀ t, Real.sqrt X ≤ t →
      |residueTheta (r:ZMod q) t-t/(q.totient:ℝ)| ≤ K*t*Real.exp (-d*cubeHeight t) := by
    intro t ht
    exact hb t (hsb.trans ht) q (r:ZMod q) hr
      (modulus_exponential_above_sqrt hc2 hs3 ht hq)
  have hdecay : Real.exp (-d*cubeHeight X) ≤ Real.exp (-c*cubeHeight X) :=
    Real.exp_le_exp.mpr (by dsimp [c]; nlinarith)
  have hend : |(residueTheta (r:ZMod q) X-X/(q.totient:ℝ))/Real.log X| ≤
      K*X*Real.exp (-c*cubeHeight X) := by
    rw [abs_div,abs_of_pos hL]
    calc
      _ ≤ (K*X*Real.exp (-d*cubeHeight X))/Real.log X :=
        div_le_div_of_nonneg_right (herror X hsX) hL.le
      _ ≤ K*X*Real.exp (-d*cubeHeight X) := div_le_self (by positivity) hL1
      _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)
  have hlo : |∫ t in 2..Real.sqrt X, residueErrorKernel (r:ZMod q) t| ≤
      D*X*Real.exp (-c*cubeHeight X) := by
    calc
      _ ≤ D*Real.sqrt X := residueErrorKernel_low_integral _ (by linarith)
      _ ≤ D*(X*Real.exp (-c*cubeHeight X)) := mul_le_mul_of_nonneg_left hroot hD.le
      _ = _ := by ring
  have hhi := residueErrorKernel_exp_high_integral (r:ZMod q) hK.le hd hs3 herror
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (residueErrorKernel_integrable (r:ZMod q) (by norm_num) (by linarith : (2:ℝ)≤ Real.sqrt X))
    (residueErrorKernel_integrable (r:ZMod q) (by linarith : (2:ℝ)≤ Real.sqrt X) hsX)
  have hint : |∫ t in 2..X, residueErrorKernel (r:ZMod q) t| ≤
      D*X*Real.exp (-c*cubeHeight X)+K*X*Real.exp (-c*cubeHeight X) := by
    rw [← hsplit]
    exact (abs_add_le _ _).trans (add_le_add hlo hhi)
  have hphi : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hconst : |2/((q.totient:ℝ)*Real.log 2)| ≤ E*X*Real.exp (-c*cubeHeight X) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = E/(q.totient:ℝ) := by dsimp [E]; ring
      _ ≤ E := div_le_self hE.le hphi
      _ ≤ E*(X*Real.exp (-c*cubeHeight X)) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale1 hE.le
      _ = _ := by ring
  rw [intervalPrimes_error_eq (by linarith) q r]
  calc
    _ ≤ |2/((q.totient:ℝ)*Real.log 2)|+
        |(residueTheta (r:ZMod q) X-X/(q.totient:ℝ))/Real.log X|+
        |∫ t in 2..X, residueErrorKernel (r:ZMod q) t| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ E*X*Real.exp (-c*cubeHeight X)+K*X*Real.exp (-c*cubeHeight X)+
        (D*X*Real.exp (-c*cubeHeight X)+K*X*Real.exp (-c*cubeHeight X)) :=
      add_le_add (add_le_add hconst hend) hint
    _ = _ := by ring
theorem large_modulus_siegel_walfisz :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3)) := by
  obtain ⟨c,C,hc,_hc2,hC,h⟩ := large_modulus_siegel_walfisz_eventually
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  refine ⟨c,C,max 3 b,hc,hC,le_max_left _ _,?_⟩
  intro X hX q r hq hr hbound
  let _ : NeZero q := ⟨hq.ne'⟩
  exact hb X ((le_max_right _ _).trans hX) q r (isUnit_intCast_of_isCoprime hr) hbound
end Erdos970Dependency.SiegelWalfisz
end
end Erdos970
end OAI
end

theorem OMA.solution : OMA.R_erdos_970_R2.H2 := by
  intro hz
  have hp : EffectivePsi := HilbertDB.RHDirect.Stage6EffectivePNT.effective_pnt_psi
  letI : Fact EffectivePsi := ⟨hp⟩
  letI : Fact Gap970 := ⟨hz⟩
  exact ⟨hp,OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.large_modulus_siegel_walfisz⟩
