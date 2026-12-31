import OMAStatements.S_mse_2633765
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

open OMA.S_mse_2633765

namespace OMA.P_mse_2633765

open scoped Manifold Topology Filter ContDiff
open Set Filter

private lemma clm_iteratedDeriv_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {γ : ℂ → E} {z₀ : ℂ} (hγ : AnalyticAt ℂ γ z₀) (k : ℕ) :
    iteratedDeriv k (fun z => L (γ z)) z₀ = L (iteratedDeriv k γ z₀) := by
  induction k generalizing z₀ with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun z => L (γ z)) =ᶠ[𝓝 z₀] (fun z => L (iteratedDeriv k γ z)) := by
      filter_upwards [hγ.eventually_analyticAt] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k γ) z₀ := by
      rw [iteratedDeriv_eq_iterate]
      exact (hγ.iterated_deriv k).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt z₀ hdiff.hasDerivAt).deriv

private lemma iteratedDeriv_eq_zero_of_isLittleO {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {h : ℂ → F} (hh : AnalyticAt ℂ h 0) (k : ℕ)
    (ho : h =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ k)) :
    ∀ j ≤ k, iteratedDeriv j h 0 = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hsub : ∀ i < j, iteratedDeriv i h 0 = 0 := fun i hi => ih i hi (hi.le.trans hj)
    obtain ⟨R, hR, hR_eq⟩ := hh.exists_eventuallyEq_sum_add_pow_mul (j + 1)
    have hsum_eq : (fun z : ℂ =>
        (∑ i ∈ Finset.range (j + 1), (z ^ i / i.factorial) • iteratedDeriv i h 0) + z ^ (j + 1) • R z)
        =ᶠ[𝓝 0] (fun z : ℂ => (z ^ j / j.factorial) • iteratedDeriv j h 0 + z ^ (j + 1) • R z) := by
      refine Filter.Eventually.of_forall fun z => ?_
      dsimp only
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
        rw [Finset.mem_range] at hi
        simp [hsub i hi]), zero_add]
    have hdiv_eq : (fun z : ℂ => (z ^ j)⁻¹ • h z) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ => (j.factorial : ℂ)⁻¹ • iteratedDeriv j h 0 + z • R z) := by
      have hnhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_nhdsWithin_of_forall fun z hz => hz
      filter_upwards [hnhds, hR_eq.filter_mono nhdsWithin_le_nhds,
        hsum_eq.filter_mono nhdsWithin_le_nhds] with z hz h1 h2
      rw [h1, h2]
      have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
      rw [smul_add, smul_smul, smul_smul, pow_succ']
      congr 2 <;> field_simp [hzj]
    have hlim_rhs : Filter.Tendsto
        (fun z : ℂ => (j.factorial : ℂ)⁻¹ • iteratedDeriv j h 0 + z • R z)
        (𝓝[≠] (0 : ℂ)) (𝓝 ((j.factorial : ℂ)⁻¹ • iteratedDeriv j h 0)) := by
      have h0 : Filter.Tendsto (fun z : ℂ => z • R z) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) • R 0)) :=
        (continuousWithinAt_id.smul hR.continuousAt.continuousWithinAt)
      simpa using tendsto_const_nhds.add h0
    have hlim_lhs : Filter.Tendsto (fun z : ℂ => (z ^ j)⁻¹ • h z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hle : (fun z : ℂ => ‖z‖ ^ k) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ j) := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        simp only [one_mul, Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hj
      have hoj : h =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ j) := ho.trans_isBigO hle
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hoj.bound (half_pos hε)).filter_mono nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => hz] with z hz_bd hz0
      rw [dist_zero_right, norm_smul, norm_inv, norm_pow]
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) j)] at hz_bd
      have hpos : 0 < ‖z‖ ^ j := pow_pos (norm_pos_iff.mpr hz0) j
      calc (‖z‖ ^ j)⁻¹ * ‖h z‖
          ≤ (‖z‖ ^ j)⁻¹ * (ε / 2 * ‖z‖ ^ j) :=
            mul_le_mul_of_nonneg_left hz_bd (inv_nonneg.mpr hpos.le)
        _ = ε / 2 := by rw [← mul_assoc, mul_comm (‖z‖ ^ j)⁻¹, mul_assoc,
            inv_mul_cancel₀ hpos.ne', mul_one]
        _ < ε := half_lt_self hε
    have hlim_lhs' : Filter.Tendsto (fun z : ℂ => (z ^ j)⁻¹ • h z) (𝓝[≠] (0 : ℂ))
        (𝓝 ((j.factorial : ℂ)⁻¹ • iteratedDeriv j h 0)) :=
      hlim_rhs.congr' hdiv_eq.symm
    have heq := tendsto_nhds_unique hlim_lhs' hlim_lhs
    have hjfac : ((j.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    exact (smul_eq_zero.mp heq).resolve_left hjfac

private lemma iteratedDeriv_comp_of_vanishing {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {γ : ℂ → E} {φ : E → F} {z₀ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hγ : AnalyticAt ℂ γ z₀) (hφ : AnalyticAt ℂ φ (γ z₀))
    (hvan : ∀ j, 1 ≤ j → j < k → iteratedDeriv j γ z₀ = 0) :
    (∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun z => φ (γ z)) z₀ = 0) ∧
    iteratedDeriv k (fun z => φ (γ z)) z₀ = fderiv ℂ φ (γ z₀) (iteratedDeriv k γ z₀) := by
  let γ₀ : ℂ → E := fun z => γ (z₀ + z) - γ z₀
  let L : E →L[ℂ] F := fderiv ℂ φ (γ z₀)
  let h : ℂ → F := fun z => φ (γ (z₀ + z)) - φ (γ z₀) - L (γ₀ z)
  have hγ_shift : AnalyticAt ℂ (fun z => γ (z₀ + z)) 0 :=
    hγ.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero z₀)
  have hγ₀ : AnalyticAt ℂ γ₀ 0 := hγ_shift.sub analyticAt_const
  have hγ₀_deriv : ∀ j < k, iteratedDeriv j γ₀ 0 = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [γ₀]
    · have h1 : iteratedDeriv j γ₀ 0 = iteratedDeriv j (fun z => γ (z₀ + z)) 0 := by
        simp only [γ₀, sub_eq_add_neg]
        rw [iteratedDeriv_fun_add ((hγ_shift.contDiffAt.of_le le_top)) analyticAt_const.contDiffAt,
          iteratedDeriv_const, if_neg hjpos.ne', add_zero]
      rw [h1, iteratedDeriv_comp_const_add]
      simpa using hvan j hjpos hj
  obtain ⟨H, hH, hH_eq⟩ := hγ₀.exists_eventuallyEq_sum_add_pow_mul k
  have hγ₀_mul : γ₀ =ᶠ[𝓝 0] (fun z : ℂ => z ^ k • H z) := by
    filter_upwards [hH_eq] with z hz
    rw [hz, Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_range] at hi
      simp [hγ₀_deriv i hi]), zero_add]
  have hγ₀_bigO : γ₀ =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ k) := by
    have hH_bd : H =O[𝓝 0] (fun _ : ℂ => (1 : ℝ)) :=
      hH.continuousAt.isBigO_one ℝ
    have hpow : (fun z : ℂ => z ^ k • H z) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ k) := by
      obtain ⟨C, hC⟩ := hH_bd.bound
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hC] with z hz
      simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm, norm_one, mul_one] at hz ⊢
      exact (mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg z) k)).trans_eq (mul_comm _ _)
    exact hpow.congr_left (fun z => rfl) |>.congr' hγ₀_mul.symm EventuallyEq.rfl
  have hh_littleO : h =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ k) := by
    have h1 : h =o[𝓝 0] γ₀ :=
      (hφ.differentiableAt.hasFDerivAt.isLittleO.comp_tendsto
        (by simpa using hγ_shift.continuousAt.tendsto))
    exact h1.trans_isBigO hγ₀_bigO
  have hh_an : AnalyticAt ℂ h 0 := by
    refine ((hφ.comp_of_eq hγ_shift (by simp)).sub analyticAt_const).sub
      ((L.analyticAt _).comp hγ₀)
  have hh_zero : ∀ j ≤ k, iteratedDeriv j h 0 = 0 :=
    iteratedDeriv_eq_zero_of_isLittleO hh_an k hh_littleO
  have hh_formula : ∀ j, 1 ≤ j → j ≤ k →
      iteratedDeriv j h 0 = iteratedDeriv j (fun z => φ (γ z)) z₀ - L (iteratedDeriv j γ z₀) := by
    intro j hjpos hjk
    have hφγ_an : AnalyticAt ℂ (fun z => φ (γ (z₀ + z))) 0 := hφ.comp_of_eq hγ_shift (by simp)
    have hLγ_an : AnalyticAt ℂ (fun z => L (γ₀ z)) 0 := (L.analyticAt _).comp hγ₀
    have hsub1 : iteratedDeriv j h 0 =
        iteratedDeriv j (fun z => φ (γ (z₀ + z)) - φ (γ z₀)) 0 - iteratedDeriv j (fun z => L (γ₀ z)) 0 := by
      exact iteratedDeriv_sub (hφγ_an.sub analyticAt_const).contDiffAt hLγ_an.contDiffAt
    have hsub2 : iteratedDeriv j (fun z => φ (γ (z₀ + z)) - φ (γ z₀)) 0 =
        iteratedDeriv j (fun z => φ (γ z)) z₀ := by
      rw [iteratedDeriv_fun_sub hφγ_an.contDiffAt analyticAt_const.contDiffAt,
        iteratedDeriv_const, if_neg (by omega), sub_zero,
        iteratedDeriv_comp_const_add (f := fun z => φ (γ z))]
      simp
    have hsub3 : iteratedDeriv j (fun z => L (γ₀ z)) 0 = L (iteratedDeriv j γ z₀) := by
      rw [clm_iteratedDeriv_comp L hγ₀ j]
      have hγ₀_eq : iteratedDeriv j γ₀ 0 = iteratedDeriv j γ z₀ := by
        have h1 : iteratedDeriv j γ₀ 0 = iteratedDeriv j (fun z => γ (z₀ + z)) 0 := by
          simp only [γ₀]
          rw [iteratedDeriv_fun_sub hγ_shift.contDiffAt analyticAt_const.contDiffAt,
            iteratedDeriv_const, if_neg (by omega), sub_zero]
        rw [h1, iteratedDeriv_comp_const_add]
        simp
      rw [hγ₀_eq]
    rw [hsub1, hsub2, hsub3]
  refine ⟨fun j hj1 hjk => ?_, ?_⟩
  · have := hh_zero j hjk.le
    rw [hh_formula j hj1 hjk.le, hvan j hj1 hjk, map_zero, sub_zero] at this
    exact this
  · have := hh_zero k le_rfl
    rw [hh_formula k hk le_rfl, sub_eq_zero] at this
    exact this

private lemma differentiableOn_iteratedDeriv_zero
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {g : E × ℂ → W} (hg : DifferentiableOn ℂ g (U ×ˢ Metric.ball (0 : ℂ) r))
    (d : ℕ) :
    DifferentiableOn ℂ (fun x : E => iteratedDeriv d (fun z : ℂ => g (x, z)) 0) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcbU : Metric.closedBall x₀ (2 * δ) ⊆ U :=
    Set.Subset.trans (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)) hball
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := by positivity
  have hcbBall : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)
  let K : Set (E × ℂ) := Metric.closedBall x₀ (2 * δ) ×ˢ Metric.closedBall (0 : ℂ) ρ
  have hKU : K ⊆ U ×ˢ Metric.ball (0 : ℂ) r := Set.prod_mono hcbU hcbBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x₀ (2 * δ)).prod (isCompact_closedBall (0 : ℂ) ρ)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)
  set M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ p ∈ K, ‖g p‖ ≤ M := fun p hp => (hM₀ p hp).trans (le_max_right 0 M₀)
  let coeff : ℂ := (d.factorial : ℂ) / (2 * Real.pi * Complex.I)
  let c : ℝ → ℂ := fun θ =>
    coeff * (circleMap 0 ρ θ * Complex.I) * (1 / (circleMap 0 ρ θ) ^ (d + 1))
  have hc_cont : Continuous c := by
    refine (continuous_const.mul ((continuous_circleMap 0 ρ).mul continuous_const)).mul ?_
    refine continuous_const.div ((continuous_circleMap 0 ρ).pow (d + 1)) fun θ => ?_
    refine pow_ne_zero _ (norm_pos_iff.mp ?_)
    rw [norm_circleMap_zero, abs_of_pos hρ]
    exact hρ
  have heq_on : ∀ x ∈ Metric.ball x₀ δ,
      iteratedDeriv d (fun z : ℂ => g (x, z)) 0 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), c θ • g (x, circleMap 0 ρ θ) := by
    intro x hx
    have hxU : x ∈ U := hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
    have hgx : DifferentiableOn ℂ (fun z : ℂ => g (x, z)) (Metric.closedBall (0 : ℂ) ρ) := by
      refine hg.comp ((differentiableOn_const x).prodMk differentiableOn_id) ?_
      intro z hz
      exact ⟨hxU, hcbBall hz⟩
    have hci := hgx.circleIntegral_one_div_sub_center_pow_smul hρ d
    simp only [sub_zero] at hci
    have h2 : iteratedDeriv d (fun z : ℂ => g (x, z)) 0 =
        coeff • ∮ z in C(0, ρ), (1 / z ^ (d + 1)) • g (x, z) := by
      rw [hci, smul_smul]
      have hmul : coeff * (2 * (Real.pi : ℂ) * Complex.I / (d.factorial : ℂ)) = 1 := by
        dsimp only [coeff]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d),
          Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hmul, one_smul]
    rw [h2, circleIntegral.eq_def, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hder : deriv (circleMap 0 ρ) θ = circleMap 0 ρ θ * Complex.I :=
      (hasDerivAt_circleMap 0 ρ θ).deriv
    rw [hder]
    simp only [smul_smul, c]
    congr 1
    ring
  let F : E → ℝ → W := fun x θ => c θ • g (x, circleMap 0 ρ θ)
  let F' : E → ℝ → E →L[ℂ] W :=
    fun x θ => c θ • fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x
  have hF_meas : ∀ x ∈ Metric.ball x₀ δ,
      MeasureTheory.AEStronglyMeasurable (F x)
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro x hx
    have hxK : x ∈ Metric.closedBall x₀ (2 * δ) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
    have hcont : ContinuousOn (F x) (Set.uIcc 0 (2 * Real.pi)) := by
      refine hc_cont.continuousOn.smul ?_
      refine (hg.continuousOn.mono hKU).comp
        (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
      intro θ _
      exact ⟨hxK, circleMap_mem_closedBall 0 hρ.le θ⟩
    exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F x₀) MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : ContinuousOn (F x₀) (Set.uIcc 0 (2 * Real.pi)) := by
      refine hc_cont.continuousOn.smul ?_
      refine (hg.continuousOn.mono hKU).comp
        (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
      intro θ _
      exact ⟨Metric.mem_closedBall_self (by positivity), circleMap_mem_closedBall 0 hρ.le θ⟩
    exact hcont.intervalIntegrable
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x₀)
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    let b := Module.finBasis ℂ E
    let φ : Fin (Module.finrank ℂ E) → (E →L[ℂ] ℂ) := fun j =>
      (ContinuousLinearMap.proj j).comp (b.equivFunL : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))
    have hdecomp : F' x₀ = ∑ j : Fin (Module.finrank ℂ E), fun θ => (φ j).smulRight (F' x₀ θ (b j)) := by
      ext θ v
      simp only [Finset.sum_apply, ContinuousLinearMap.coe_sum',
        ContinuousLinearMap.smulRight_apply, φ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      have hrepr : v = ∑ j : Fin (Module.finrank ℂ E), (b.equivFunL v j) • b j := by
        simp [b.equivFunL_apply]
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      rfl
    rw [hdecomp]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ => ?_
    refine (ContinuousLinearMap.smulRightL ℂ E W (φ j)).continuous.comp_aestronglyMeasurable ?_
    let v : E := b j
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖v‖ / (2 * δ))
    let approx : ℕ → ℝ → W := fun k θ =>
      c θ • (((k + N₀ + 1 : ℕ) : ℂ) •
        (g (x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v, circleMap 0 ρ θ) - g (x₀, circleMap 0 ρ θ)))
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ) (f := approx) (fun k => ?_) ?_
    · have hv_mem : x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v ∈ Metric.closedBall x₀ (2 * δ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Complex.norm_natCast]
        have hpos : (0 : ℝ) < ((k + N₀ + 1 : ℕ) : ℝ) := by positivity
        have hlt : ‖v‖ / (2 * δ) < ((k + N₀ + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀ + 1)
          linarith
        rw [inv_mul_eq_div, div_le_iff₀ hpos]
        rw [div_lt_iff₀ (by positivity)] at hlt
        linarith
      have hcont : ContinuousOn (approx k) (Set.uIcc 0 (2 * Real.pi)) := by
        refine hc_cont.continuousOn.smul (continuousOn_const.smul (ContinuousOn.sub ?_ ?_))
        · refine (hg.continuousOn.mono hKU).comp
            (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
          intro θ _
          exact ⟨hv_mem, circleMap_mem_closedBall 0 hρ.le θ⟩
        · refine (hg.continuousOn.mono hKU).comp
            (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
          intro θ _
          exact ⟨Metric.mem_closedBall_self (by positivity), circleMap_mem_closedBall 0 hρ.le θ⟩
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards with θ
      have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀ := by
        refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
          ⟨hx₀, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x₀ ?_
        exact differentiableAt_id.prodMk (differentiableAt_const _)
      have hline : HasDerivAt (fun t : ℂ => g (x₀ + t • v, circleMap 0 ρ θ))
          ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v) 0 := by
        have hid : HasDerivAt (fun t : ℂ => x₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x₀
        have hgd0 : HasFDerivAt (fun x' : E => g (x', circleMap 0 ρ θ))
            (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) (x₀ + (0 : ℂ) • v) := by
          simpa using hgd.hasFDerivAt
        simpa [Function.comp_def] using hgd0.comp_hasDerivAt 0 hid
      have htend : Filter.Tendsto (fun t : ℂ => t⁻¹ • (g (x₀ + t • v, circleMap 0 ρ θ) -
            g (x₀, circleMap 0 ρ θ))) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
          (nhds ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hline).congr (fun t => ?_)
        simp [slope_def_module]
      have hseq : Filter.Tendsto (fun k : ℕ => (((k + N₀ + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
        · have hshift : Filter.Tendsto (fun k : ℕ => k + N₀ + 1) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by omega⟩
          have hreal : Filter.Tendsto (fun k : ℕ => ((k + N₀ + 1 : ℕ) : ℝ)⁻¹)
              Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hshift)
          simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
        · simp [Nat.cast_add, Nat.cast_one]
          exact_mod_cast (by omega : k + N₀ + 1 ≠ 0)
      have hlim := htend.comp hseq
      have hlim2 : Filter.Tendsto (fun k : ℕ => approx k θ) Filter.atTop
          (nhds (c θ • (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v)) := by
        have : (fun k : ℕ => approx k θ) = fun k => c θ •
            ((((k + N₀ + 1 : ℕ) : ℂ)⁻¹)⁻¹ •
              (g (x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v, circleMap 0 ρ θ) - g (x₀, circleMap 0 ρ θ))) := by
          ext k
          simp [approx]
        rw [this]
        exact tendsto_const_nhds.smul (by simpa [Function.comp_def, inv_inv] using hlim)
      simpa [F'] using hlim2
  set B : ℝ := (d.factorial : ℝ) / (2 * Real.pi) * ρ⁻¹ ^ d * (M / δ)
  have hbound : ∀ᵐ (θ : ℝ) ∂MeasureTheory.volume,
      θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ x ∈ Metric.ball x₀ δ, ‖F' x θ‖ ≤ B := by
    filter_upwards with θ _ x hx
    have hc_norm : ‖c θ‖ = (d.factorial : ℝ) / (2 * Real.pi) * ρ⁻¹ ^ d := by
      have hcirc : ‖circleMap 0 ρ θ‖ = ρ := by
        rw [norm_circleMap_zero, abs_of_pos hρ]
      simp only [c, coeff, norm_mul, norm_div, norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        norm_pow, one_div, norm_inv, hcirc, inv_pow]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hρ0 : ρ ≠ 0 := hρ.ne'
      field_simp [Real.pi_ne_zero, hρ0]
      rw [← pow_succ']
    have hfderiv_norm : ‖fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x‖ ≤ M / δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      by_cases hu : u = 0
      · simp [hu]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set Ru : ℝ := δ / ‖u‖
      have hRu : 0 < Ru := div_pos hδ hu_pos
      let φ : ℂ → W := fun t => g (x + t • u, circleMap 0 ρ θ)
      have hφ_cb : ∀ t ∈ Metric.closedBall (0 : ℂ) Ru,
          (x + t • u, circleMap 0 ρ θ) ∈ K := by
        intro t ht
        refine ⟨?_, circleMap_mem_closedBall 0 hρ.le θ⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at ht ⊢
        rw [sub_zero] at ht
        have hx_dist : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx
        calc ‖(x + t • u) - x₀‖
            = ‖(x - x₀) + t • u‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖t • u‖ := norm_add_le _ _
          _ = ‖x - x₀‖ + ‖t‖ * ‖u‖ := by rw [norm_smul]
          _ ≤ δ + Ru * ‖u‖ := by gcongr
          _ = 2 * δ := by
              dsimp only [Ru]
              rw [div_mul_cancel₀ _ hu_pos.ne']
              ring
      have hφ_diff : DiffContOnCl ℂ φ (Metric.ball 0 Ru) := by
        have hdiff_cb : DifferentiableOn ℂ φ (Metric.closedBall 0 Ru) := by
          refine hg.comp ?_ (fun t ht => hKU (hφ_cb t ht))
          exact ((differentiableOn_const x).add (differentiableOn_id.smul_const u)).prodMk
            (differentiableOn_const _)
        exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall,
          hdiff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
      have hφ_bound : ∀ t ∈ Metric.sphere (0 : ℂ) Ru, ‖φ t‖ ≤ M := by
        intro t ht
        exact hM _ (hφ_cb t (Metric.sphere_subset_closedBall ht))
      have hderiv_le : ‖deriv φ 0‖ ≤ M / Ru :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRu hφ_diff hφ_bound
      have hderiv_eq : deriv φ 0 =
          (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u := by
        have hgx_mem : x ∈ U :=
          hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
        have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x := by
          refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
            ⟨hgx_mem, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x ?_
          exact differentiableAt_id.prodMk (differentiableAt_const _)
        have hid : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
        have hgd0 : HasFDerivAt (fun x' : E => g (x', circleMap 0 ρ θ))
            (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) (x + (0 : ℂ) • u) := by
          simpa using hgd.hasFDerivAt
        have hcomp : HasDerivAt φ ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u) 0 := by
          simpa [φ, Function.comp_def] using hgd0.comp_hasDerivAt 0 hid
        exact hcomp.deriv
      rw [hderiv_eq] at hderiv_le
      calc ‖(fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u‖
          ≤ M / Ru := hderiv_le
        _ = (M / δ) * ‖u‖ := by
            dsimp only [Ru]
            rw [div_div_eq_mul_div]
            ring
    dsimp only [F']
    rw [norm_smul, hc_norm]
    exact mul_le_mul_of_nonneg_left hfderiv_norm (by positivity)
  have hFderiv : ∀ᵐ (θ : ℝ) ∂MeasureTheory.volume,
      θ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (fun x' => F x' θ) (F' x θ) x := by
    filter_upwards with θ _ x hx
    have hgx_mem : x ∈ U :=
      hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
    have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x := by
      refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
        ⟨hgx_mem, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x ?_
      exact differentiableAt_id.prodMk (differentiableAt_const _)
    exact hgd.hasFDerivAt.const_smul (c θ)
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) hF_meas)
    hF_int hF'_meas hbound intervalIntegrable_const hFderiv
  have hdiff_int : DifferentiableAt ℂ (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ) x₀ :=
    hmain.differentiableAt
  have hev : (fun x : E => iteratedDeriv d (fun z : ℂ => g (x, z)) 0) =ᶠ[nhds x₀]
      (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    exact heq_on x hx
  exact (hdiff_int.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma differentiableOn_iteratedDeriv_at
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {U : Set E} (hU : IsOpen U) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {g : E × ℂ → W} (hg : DifferentiableOn ℂ g (U ×ˢ Metric.ball z₀ r))
    (d : ℕ) :
    DifferentiableOn ℂ (fun x : E => iteratedDeriv d (fun z : ℂ => g (x, z)) z₀) U := by
  let g' : E × ℂ → W := fun p => g (p.1, z₀ + p.2)
  have hg' : DifferentiableOn ℂ g' (U ×ˢ Metric.ball (0 : ℂ) r) := by
    refine hg.comp ?_ ?_
    · exact differentiableOn_fst.prodMk (differentiableOn_const z₀ |>.add differentiableOn_snd)
    · rintro ⟨x, w⟩ ⟨hx, hw⟩
      refine ⟨hx, ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hw
  have h0 := differentiableOn_iteratedDeriv_zero hU hr hg' d
  refine h0.congr (fun x _ => ?_)
  dsimp only [g']
  symm
  rw [iteratedDeriv_comp_const_add (f := fun w => g (x, w))]
  simp

open scoped Classical in
private noncomputable def toDisk (z : ℂ) : ↥disk :=
  if hz : z ∈ (disk : Set ℂ) then ⟨z, hz⟩ else origin

private lemma toDisk_coe (t : ↥disk) : toDisk (t : ℂ) = t := by
  classical
  simp [toDisk, t.2]

private lemma continuousAt_toDisk {z : ℂ} (hz : z ∈ (disk : Set ℂ)) : ContinuousAt toDisk z := by
  classical
  have hev : (fun w : ℂ => (toDisk w : ℂ)) =ᶠ[𝓝 z] id := by
    filter_upwards [disk.isOpen.mem_nhds hz] with w hw
    simp only [toDisk, dif_pos hw, id_eq]
  have hcont_coe : ContinuousAt (fun w : ℂ => (toDisk w : ℂ)) z :=
    continuousAt_id.congr hev.symm
  have htd : toDisk z = ⟨z, hz⟩ := dif_pos hz
  rw [ContinuousAt, htd, nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
  change Filter.Tendsto (fun w => (toDisk w : ℂ)) (𝓝 z) (𝓝 z)
  simpa [ContinuousAt, htd] using hcont_coe

private lemma mdifferentiableAt_toDisk {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) toDisk z := by
  classical
  have htd : toDisk z = ⟨z, hz⟩ := dif_pos hz
  rw [mdifferentiableAt_iff_target_of_mem_source (y := ⟨z, hz⟩)
    (by rw [htd]; exact mem_chart_source _ _)]
  refine ⟨continuousAt_toDisk hz, ?_⟩
  have hev : (extChartAt 𝓘(ℂ) (⟨z, hz⟩ : ↥disk) ∘ toDisk) =ᶠ[𝓝 z] id := by
    filter_upwards [disk.isOpen.mem_nhds hz] with w hw
    simp only [Function.comp_def, toDisk, dif_pos hw, extChartAt_coe]
    rfl
  exact mdifferentiableAt_id.congr_of_eventuallyEq hev

private noncomputable def extF {b m : ℕ} {B : CManifold b} {M : CManifold m}
    (F : B.carrier × ↥disk → M.carrier) (x : B.carrier) (z : ℂ) : M.carrier :=
  F (x, toDisk z)

private lemma mdifferentiableAt_extF_snd {b m : ℕ} {B : CManifold b} {M : CManifold m}
    {F : B.carrier × ↥disk → M.carrier}
    (hF : MDifferentiable (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) F)
    (x : B.carrier) {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, V m) (extF F x) z :=
  (hF (x, toDisk z)).comp z (mdifferentiableAt_const.prodMk (mdifferentiableAt_toDisk hz))

private lemma analyticAt_chart_extF {b m : ℕ} {B : CManifold b} {M : CManifold m}
    {F : B.carrier × ↥disk → M.carrier}
    (hF : MDifferentiable (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) F)
    {x : B.carrier} {y₀ : M.carrier} {z₀ : ℂ} (hz₀ : z₀ ∈ (disk : Set ℂ))
    (hy₀ : extF F x z₀ ∈ (chartAt (V m) y₀).source) :
    AnalyticAt ℂ (fun z => (chartAt (V m) y₀) (extF F x z)) z₀ := by
  have hcont : ContinuousAt (extF F x) z₀ := (mdifferentiableAt_extF_snd hF x hz₀).continuousAt
  have hmem : ∀ᶠ z in 𝓝 z₀, z ∈ (disk : Set ℂ) ∧ extF F x z ∈ (chartAt (V m) y₀).source :=
    Filter.Eventually.and (disk.isOpen.mem_nhds hz₀)
      (hcont.preimage_mem_nhds ((chartAt (V m) y₀).open_source.mem_nhds hy₀))
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hmem
  have hdiff : DifferentiableOn ℂ (fun z => (chartAt (V m) y₀) (extF F x z)) (Metric.ball z₀ r) := by
    intro z hz
    have hzd : z ∈ (disk : Set ℂ) := (hr_ball z hz).1
    have hzm : extF F x z ∈ (chartAt (V m) y₀).source := (hr_ball z hz).2
    have h1 := mdifferentiableAt_extF_snd hF x hzd
    have h2 : MDifferentiableAt 𝓘(ℂ, V m) 𝓘(ℂ, V m) (chartAt (V m) y₀) (extF F x z) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hzm
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, V m) (fun w => (chartAt (V m) y₀) (extF F x w)) z :=
      h2.comp z h1
    rw [mdifferentiableAt_iff_differentiableAt] at hcomp
    exact hcomp.differentiableWithinAt
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) z₀ (Metric.mem_ball_self hr)

private lemma analyticAt_coordChange {m : ℕ} {M : CManifold m} {y₀ y₁ y : M.carrier}
    (hy₁ : y ∈ (chartAt (V m) y₁).source) (hy₀ : y ∈ (chartAt (V m) y₀).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ, V m) y₀ ∘ (extChartAt 𝓘(ℂ, V m) y₁).symm)
      (extChartAt 𝓘(ℂ, V m) y₁ y) := by
  have hsrc : extChartAt 𝓘(ℂ, V m) y₁ y ∈
      ((extChartAt 𝓘(ℂ, V m) y₁).symm ≫ extChartAt 𝓘(ℂ, V m) y₀).source := by
    rw [PartialEquiv.trans_source'', PartialEquiv.symm_symm, PartialEquiv.symm_target]
    rw [← extChartAt_source 𝓘(ℂ, V m) y₁] at hy₁
    rw [← extChartAt_source 𝓘(ℂ, V m) y₀] at hy₀
    exact mem_image_of_mem _ ⟨hy₁, hy₀⟩
  have hcd := contDiffWithinAt_ext_coord_change (n := ω) (I := 𝓘(ℂ, V m)) y₀ y₁ hsrc
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hcd
  exact hcd.analyticAt

private lemma iteratedDeriv_chart_eq_zero {b m : ℕ} {B : CManifold b} {M : CManifold m}
    {f : B.carrier → M.carrier} {F : B.carrier × ↥disk → M.carrier}
    (hF : MDifferentiable (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) F)
    (hNoSec : NoHolomorphicSections f)
    {t₀ : ↥disk} (ht₀ : ∀ x : B.carrier, F (x, t₀) = f x) :
    ∀ k : ℕ, 1 ≤ k → ∀ (x : B.carrier) (y₀ : M.carrier),
      f x ∈ (chartAt (V m) y₀).source →
      iteratedDeriv k (fun z : ℂ => (chartAt (V m) y₀) (extF F x z)) (t₀ : ℂ) = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hf_diff : MDifferentiable 𝓘(ℂ, V b) 𝓘(ℂ, V m) f := by
      have heq : f = fun x => F (x, t₀) := funext fun x => (ht₀ x).symm
      rw [heq]
      exact hF.comp (mdifferentiable_id.prodMk mdifferentiable_const)
    let v : (x : B.carrier) → TangentSpace 𝓘(ℂ, V m) (f x) :=
      fun x => (iteratedDeriv k (fun z : ℂ => (chartAt (V m) (f x)) (extF F x z)) (t₀ : ℂ) : V m)
    have hv_diff : MDifferentiable 𝓘(ℂ, V b) (𝓘(ℂ, V m).prod 𝓘(ℂ, V m))
        (fun x => (⟨f x, v x⟩ : TangentBundle 𝓘(ℂ, V m) M.carrier)) := by
      intro x₀
      rw [mdifferentiableAt_totalSpace]
      refine ⟨hf_diff x₀, ?_⟩
      have hev_triv : (fun x => (trivializationAt (V m) (TangentSpace 𝓘(ℂ, V m)) (f x₀)
          (⟨f x, v x⟩ : TangentBundle 𝓘(ℂ, V m) M.carrier)).2) =ᶠ[𝓝 x₀]
          (fun x => iteratedDeriv k (fun z : ℂ => (chartAt (V m) (f x₀)) (extF F x z)) (t₀ : ℂ)) := by
        have hfx₀ : f ⁻¹' (chartAt (V m) (f x₀)).source ∈ 𝓝 x₀ :=
          hf_diff.continuous.continuousAt.preimage_mem_nhds
            ((chartAt (V m) (f x₀)).open_source.mem_nhds (mem_chart_source _ _))
        filter_upwards [hfx₀] with x hx
        have htriv : (trivializationAt (V m) (TangentSpace 𝓘(ℂ, V m)) (f x₀)
            (⟨f x, v x⟩ : TangentBundle 𝓘(ℂ, V m) M.carrier)).2 =
            fderiv ℂ (extChartAt 𝓘(ℂ, V m) (f x₀) ∘ (extChartAt 𝓘(ℂ, V m) (f x)).symm)
              (extChartAt 𝓘(ℂ, V m) (f x) (f x)) (v x) := by
          rw [TangentBundle.trivializationAt_apply]
          simp [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt]
        rw [htriv]
        let γ : ℂ → V m := fun z => (chartAt (V m) (f x)) (extF F x z)
        let ψ : V m → V m := extChartAt 𝓘(ℂ, V m) (f x₀) ∘ (extChartAt 𝓘(ℂ, V m) (f x)).symm
        have hγt₀ : extF F x (t₀ : ℂ) = f x := by
          simp [extF, toDisk_coe, ht₀ x]
        have hγ_an : AnalyticAt ℂ γ (t₀ : ℂ) :=
          analyticAt_chart_extF hF t₀.2 (by rw [hγt₀]; exact mem_chart_source _ _)
        have hψ_an : AnalyticAt ℂ ψ (γ (t₀ : ℂ)) := by
          simpa [γ, hγt₀, ψ] using
            analyticAt_coordChange (M := M) (y₀ := f x₀) (y₁ := f x) (mem_chart_source _ _) hx
        have hvan : ∀ j, 1 ≤ j → j < k → iteratedDeriv j γ (t₀ : ℂ) = 0 :=
          fun j hj1 hjk => ih j hjk hj1 x (f x) (mem_chart_source _ _)
        have hcomp := (iteratedDeriv_comp_of_vanishing hk hγ_an hψ_an hvan).2
        have hev_z : (fun z => ψ (γ z)) =ᶠ[𝓝 (t₀ : ℂ)]
            (fun z => (chartAt (V m) (f x₀)) (extF F x z)) := by
          have hcont_x : ContinuousAt (extF F x) (t₀ : ℂ) :=
            (mdifferentiableAt_extF_snd hF x t₀.2).continuousAt
          have hmem_x : ∀ᶠ z in 𝓝 (t₀ : ℂ), extF F x z ∈ (chartAt (V m) (f x)).source :=
            hcont_x.preimage_mem_nhds
              ((chartAt (V m) (f x)).open_source.mem_nhds (by rw [hγt₀]; exact mem_chart_source _ _))
          filter_upwards [hmem_x] with z hz
          simp only [ψ, γ, Function.comp_def]
          have h1 : (chartAt (V m) (f x)) (extF F x z) =
              extChartAt 𝓘(ℂ, V m) (f x) (extF F x z) := by
            simp [extChartAt]
          rw [h1, (extChartAt 𝓘(ℂ, V m) (f x)).left_inv (by rwa [extChartAt_source])]
          simp [extChartAt]
        have hcongr := hev_z.iteratedDeriv_eq k
        have hγ_val : γ (t₀ : ℂ) = extChartAt 𝓘(ℂ, V m) (f x) (f x) := by
          simp [γ, hγt₀, extChartAt]
        rw [← hγ_val, ← hcomp, hcongr]
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev_triv
      have hcont_F : ContinuousAt (fun p : B.carrier × ℂ => extF F p.1 p.2) (x₀, (t₀ : ℂ)) :=
        hF.continuous.continuousAt.comp
          (continuousAt_fst.prodMk
            (ContinuousAt.comp (g := toDisk) (f := Prod.snd) (continuousAt_toDisk t₀.2) continuousAt_snd))
      have hmem_prod : ∀ᶠ p : V b × ℂ in 𝓝 ((chartAt (V b) x₀) x₀, (t₀ : ℂ)),
          p.1 ∈ (chartAt (V b) x₀).target ∧
          p.2 ∈ (disk : Set ℂ) ∧
          extF F ((chartAt (V b) x₀).symm p.1) p.2 ∈ (chartAt (V m) (f x₀)).source := by
        have h1 : ∀ᶠ u : V b in 𝓝 ((chartAt (V b) x₀) x₀), u ∈ (chartAt (V b) x₀).target :=
          (chartAt (V b) x₀).open_target.mem_nhds ((chartAt (V b) x₀).map_source (mem_chart_source _ _))
        have h2 : ∀ᶠ z : ℂ in 𝓝 (t₀ : ℂ), z ∈ (disk : Set ℂ) :=
          disk.isOpen.mem_nhds t₀.2
        have hsymm_cont : ContinuousAt (fun p : V b × ℂ => extF F ((chartAt (V b) x₀).symm p.1) p.2)
            ((chartAt (V b) x₀) x₀, (t₀ : ℂ)) := by
          have hsymm_at : ContinuousAt (chartAt (V b) x₀).symm ((chartAt (V b) x₀) x₀) :=
            (chartAt (V b) x₀).continuousAt_symm ((chartAt (V b) x₀).map_source (mem_chart_source _ _))
          have hleft : (chartAt (V b) x₀).symm ((chartAt (V b) x₀) x₀) = x₀ :=
            (chartAt (V b) x₀).left_inv (mem_chart_source _ _)
          refine hcont_F.comp_of_eq
            ((ContinuousAt.comp (g := (chartAt (V b) x₀).symm) (f := Prod.fst) hsymm_at continuousAt_fst).prodMk
              continuousAt_snd) ?_
          simp [hleft]
        have hval : extF F ((chartAt (V b) x₀).symm ((chartAt (V b) x₀) x₀)) (t₀ : ℂ) = f x₀ := by
          rw [(chartAt (V b) x₀).left_inv (mem_chart_source _ _)]
          simp [extF, toDisk_coe, ht₀ x₀]
        have h3 := hsymm_cont.preimage_mem_nhds
          ((chartAt (V m) (f x₀)).open_source.mem_nhds (by rw [hval]; exact mem_chart_source _ _))
        have h1' : ∀ᶠ p : V b × ℂ in 𝓝 ((chartAt (V b) x₀) x₀, (t₀ : ℂ)),
            p.1 ∈ (chartAt (V b) x₀).target :=
          (continuousAt_fst (p := ((chartAt (V b) x₀) x₀, (t₀ : ℂ)))).tendsto.eventually h1
        have h2' : ∀ᶠ p : V b × ℂ in 𝓝 ((chartAt (V b) x₀) x₀, (t₀ : ℂ)),
            p.2 ∈ (disk : Set ℂ) :=
          (continuousAt_snd (p := ((chartAt (V b) x₀) x₀, (t₀ : ℂ)))).tendsto.eventually h2
        exact h1'.and (h2'.and h3)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hmem_prod
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hmem_prod
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hp1
      obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hp2
      let g : V b × ℂ → V m := fun p => (chartAt (V m) (f x₀)) (extF F ((chartAt (V b) x₀).symm p.1) p.2)
      have hg_diff : DifferentiableOn ℂ g (Metric.ball ((chartAt (V b) x₀) x₀) δ ×ˢ Metric.ball (t₀ : ℂ) r) := by
        rintro ⟨u, z⟩ ⟨hu, hz⟩
        have hmem := hp12 (hδ_ball u hu) (hr_ball z hz)
        have hmd_symm : MDifferentiableAt 𝓘(ℂ, V b) 𝓘(ℂ, V b) (chartAt (V b) x₀).symm u :=
          mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hmem.1
        have hmd_disk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) toDisk z := mdifferentiableAt_toDisk hmem.2.1
        have hmd_F : MDifferentiableAt (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) F
            ((chartAt (V b) x₀).symm u, toDisk z) := hF _
        have hmd_M : MDifferentiableAt 𝓘(ℂ, V m) 𝓘(ℂ, V m) (chartAt (V m) (f x₀))
            (extF F ((chartAt (V b) x₀).symm u) z) :=
          mdifferentiableAt_atlas (chart_mem_atlas _ _) hmem.2.2
        have hmd_g : MDifferentiableAt (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) g (u, z) :=
          hmd_M.comp (u, z) (hmd_F.comp (u, z) (hmd_symm.comp (u, z) mdifferentiableAt_fst |>.prodMk
            (hmd_disk.comp (u, z) mdifferentiableAt_snd)))
        rw [mdifferentiableAt_iff] at hmd_g
        have h2 := hmd_g.2
        simp only [writtenInExtChartAt, extChartAt_prod, extChartAt_self_eq,
          PartialEquiv.refl_prod_refl, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          Function.comp_id, Function.id_comp, ModelWithCorners.range_prod,
          modelWithCornersSelf_coe, range_id, univ_prod_univ, differentiableWithinAt_univ] at h2
        exact h2.differentiableWithinAt
      have hderiv_diff : DifferentiableAt ℂ
          (fun u : V b => iteratedDeriv k (fun z : ℂ => g (u, z)) (t₀ : ℂ))
          ((chartAt (V b) x₀) x₀) :=
        ((differentiableOn_iteratedDeriv_at Metric.isOpen_ball hr hg_diff k)
          ((chartAt (V b) x₀) x₀) (Metric.mem_ball_self hδ)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      have hmd_chart : MDifferentiableAt 𝓘(ℂ, V b) 𝓘(ℂ, V b) (chartAt (V b) x₀) x₀ :=
        mdifferentiableAt_atlas (chart_mem_atlas _ _) (mem_chart_source _ _)
      have hmd_comp : MDifferentiableAt 𝓘(ℂ, V b) 𝓘(ℂ, V m)
          (fun x => iteratedDeriv k (fun z : ℂ => g ((chartAt (V b) x₀) x, z)) (t₀ : ℂ)) x₀ :=
        (mdifferentiableAt_iff_differentiableAt.mpr hderiv_diff).comp x₀ hmd_chart
      refine hmd_comp.congr_of_eventuallyEq ?_
      have hx_mem : (chartAt (V b) x₀).source ∈ 𝓝 x₀ :=
        (chartAt (V b) x₀).open_source.mem_nhds (mem_chart_source _ _)
      filter_upwards [hx_mem] with x hx
      congr 1
      ext z
      simp [g, (chartAt (V b) x₀).left_inv hx]
    have hv_zero : ∀ x, v x = 0 := hNoSec v hv_diff
    intro x y₀ hy₀
    let γ : ℂ → V m := fun z => (chartAt (V m) (f x)) (extF F x z)
    let ψ : V m → V m := extChartAt 𝓘(ℂ, V m) y₀ ∘ (extChartAt 𝓘(ℂ, V m) (f x)).symm
    have hγt₀ : extF F x (t₀ : ℂ) = f x := by
      simp [extF, toDisk_coe, ht₀ x]
    have hγ_an : AnalyticAt ℂ γ (t₀ : ℂ) :=
      analyticAt_chart_extF hF t₀.2 (by rw [hγt₀]; exact mem_chart_source _ _)
    have hψ_an : AnalyticAt ℂ ψ (γ (t₀ : ℂ)) := by
      simpa [γ, hγt₀, ψ] using analyticAt_coordChange (M := M) (y₀ := y₀) (y₁ := f x) (mem_chart_source _ _) hy₀
    have hvan : ∀ j, 1 ≤ j → j < k → iteratedDeriv j γ (t₀ : ℂ) = 0 :=
      fun j hj1 hjk => ih j hjk hj1 x (f x) (mem_chart_source _ _)
    have hcomp := (iteratedDeriv_comp_of_vanishing hk hγ_an hψ_an hvan).2
    have hev_z : (fun z => ψ (γ z)) =ᶠ[𝓝 (t₀ : ℂ)] (fun z => (chartAt (V m) y₀) (extF F x z)) := by
      have hcont_x : ContinuousAt (extF F x) (t₀ : ℂ) :=
        (mdifferentiableAt_extF_snd hF x t₀.2).continuousAt
      have hmem_x : ∀ᶠ z in 𝓝 (t₀ : ℂ), extF F x z ∈ (chartAt (V m) (f x)).source :=
        hcont_x.preimage_mem_nhds
          ((chartAt (V m) (f x)).open_source.mem_nhds (by rw [hγt₀]; exact mem_chart_source _ _))
      filter_upwards [hmem_x] with z hz
      simp only [ψ, γ, Function.comp_def]
      have h1 : (chartAt (V m) (f x)) (extF F x z) = extChartAt 𝓘(ℂ, V m) (f x) (extF F x z) := by
        simp [extChartAt]
      rw [h1, (extChartAt 𝓘(ℂ, V m) (f x)).left_inv (by rwa [extChartAt_source])]
      simp [extChartAt]
    rw [← hev_z.iteratedDeriv_eq k, hcomp]
    have hvx : iteratedDeriv k γ (t₀ : ℂ) = 0 := hv_zero x
    rw [hvx, map_zero]

private lemma rigid_of_noHolomorphicSections {b m : ℕ} (B : CManifold b) (M : CManifold m)
    [CompactSpace B.carrier]
    (f : B.carrier → M.carrier) (F : B.carrier × ↥disk → M.carrier)
    (hF : MDifferentiable (𝓘(ℂ, V b).prod 𝓘(ℂ)) 𝓘(ℂ, V m) F)
    (hF0 : ∀ x, F (x, origin) = f x)
    (hNoSec : NoHolomorphicSections f) :
    ∀ (x : B.carrier) (t : ↥disk), F (x, t) = f x := by
  rcases isEmpty_or_nonempty B.carrier with hEmpty | hNonempty
  · intro x
    exact (IsEmpty.false x).elim
  let T : Set ↥disk := {t | ∀ x : B.carrier, F (x, t) = f x}
  have hT_nonempty : T.Nonempty := ⟨origin, hF0⟩
  have hT_closed : IsClosed T := by
    have hT_eq : T = ⋂ x : B.carrier, (fun t : ↥disk => F (x, t)) ⁻¹' {f x} := by
      ext t
      simp [T]
    rw [hT_eq]
    refine isClosed_iInter fun x => isClosed_singleton.preimage ?_
    exact hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨r_disk, hr_disk, hr_disk_sub⟩ := Metric.isOpen_iff.mp disk.isOpen (t₀ : ℂ) t₀.2
    have h_nbhd : ∀ x₀ : B.carrier,
        ∃ (U : Set B.carrier) (r : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < r ∧ r ≤ r_disk ∧
          ∀ x ∈ U, ∀ z ∈ Metric.ball (t₀ : ℂ) r, extF F x z ∈ (chartAt (V m) (f x₀)).source := by
      intro x₀
      have hcont : ContinuousAt (fun p : B.carrier × ℂ => extF F p.1 p.2) (x₀, (t₀ : ℂ)) :=
        hF.continuous.continuousAt.comp
          (continuousAt_fst.prodMk
            (ContinuousAt.comp (g := toDisk) (f := Prod.snd) (continuousAt_toDisk t₀.2) continuousAt_snd))
      have hval : extF F x₀ (t₀ : ℂ) = f x₀ := by simp [extF, toDisk_coe, ht₀ x₀]
      have hmem := hcont.preimage_mem_nhds
        ((chartAt (V m) (f x₀)).open_source.mem_nhds (by rw [hval]; exact mem_chart_source _ _))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hmem
      obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hp1
      obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hp2
      refine ⟨U, min r₁ r_disk, hU_open, hx₀U, lt_min hr₁ hr_disk, min_le_right _ _, ?_⟩
      intro x hx z hz
      exact hp12 (Set.mk_mem_prod (hU_sub hx) (hr₁_ball z (Metric.ball_subset_ball (min_le_left _ _) hz)))
    choose U r hU_open hxU hr_pos hr_le hU_prop using h_nbhd
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨x⟩ := hNonempty
      have hx_cov : x ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨i, hi, _⟩ := hx_cov
      exact ⟨i, hi⟩
    let R : ℝ := s.inf' hs_ne r
    have hR_pos : 0 < R := (Finset.lt_inf'_iff hs_ne).mpr fun x₀ _ => hr_pos x₀
    refine ⟨R, hR_pos, fun t ht x => ?_⟩
    have hx_cov : x ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨x₀, hx₀s, hxU₀⟩ := hx_cov
    have hR_le : R ≤ r x₀ := Finset.inf'_le r hx₀s
    let γ : ℂ → V m := fun z => (chartAt (V m) (f x₀)) (extF F x z)
    have hγ_diff : DifferentiableOn ℂ γ (Metric.ball (t₀ : ℂ) (r x₀)) := by
      intro z hz
      have hzd : z ∈ (disk : Set ℂ) := hr_disk_sub (Metric.ball_subset_ball (hr_le x₀) hz)
      have hzm : extF F x z ∈ (chartAt (V m) (f x₀)).source := hU_prop x₀ x hxU₀ z hz
      have h1 := mdifferentiableAt_extF_snd hF x hzd
      have h2 : MDifferentiableAt 𝓘(ℂ, V m) 𝓘(ℂ, V m) (chartAt (V m) (f x₀)) (extF F x z) :=
        mdifferentiableAt_atlas (chart_mem_atlas _ _) hzm
      have hcomp := (h2.comp z h1)
      rw [mdifferentiableAt_iff_differentiableAt] at hcomp
      exact hcomp.differentiableWithinAt
    have hγ_deriv : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k γ (t₀ : ℂ) = 0 := by
      intro k hk
      exact iteratedDeriv_chart_eq_zero hF hNoSec ht₀ k hk x (f x₀) (by
        have hfx : f x = extF F x (t₀ : ℂ) := by simp [extF, toDisk_coe, ht₀ x]
        rw [hfx]
        exact hU_prop x₀ x hxU₀ (t₀ : ℂ) (Metric.mem_ball_self (hr_pos x₀)))
    have hzt : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) (r x₀) := by
      have : dist (t : ℂ) (t₀ : ℂ) < R := ht
      exact lt_of_lt_of_le this hR_le
    have hsum := Complex.taylorSeries_eq_on_ball hγ_diff hzt
    have hγ_eq : γ (t : ℂ) = γ (t₀ : ℂ) := by
      rw [← hsum, tsum_eq_single 0]
      · simp
      · intro n hn
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        simp [hγ_deriv n hn1]
    have hsrc1 : F (x, t) ∈ (chartAt (V m) (f x₀)).source := by
      have h := hU_prop x₀ x hxU₀ (t : ℂ) hzt
      simpa [extF, toDisk_coe] using h
    have hsrc0 : f x ∈ (chartAt (V m) (f x₀)).source := by
      have h := hU_prop x₀ x hxU₀ (t₀ : ℂ) (Metric.mem_ball_self (hr_pos x₀))
      simpa [extF, toDisk_coe, ht₀ x] using h
    have hγ_eq' : (chartAt (V m) (f x₀)) (F (x, t)) = (chartAt (V m) (f x₀)) (f x) := by
      simpa [γ, extF, toDisk_coe, ht₀ x] using hγ_eq
    exact (chartAt (V m) (f x₀)).injOn hsrc1 hsrc0 hγ_eq'
  have hPre : PreconnectedSpace ↥disk :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have hT_univ : T = Set.univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ hT_nonempty
  intro x t
  have ht : t ∈ T := hT_univ ▸ Set.mem_univ t
  exact ht x

end OMA.P_mse_2633765

theorem OMA.solution : type_of% @OMA.S_mse_2633765.main := by
  intro b n m B M X rep f _ hCompact _ _ _ _ _ hNoSec Y _ F hClass
  exact OMA.P_mse_2633765.rigid_of_noHolomorphicSections B M f F hClass.1.1 hClass.2 hNoSec
