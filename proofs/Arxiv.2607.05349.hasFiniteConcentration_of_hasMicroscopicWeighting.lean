import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/- Each scaled row has the same value (1 - total mass) / t.
Its limit gives a constant distance potential. Multiplying back by t
shows that the limiting mass is one. -/

-- Original proof: @luciusacarr. Earlier work by @MMexicann, @mnewlin and @bouchetcyril-commits.
open Filter Matrix
open scoped Topology
open Arxiv.«2607.05349»

private theorem similarity_det_eventually_ne {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (similarityMatrix X t).det ≠ 0 := by
  classical
  let f := fun t => (similarityMatrix X t).det
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    intro t _
    simp only [f, Matrix.det_apply, similarityMatrix, Units.smul_def, Matrix.of_apply]
    fun_prop
  have hmat : Tendsto (similarityMatrix X) atTop (𝓝 (1 : Matrix X X ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simp [similarityMatrix]
    · simpa [similarityMatrix, Function.comp_def, Matrix.one_apply, hij, mul_comm] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (dist_pos.mpr hij))
  have hlim : Tendsto f atTop (𝓝 1) := by
    simpa only [f, Function.comp_def, id_eq, Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix X X ℝ)).comp hmat
  obtain ⟨t, ht⟩ := (hlim.eventually_ne one_ne_zero).exists
  rcases (ha 0 (Set.mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact False.elim (ht (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) h (Set.mem_univ t)))
  · exact h.filter_mono (nhdsGT_le_nhdsNE 0)

private theorem exp_slope_right (d : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (-t * d) - 1) / t)
      (𝓝[>] 0) (𝓝 (-d)) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t * d)) (-d) 0 := by
    simpa [Pi.neg_apply, id] using ((hasDerivAt_id (0 : ℝ)).neg.mul_const d).exp
  simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using h.tendsto_slope_zero_right

theorem OMA.solution : type_of% @Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting := by
  intro X _ _ _ _ h
  obtain ⟨w, hw⟩ := h
  let W := weighting X
  have hw' (j : X) : Tendsto (fun t => W t j) (𝓝[>] 0) (𝓝 (w j)) :=
    (tendsto_pi_nhds.mp hw) j
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), similarityMatrix X t *ᵥ W t = 1 := by
    filter_upwards [similarity_det_eventually_ne (X := X)] with t ht
    simp only [W, weighting, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
      one_mulVec]
  let i₀ : X := Classical.choice inferInstance
  let D := distanceMatrix X
  have common (a : X) : Tendsto (fun t => (1 - ∑ j, W t j) / t)
      (𝓝[>] 0) (𝓝 (-(D *ᵥ w) a)) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => (exp_slope_right (dist a j)).mul (hw' j))
    simp only [neg_mul, Finset.sum_neg_distrib] at h
    refine h.congr' ?_
    filter_upwards [heq] with t ht
    have hr : ∑ j, Real.exp (-t * dist a j) * W t j = 1 := congrFun ht a
    simp only [neg_mul] at hr
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, one_mul,
      Finset.sum_sub_distrib, hr]
  refine ⟨w, (D *ᵥ w) i₀, ?_, funext fun i =>
    neg_injective (tendsto_nhds_unique (common i) (common i₀))⟩
  have hz : Tendsto (fun t => 1 - ∑ j, W t j) (𝓝[>] 0) (𝓝 0) := by
    have h := (common i₀).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (ne_of_gt ht)
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ (fun j _ => hw' j))) hz)).symm
