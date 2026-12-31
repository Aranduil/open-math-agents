import OMAStatements.S_mo_368608_c2

-- Problem: Balls in minimal systems II
-- Upstream: open-math-agents statements/mo-368608-c2.lean
-- Source: https://mathoverflow.net/questions/368608
-- Idea. If some point has positive mass, its orbit lies in a finite set, so X is finite and
-- frontiers are empty. Otherwise let q_j be a dense sequence, g_0 = dist(·,p),
-- g_{j+1} = dist(·,p) dist(·,q_j) and f_t = ∑ t^i g_i. For x ≠ y the power series f_t(x) - f_t(y)
-- is not zero, so it vanishes for almost no t; by Fubini some f = f_t has (μ×μ){f(x) = f(y)} = 0,
-- hence all levels of f are null. The map x ↦ f x · exp(-dist(x,·)) embeds X into C(X,ℝ), and the
-- pulled back metric is compatible with distance f to p, so frontiers of balls about p lie in
-- levels of f.

section

open MeasureTheory Set

namespace OMA

lemma zero_null (c : ℕ → ℝ) (M : ℝ) (hM : ∀ i, |c i| ≤ M) (hne : c ≠ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (1/2)), ∑' i, c i * t ^ i ≠ 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hr : (1 : ENNReal) ≤ p.radius := by
    simpa using p.le_radius_of_bound M (r := 1) fun n => by
      simpa [hp, FormalMultilinearSeries.ofScalars_norm] using hM n
  have hf := p.hasFPowerSeriesOnBall (one_pos.trans_le hr)
  have han : AnalyticOnNhd ℝ p.sum (Metric.ball 0 1) := hf.analyticOnNhd.mono <| by
    rw [← Metric.eball_ofReal, ENNReal.ofReal_one]; exact Metric.eball_subset_eball hr
  have h := ae_restrict_le_codiscreteWithin (μ := volume) measurableSet_ball <|
    (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball _ _).isPreconnected).resolve_left fun h => hne <|
      (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1 <|
      hf.hasFPowerSeriesAt.eq_zero_of_eventually <| h.eventuallyEq_of_mem <|
      Metric.ball_mem_nhds 0 one_pos
  filter_upwards [ae_mono (Measure.restrict_mono (show Ioo (0:ℝ) (1/2) ⊆ Metric.ball 0 1 by
    rw [Real.ball_eq_Ioo]; exact Ioo_subset_Ioo (by norm_num) (by norm_num)) le_rfl) h] with t ht
  exact (FormalMultilinearSeries.ofScalars_sum_eq c t).symm.trans_ne ht

/-- On a compact metric space with an atomless probability measure there is a continuous
function dominating the distance to `p`, vanishing at `p`, all of whose levels are null. -/
lemma exists_fun {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hat : ∀ x, μ {x} = 0) (p : X) :
    ∃ f : X → ℝ, Continuous f ∧ f p = 0 ∧ (∀ x, dist x p ≤ f x) ∧ ∀ r : ℝ, μ {x | f x = r} = 0 := by
  have : Nonempty X := ⟨p⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
  let D := Metric.diam (univ : Set X)
  have hD (x y : X) : dist x y ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  -- coefficients
  let g : ℕ → X → ℝ := fun i x => i.casesOn (dist x p) fun j => dist x p * dist x (q j)
  have gnn i x : 0 ≤ g i x := i.casesOn dist_nonneg fun _ => mul_nonneg dist_nonneg dist_nonneg
  have gle i x : g i x ≤ D + D * D := i.casesOn
    ((hD x p).trans (le_add_of_nonneg_right (mul_nonneg hD0 hD0)))
    fun j => (mul_le_mul (hD x p) (hD x (q j)) dist_nonneg hD0).trans (le_add_of_nonneg_left hD0)
  have gc i : Continuous (g i) := by cases i <;> simp only [g] <;> fun_prop
  have gsep x y (hxy : x ≠ y) : (fun i => g i x - g i y) ≠ 0 := by
    intro h
    have hcon i : g i x = g i y := sub_eq_zero.1 (congrFun h i)
    have h0 : dist x p = dist y p := hcon 0
    have hpos : dist x p ≠ 0 := fun h => hxy <| by
      rw [dist_eq_zero.1 h, dist_eq_zero.1 (h0.symm.trans h)]
    have h2 : dist x = dist y := hq.equalizer (continuous_const.dist continuous_id)
      (continuous_const.dist continuous_id) <| funext fun j => mul_left_cancel₀ hpos <| by
        simpa only [g, ← h0, Function.comp_apply] using hcon (j + 1)
    exact hxy (dist_eq_zero.1 ((congrFun h2 y).trans (dist_self y)))
  -- clamped parameter
  let cl : ℝ → ℝ := fun t => max 0 (min t (1/2))
  have cl0 t : 0 ≤ cl t := le_max_left _ _
  have cl1 t : cl t ≤ 1/2 := max_le (by norm_num) (min_le_right _ _)
  let G : ℝ → X → ℝ := fun t x => ∑' i, g i x * cl t ^ i
  have hbd i t x : ‖g i x * cl t ^ i‖ ≤ (D + D * D) * (1/2) ^ i := by
    rw [Real.norm_of_nonneg (mul_nonneg (gnn i x) (pow_nonneg (cl0 t) i))]
    exact mul_le_mul (gle i x) (pow_le_pow_left₀ (cl0 t) (cl1 t) i) (pow_nonneg (cl0 t) i)
      (by positivity)
  have hsumm := summable_geometric_two.mul_left (D + D * D)
  have Gsum t x : Summable fun i => g i x * cl t ^ i := hsumm.of_norm_bounded fun i => hbd i t x
  have Gc : Continuous fun z : ℝ × X => G z.1 z.2 :=
    continuous_tsum (fun i => ((gc i).comp continuous_snd).mul
      (((by fun_prop : Continuous cl).comp continuous_fst).pow i)) hsumm fun i z => hbd i z.1 z.2
  -- Fubini
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) (1/2))
  have : NullSingletonClass μ := ⟨hat⟩
  have key : ∀ᵐ t ∂ν, ∀ᵐ z ∂μ.prod μ, G t z.1 ≠ G t z.2 := by
    refine (Measure.ae_ae_comm (isOpen_ne_fun (Gc.comp₂ continuous_fst continuous_snd.fst)
      (Gc.comp₂ continuous_fst continuous_snd.snd)).measurableSet).2 ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).2
      (.of_forall fun x => (μ.ae_ne x).mono fun _ => Ne.symm)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo, zero_null (fun i => g i z.1 - g i z.2) _
      (fun i => abs_sub_le_of_nonneg_of_le (gnn i z.1) (gle i z.1) (gnn i z.2) (gle i z.2))
      (gsep _ _ hz)] with t ht h e
    have : cl t = t := by simp only [cl, min_eq_left ht.2.le, max_eq_right ht.1.le]
    simp only [sub_mul] at h
    rw [← this, (Gsum t z.1).tsum_sub (Gsum t z.2)] at h
    exact h (sub_eq_zero.2 e)
  have : (ae ν).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨t, ht⟩ := key.exists
  refine ⟨G t, Gc.comp₂ continuous_const continuous_id, ?_, fun x => ?_, fun r => ?_⟩
  · have : ∀ i, g i p = 0 := fun i => by cases i <;> simp [g]
    simp [G, this]
  · simpa [g, G] using (Gsum t x).le_tsum 0 fun i _ => mul_nonneg (gnn i x) (pow_nonneg (cl0 t) i)
  · have h5 : (μ.prod μ) ({x | G t x = r} ×ˢ {x | G t x = r}) = 0 :=
      measure_mono_null (fun z hz => not_not.2 (Eq.trans hz.1 (Eq.symm hz.2))) (ae_iff.1 ht)
    simpa [Measure.prod_prod] using h5

/-- If some point has positive mass, the space is finite. -/
lemma finite_of_atom {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X → X) (hT : ∀ x, DenseRange fun n : ℕ => T^[n] x) (μ : Measure X)
    [IsProbabilityMeasure μ] (hm : MeasurePreserving T μ μ) (x₀ : X) (hx : μ {x₀} ≠ 0) :
    Finite X := by
  have hfin : {x : X | μ {x₀} ≤ μ {x}}.Finite :=
    Measure.finite_const_le_meas_of_disjoint_iUnion μ (pos_iff_ne_zero.2 hx)
      measurableSet_singleton (fun _ _ => disjoint_singleton.2) (measure_ne_top _ _)
  have horb (n : ℕ) : μ {x₀} ≤ μ {T^[n] x₀} := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((measure_mono fun _ h => congrArg T h).trans_eq
        (hm.measure_preimage (measurableSet_singleton _).nullMeasurableSet))
  have h1 := hfin.isClosed.closure_subset_iff.2 (range_subset_iff.2 horb)
  rw [(hT x₀).closure_range, univ_subset_iff] at h1
  exact finite_univ_iff.1 (h1 ▸ hfin)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_368608_c2.main := by
  intro X m _ hne _ _ T _ hT μ hμ hm _
  obtain ⟨p⟩ := hne
  by_cases hat : ∀ x, μ {x} = 0
  · obtain ⟨f, hf, h0, hle, hr⟩ := OMA.exists_fun μ hat p
    have nn x : 0 ≤ f x := dist_nonneg.trans (hle x)
    let Φ : C(X, C(X, ℝ)) :=
      ContinuousMap.curry ⟨fun z => f z.1 * Real.exp (-dist z.1 z.2), by fun_prop⟩
    have hN x : ‖Φ x‖ = f x := le_antisymm
      ((ContinuousMap.norm_le _ (nn x)).2 fun z => by
        simp only [Φ, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        rw [Real.norm_of_nonneg (mul_nonneg (nn x) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (nn x)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 dist_nonneg)))
      (by simpa [Φ, abs_of_nonneg (nn x)] using (Φ x).norm_coe_le_norm x)
    have hΦ : Function.Injective Φ := fun x y h => by
      have e : f x = f y := by rw [← hN, ← hN, h]
      have h1 : f x * Real.exp (-dist x x) = f y * Real.exp (-dist y x) := DFunLike.congr_fun h x
      rcases eq_or_ne (f x) 0 with hx | hx
      · exact (dist_le_zero.1 ((hle x).trans_eq hx)).trans
          (dist_le_zero.1 ((hle y).trans_eq (e.symm.trans hx))).symm
      · rw [dist_self, neg_zero, Real.exp_zero, ← e] at h1
        exact (dist_eq_zero.1 (neg_eq_zero.1
          ((Real.exp_eq_one_iff _).1 (mul_left_cancel₀ hx h1).symm))).symm
    have hp : Φ p = 0 := by ext; simp [Φ, h0]
    refine ⟨p, (Φ.continuous.isClosedEmbedding hΦ).isEmbedding.comapMetricSpace Φ, rfl,
      fun r _ => ?_⟩
    change μ (frontier {x | dist (Φ x) (Φ p) < r}) = 0
    simp only [hp, dist_zero_right, hN]
    exact measure_mono_null (frontier_lt_subset_eq hf continuous_const) (hr r)
  · push Not at hat
    obtain ⟨x₀, hx⟩ := hat
    have := OMA.finite_of_atom T hT μ hm x₀ hx
    exact ⟨p, m, rfl, fun r _ => by rw [(isClopen_discrete _).frontier_eq]; exact measure_empty⟩

end
