import OMAStatements.S_mo_368608_c2

-- Problem: Balls in minimal systems II
-- Upstream: open-math-agents statements/mo-368608-c2.lean
-- Source: https://mathoverflow.net/questions/368608
-- Idea. If some point has positive mass, its orbit lies in a finite set, so X is finite and
-- frontiers are empty. Otherwise let q_j be a dense sequence, g_0 = dist(·,p),
-- g_{j+1} = dist(·,p) dist(·,q_j) and f_t = ∑ t^i g_i. For x ≠ y the power series f_t(x) - f_t(y)
-- is not zero, so it vanishes for almost no t; by Fubini some f = f_t has (μ×μ){f(x) = f(y)} = 0,
-- hence all levels of f are null. The metric min(dist(x,y) + |f x - f y|, f x + f y) induces the
-- topology and has distance f to p, so frontiers of balls about p lie in levels of f.

open MeasureTheory Set

namespace OMA

lemma zero_null (c : ℕ → ℝ) (M : ℝ) (hM : ∀ i, |c i| ≤ M) (hne : ∃ i, c i ≠ 0) :
    volume.restrict (Ioo (0:ℝ) (1/2)) {t : ℝ | ∑' i, c i * t ^ i = 0} = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hr : (1 : ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound M (r := 1) (fun n => by
      simpa [hp, FormalMultilinearSeries.ofScalars_norm] using hM n)
    simpa using this
  have hf := p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hr)
  have hs : ∀ t, p.sum t = ∑' i, c i * t ^ i := by
    intro t
    have := FormalMultilinearSeries.ofScalars_sum_eq c t
    simpa [FormalMultilinearSeries.ofScalarsSum] using this
  have han : AnalyticOnNhd ℝ p.sum (Ioo (-1:ℝ) 1) := by
    refine hf.analyticOnNhd.mono ?_
    intro t ht
    refine Metric.eball_subset_eball hr ?_
    simp only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (abs_lt.2 ht)
  have hx : ∃ x ∈ Ioo (-1:ℝ) 1, p.sum x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 := by
      refine hf.hasFPowerSeriesAt.congr ?_
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) one_pos] with x hx using hcon x hx
    have := h0.eq_zero
    rw [hp, FormalMultilinearSeries.ofScalars_series_eq_zero] at this
    obtain ⟨i, hi⟩ := hne
    exact hi (congrFun this i)
  obtain ⟨x, hxU, hx0⟩ := hx
  have hcod := han.preimage_zero_mem_codiscreteWithin hx0 hxU (isConnected_Ioo (by norm_num))
  have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (-1:ℝ)) (b := 1)) hcod
  have h2 := Measure.restrict_mono (show Ioo (0:ℝ) (1/2) ⊆ Ioo (-1:ℝ) 1 from
    Ioo_subset_Ioo (by norm_num) (by norm_num)) (le_refl (volume : Measure ℝ))
  refine measure_mono_null ?_ (h2.absolutelyContinuous this)
  intro t ht
  simpa [hs] using ht

/-- On a compact metric space with an atomless probability measure there is a continuous
nonnegative function vanishing exactly at `p` all of whose positive levels are null. -/
lemma exists_fun {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hat : ∀ x, μ {x} = 0) (p : X) :
    ∃ f : X → ℝ, Continuous f ∧ f p = 0 ∧ (∀ x, x ≠ p → 0 < f x) ∧
      ∀ r : ℝ, μ {x | f x = r} = 0 := by
  have : Nonempty X := ⟨p⟩
  have : SecondCountableTopology X := inferInstance
  let q : ℕ → X := TopologicalSpace.denseSeq X
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq X
  let D : ℝ := Metric.diam (univ : Set X)
  have hD : ∀ x y : X, dist x y ≤ D := fun x y =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  -- coefficients
  let g : ℕ → X → ℝ := fun i x => Nat.casesOn i (dist x p) (fun j => dist x p * dist x (q j))
  have g0 : ∀ x, g 0 x = dist x p := fun _ => rfl
  have gs : ∀ j x, g (j + 1) x = dist x p * dist x (q j) := fun _ _ => rfl
  have gnn : ∀ i x, 0 ≤ g i x := by
    rintro (_ | j) x
    · rw [g0]; positivity
    · rw [gs]; positivity
  have gle : ∀ i x, g i x ≤ D + D * D := by
    rintro (_ | j) x
    · rw [g0]; nlinarith [hD x p]
    · rw [gs]
      have := mul_le_mul (hD x p) (hD x (q j)) dist_nonneg hD0
      linarith
  have gc : ∀ i, Continuous (g i) := by
    rintro (_ | j)
    · exact continuous_id.dist continuous_const
    · exact (continuous_id.dist continuous_const).mul (continuous_id.dist continuous_const)
  have gsep : ∀ x y, x ≠ y → ∃ i, g i x - g i y ≠ 0 := by
    intro x y hxy
    by_contra hcon
    push Not at hcon
    have h0 : dist x p = dist y p := by have := hcon 0; rw [g0, g0] at this; linarith
    rcases eq_or_ne x p with hxp | hxp
    · subst hxp; rw [dist_self] at h0
      exact hxy (dist_eq_zero.1 h0.symm).symm
    · have hpos : dist x p ≠ 0 := dist_ne_zero.2 hxp
      have h1 : ∀ z ∈ range q, dist x z = dist y z := by
        rintro _ ⟨j, rfl⟩
        have := hcon (j + 1)
        rw [gs, gs, ← h0, ← mul_sub] at this
        have := (mul_eq_zero.1 this).resolve_left hpos
        linarith
      have h2 : (fun z => dist x z) = fun z => dist y z :=
        Continuous.ext_on hq (continuous_const.dist continuous_id)
          (continuous_const.dist continuous_id) h1
      have := congrFun h2 y
      simp only [dist_self] at this
      exact hxy (dist_eq_zero.1 this)
  -- clamped parameter
  let cl : ℝ → ℝ := fun t => max 0 (min t (1/2))
  have clc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have cl0 : ∀ t, 0 ≤ cl t := fun t => le_max_left _ _
  have cl1 : ∀ t, cl t ≤ 1/2 := fun t => max_le (by norm_num) (min_le_right _ _)
  have cle : ∀ t ∈ Ioo (0:ℝ) (1/2), cl t = t := fun t ht => by
    simp only [cl]; rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  let G : ℝ → X → ℝ := fun t x => ∑' i, g i x * cl t ^ i
  have hbd : ∀ i t x, ‖g i x * cl t ^ i‖ ≤ (D + D * D) * (1/2) ^ i := by
    intro i t x
    rw [Real.norm_of_nonneg (mul_nonneg (gnn i x) (pow_nonneg (cl0 t) i))]
    exact mul_le_mul (gle i x) (pow_le_pow_left₀ (cl0 t) (cl1 t) i) (pow_nonneg (cl0 t) i)
      (by positivity)
  have hsumm : Summable fun i : ℕ => (D + D * D) * (1/2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have Gsum : ∀ t x, Summable fun i => g i x * cl t ^ i := fun t x =>
    Summable.of_norm_bounded hsumm (fun i => hbd i t x)
  have Gc : Continuous fun z : ℝ × X => G z.1 z.2 :=
    continuous_tsum (fun i => ((gc i).comp continuous_snd).mul ((clc.comp continuous_fst).pow i))
      hsumm (fun i z => hbd i z.1 z.2)
  -- Fubini
  let ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) (1/2))
  let S : Set (ℝ × (X × X)) := {z | G z.1 z.2.1 = G z.1 z.2.2}
  have hS : MeasurableSet S := by
    apply IsClosed.measurableSet
    exact isClosed_eq (Gc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (Gc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hdiag : ∀ᵐ z ∂(μ.prod μ), z.1 ≠ z.2 := by
    have hm : MeasurableSet {z : X × X | z.1 = z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have : (μ.prod μ) {z : X × X | z.1 = z.2} = 0 := by
      rw [Measure.measure_prod_null hm]
      refine Filter.Eventually.of_forall fun x => ?_
      refine measure_mono_null ?_ (hat x)
      intro y hy
      exact (show x = y from hy).symm
    rw [ae_iff]; simpa using this
  have hslice : ∀ z : X × X, z.1 ≠ z.2 → ν {t | (t, z) ∈ S} = 0 := by
    intro z hz
    have := zero_null (fun i => g i z.1 - g i z.2) (2 * (D + D * D)) (fun i => by
      rw [abs_le]
      constructor <;> linarith [gnn i z.1, gnn i z.2, gle i z.1, gle i z.2]) (gsep _ _ hz)
    have hae : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
    have h3 : ∀ᵐ t ∂ν, ¬ (∑' i, (g i z.1 - g i z.2) * t ^ i = 0) := by
      rw [ae_iff]; simp only [not_not]; exact this
    have h4 : ∀ᵐ t ∂ν, ¬ ((t, z) ∈ S) := by
      filter_upwards [hae, h3] with t ht h3 hmem
      apply h3
      have hmem : G t z.1 = G t z.2 := hmem
      have e := (Gsum t z.1).tsum_sub (Gsum t z.2)
      rw [cle t ht] at e
      simp only [sub_mul]
      rw [e]
      simp only [G, cle t ht] at hmem
      linarith
    rw [ae_iff] at h4; simpa using h4
  have hnull : ((μ.prod μ).prod ν) (Prod.swap ⁻¹' S) = 0 := by
    rw [Measure.measure_prod_null (measurable_swap hS)]
    filter_upwards [hdiag] with z hz using hslice z hz
  have hnull2 : (ν.prod (μ.prod μ)) S = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS]; exact hnull
  have hae2 := Measure.measure_ae_null_of_prod_null hnull2
  have hνne : (ae ν).NeBot := by
    rw [ae_neBot]
    intro h
    have : ν univ = 0 := by rw [h]; simp
    simp [ν] at this
  obtain ⟨t, ht1, ht2⟩ := (hae2.and
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1/2)))).exists
  refine ⟨G t, Gc.comp (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · simp only [G]
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    refine tsum_congr ?_
    rintro (_ | j)
    · simp [g0]
    · simp [gs]
  · intro x hx
    refine (Gsum t x).tsum_pos (fun i => mul_nonneg (gnn i x) (pow_nonneg (cl0 t) i)) 0 ?_
    simpa [g0] using hx
  · intro r
    have hsub : {x | G t x = r} ×ˢ {x | G t x = r} ⊆ Prod.mk t ⁻¹' S := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact (show G t x = r from hx).trans (show G t y = r from hy).symm
    have h5 := measure_mono_null hsub ht1
    rw [Measure.prod_prod] at h5
    simpa using h5

/-- The metric whose distance to `p` is `f`. -/
noncomputable def newMetric {X : Type*} [MetricSpace X] (p : X) (f : X → ℝ)
    (h0 : f p = 0) (hpos : ∀ x, x ≠ p → 0 < f x) : MetricSpace X where
  dist x y := min (dist x y + |f x - f y|) (f x + f y)
  dist_self x := by
    have : 0 ≤ f x := by
      rcases eq_or_ne x p with rfl | h
      · exact h0.ge
      · exact (hpos x h).le
    simp [this]
  dist_comm x y := by rw [dist_comm, abs_sub_comm, add_comm (f x)]
  dist_triangle x y z := by
    have nn : ∀ x, 0 ≤ f x := by
      intro x
      rcases eq_or_ne x p with rfl | h
      · exact h0.ge
      · exact (hpos x h).le
    have h1 := dist_triangle x y z
    have h2 := abs_sub_le (f x) (f y) (f z)
    have h3 := le_abs_self (f x - f y)
    have h4 := neg_abs_le (f y - f z)
    have d1 := dist_nonneg (x := x) (y := y)
    have d2 := dist_nonneg (x := y) (y := z)
    have := nn y
    rcases min_cases (dist x y + |f x - f y|) (f x + f y) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases min_cases (dist y z + |f y - f z|) (f y + f z) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  eq_of_dist_eq_zero := by
    intro x y h
    have nn : ∀ x, 0 ≤ f x := by
      intro x
      rcases eq_or_ne x p with rfl | h
      · exact h0.ge
      · exact (hpos x h).le
    have h : min (dist x y + |f x - f y|) (f x + f y) = 0 := h
    rcases min_choice (dist x y + |f x - f y|) (f x + f y) with e | e
    · rw [e] at h
      have := abs_nonneg (f x - f y)
      exact dist_le_zero.1 (by linarith)
    · rw [e] at h
      have hx : x = p := by
        by_contra hx
        linarith [hpos x hx, nn y]
      have hy : y = p := by
        by_contra hy
        linarith [hpos y hy, nn x]
      rw [hx, hy]

lemma cont_of {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] (g : X → Y)
    (h : ∀ x, Filter.Tendsto (fun y => dist (g y) (g x)) (nhds x) (nhds 0)) : Continuous g :=
  continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 (h x)

lemma t2_of {X : Type*} [MetricSpace X] : T2Space X := inferInstance

lemma top_eq_of {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [t : TopologicalSpace Y]
    [T2Space Y] (g : X → Y) (hg : Continuous g) (hi : Function.Injective g) :
    (inferInstance : TopologicalSpace X) = t.induced g :=
  (hg.isClosedEmbedding hi).isInducing.eq_induced

lemma newMetric_top {X : Type*} [m : MetricSpace X] [CompactSpace X] (p : X) (f : X → ℝ)
    (h0 : f p = 0) (hpos : ∀ x, x ≠ p → 0 < f x) (hf : Continuous f) :
    (newMetric p f h0 hpos).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace := by
  have hb : ∀ x : X, Filter.Tendsto (fun y => dist y x + |f y - f x|) (nhds x) (nhds 0) := by
    intro x
    have : Continuous fun y => dist y x + |f y - f x| :=
      (continuous_id.dist continuous_const).add (hf.sub continuous_const).abs
    simpa using this.tendsto x
  have hs : ∀ x : X, Filter.Tendsto (fun y => min (dist y x + |f y - f x|) (f y + f x))
      (nhds x) (nhds 0) := fun x =>
    squeeze_zero (fun y => @dist_nonneg X (newMetric p f h0 hpos).toPseudoMetricSpace y x)
      (fun y => min_le_left _ _) (hb x)
  have hc := @cont_of X X m.toUniformSpace.toTopologicalSpace
    (newMetric p f h0 hpos).toPseudoMetricSpace id hs
  have h := @top_eq_of X X m.toUniformSpace.toTopologicalSpace _
    (newMetric p f h0 hpos).toUniformSpace.toTopologicalSpace
    (@t2_of X (newMetric p f h0 hpos)) id hc Function.injective_id
  exact (h.trans (@induced_id X (newMetric p f h0 hpos).toUniformSpace.toTopologicalSpace)).symm

/-- If some point has positive mass, the space is finite. -/
lemma finite_of_atom {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X → X) (hT : ∀ x, DenseRange fun n : ℕ => T^[n] x) (μ : Measure X)
    [IsProbabilityMeasure μ] (hm : MeasurePreserving T μ μ) (x₀ : X) (hx : μ {x₀} ≠ 0) :
    Finite X := by
  have hfin : {x : X | μ {x₀} ≤ μ {x}}.Finite :=
    Measure.finite_const_le_meas_of_disjoint_iUnion μ (pos_iff_ne_zero.2 hx)
      (fun x => measurableSet_singleton x)
      (fun x y hxy => by simpa [Function.onFun] using hxy) (measure_ne_top _ _)
  have horb : ∀ n : ℕ, T^[n] x₀ ∈ {x : X | μ {x₀} ≤ μ {x}} := by
    intro n
    induction n with
    | zero => exact le_refl (μ {x₀})
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine le_trans (show μ {x₀} ≤ μ {T^[n] x₀} from ih) ?_
      rw [← hm.measure_preimage (measurableSet_singleton (T (T^[n] x₀))).nullMeasurableSet]
      exact measure_mono (by simp)
  have huniv : {x : X | μ {x₀} ≤ μ {x}} = univ := by
    have h1 : closure (range fun n : ℕ => T^[n] x₀) ⊆ {x : X | μ {x₀} ≤ μ {x}} :=
      hfin.isClosed.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact horb n)
    rw [(hT x₀).closure_range] at h1
    exact univ_subset_iff.1 h1
  rw [huniv] at hfin
  exact finite_univ_iff.1 hfin

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_368608_c2.main := by
  intro X m _ hne _ _ T _ hT μ hμ hm _
  obtain ⟨p⟩ := hne
  by_cases hat : ∀ x, μ {x} = 0
  · obtain ⟨f, hf, h0, hpos, hr⟩ := OMA.exists_fun μ hat p
    refine ⟨p, OMA.newMetric p f h0 hpos, OMA.newMetric_top p f h0 hpos hf, fun r _ => ?_⟩
    have nn : ∀ x, 0 ≤ f x := by
      intro x
      rcases eq_or_ne x p with rfl | h
      · exact h0.ge
      · exact (hpos x h).le
    have hball : @Metric.ball X (OMA.newMetric p f h0 hpos).toPseudoMetricSpace p r =
        {x | f x < r} := by
      ext x
      change min (dist x p + |f x - f p|) (f x + f p) < r ↔ f x < r
      rw [h0, add_zero, sub_zero, abs_of_nonneg (nn x), min_eq_right (by linarith [dist_nonneg (x := x) (y := p)])]
    rw [hball]
    exact measure_mono_null (frontier_lt_subset_eq hf continuous_const) (hr r)
  · push Not at hat
    obtain ⟨x₀, hx⟩ := hat
    have := OMA.finite_of_atom T hT μ hm x₀ hx
    refine ⟨p, m, rfl, fun r _ => ?_⟩
    rw [(isClopen_discrete _).frontier_eq]
    exact measure_empty
