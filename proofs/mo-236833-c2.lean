import OMAStatements.S_mo_236833_c2
import Mathlib

namespace OMA.P_mo_236833_c2

open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty NNReal

section abstractPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strongly continuous contraction semigroup on a normed space. -/
structure SG (p : ℝ≥0 → E →ₗ[ℝ] E) : Prop where
  zero : ∀ f, p 0 f = f
  add : ∀ s t f, p (s + t) f = p s (p t f)
  contr : ∀ t f, ‖p t f‖ ≤ ‖f‖
  tend : ∀ f, Tendsto (fun t => p t f) (𝓝 0) (𝓝 f)

/-- Graph of the generator. -/
def G (p : ℝ≥0 → E →ₗ[ℝ] E) (f g : E) : Prop :=
  Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (p h f - f)) (𝓝[>] 0) (𝓝 g)

variable {p q r : ℝ≥0 → E →ₗ[ℝ] E}

lemma SG.diff_le (hp : SG p) (f : E) {s t : ℝ≥0} (h : s ≤ t) :
    ‖p t f - p s f‖ ≤ ‖p (t - s) f - f‖ := by
  have : p t f = p s (p (t - s) f) := by rw [← hp.add, add_tsub_cancel_of_le h]
  rw [this, ← map_sub]
  exact hp.contr _ _

lemma SG.cont1 (hp : SG p) (f : E) : Continuous fun t => p t f := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhds_nhds.1 (hp.tend f) ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rcases le_total a b with h | h
  · rw [dist_comm, dist_eq_norm]
    refine (hp.diff_le f h).trans_lt ?_
    rw [← dist_eq_norm]
    apply H
    rw [NNReal.dist_eq] at ha ⊢
    rw [NNReal.coe_sub h, NNReal.coe_zero, sub_zero, abs_sub_comm]
    exact ha
  · rw [dist_eq_norm]
    refine (hp.diff_le f h).trans_lt ?_
    rw [← dist_eq_norm]
    apply H
    rw [NNReal.dist_eq] at ha ⊢
    rw [NNReal.coe_sub h, NNReal.coe_zero, sub_zero]
    exact ha

lemma SG.cont2 (hp : SG p) : Continuous fun z : ℝ≥0 × E => p z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, u⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : ℝ≥0 × E => ‖z.2 - u‖ + ‖p z.1 u - p t u‖) (𝓝 (t, u)) (𝓝 0) := by
    have : Continuous fun z : ℝ≥0 × E => ‖z.2 - u‖ + ‖p z.1 u - p t u‖ := by
      have h2 : Continuous fun z : ℝ≥0 × E => p z.1 u := (hp.cont1 u).comp continuous_fst
      exact (continuous_snd.sub continuous_const).norm.add (h2.sub continuous_const).norm
    simpa using this.tendsto (t, u)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h1
  have : p z.1 z.2 - p t u = p z.1 (z.2 - u) + (p z.1 u - p t u) := by rw [map_sub]; abel
  rw [this]
  exact (norm_add_le _ _).trans (by gcongr; exact hp.contr _ _)

lemma SG.lim (hp : SG p) {ι : Type*} {l : Filter ι} {a : ι → ℝ≥0} {u : ι → E} {a0 : ℝ≥0} {u0 : E}
    (ha : Tendsto a l (𝓝 a0)) (hu : Tendsto u l (𝓝 u0)) :
    Tendsto (fun i => p (a i) (u i)) l (𝓝 (p a0 u0)) :=
  (hp.cont2.tendsto (a0, u0)).comp (ha.prodMk_nhds hu)

lemma SG.comm (hp : SG p) (s t : ℝ≥0) (f : E) : p s (p t f) = p t (p s f) := by
  rw [← hp.add, ← hp.add, add_comm]

lemma SG.gen_op (hp : SG p) {f a : E} (h : G p f a) (u : ℝ≥0) : G p (p u f) (p u a) := by
  have := hp.lim (tendsto_const_nhds (x := u)) h
  refine this.congr fun x => ?_
  rw [map_smul, map_sub, hp.comm]

lemma nmem (x : ℝ) : x ∉ Ioi x := by simp

/-- the increment, moved to `0+` -/
lemma tend_shift (x : ℝ) : Tendsto (fun y : ℝ => (y - x).toNNReal) (𝓝[>] x) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun y : ℝ => (y - x).toNNReal := by fun_prop
    simpa using (this.tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Real.toNNReal_pos.2 (sub_pos.2 hy)

lemma SG.deriv (hp : SG p) {f a : E} (h : G p f a) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun s : ℝ => p s.toNNReal f) (p x.toNNReal a) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (nmem x)]
  have := hp.lim (tendsto_const_nhds (x := x.toNNReal)) (h.comp (tend_shift x))
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : x ≤ y := le_of_lt hy
  simp only [Function.comp, slope_def_module]
  rw [map_smul, map_sub, ← hp.add, ← Real.toNNReal_add hx (sub_nonneg.2 hy'),
    Real.coe_toNNReal _ (sub_nonneg.2 hy'), add_sub_cancel]

/-- The domain of the generator is dense. -/
lemma SG.dense [CompleteSpace E] (hp : SG p) (f : E) : f ∈ closure {v | ∃ a, G p v a} := by
  set F : ℝ → E := fun s => p s.toNNReal f with hF
  have hFc : Continuous F := (hp.cont1 f).comp (by fun_prop)
  have hii : ∀ a b, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  set I : ℝ → E := fun x => ∫ s in (0 : ℝ)..x, F s with hI
  have hId : ∀ x, HasDerivAt I (F x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hii _ _)
      hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have hF0 : F 0 = f := by simp [hF, hp.zero]
  have hI0 : I 0 = 0 := by simp [hI]
  -- elements of the domain
  have key : ∀ x : ℝ, 0 ≤ x → G p (I x) (F x - f) := by
    intro x hx
    have e : ∀ h : ℝ≥0, p h (I x) = I (x + h) - I h := by
      intro h
      let L : E →L[ℝ] E := (p h).mkContinuous 1 (fun v => by simpa using hp.contr h v)
      have h1 : p h (I x) = ∫ s in (0 : ℝ)..x, F (s + h) := by
        change L (I x) = _
        rw [hI]
        simp only
        rw [← ContinuousLinearMap.intervalIntegral_comp_comm L (hii _ _)]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hx] at hs
        change p h (p s.toNNReal f) = p (s + h).toNNReal f
        have e2 : (s + (h : ℝ)).toNNReal = s.toNNReal + (h : ℝ).toNNReal :=
          Real.toNNReal_add hs.1 h.2
        rw [e2, hp.add, hp.comm, Real.toNNReal_coe]
      rw [h1, intervalIntegral.integral_comp_add_right, hI, zero_add,
        intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
    have d : HasDerivAt (fun y : ℝ => I (x + y) - I y) (F x - f) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => I (x + y)) (F x) 0 := by
        have := hId (x + 0)
        rw [add_zero] at this
        exact HasDerivAt.comp_const_add x 0 (by simpa using this)
      have h2 := h1.sub (hId 0)
      rw [hF0] at h2
      exact h2
    have d2 := (hasDerivWithinAt_iff_tendsto_slope' (nmem 0)).1
      (d.hasDerivWithinAt (s := Ioi 0))
    have c : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact NNReal.coe_pos.2 hy
    refine (d2.comp c).congr fun h => ?_
    simp [slope_def_module, e, hI0]
  have lim : Tendsto (fun x : ℝ => x⁻¹ • I x) (𝓝[>] 0) (𝓝 f) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (nmem 0)).1
      ((hId 0).hasDerivWithinAt (s := Ioi 0))
    rw [hF0] at this
    refine this.congr fun x => ?_
    simp [slope_def_module, hI0]
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine ⟨x⁻¹ • (F x - f), ?_⟩
  refine ((key x (le_of_lt hx)).const_smul x⁻¹).congr fun h => ?_
  rw [map_smul, ← smul_sub, smul_comm]

variable (m : E →L[ℝ] ℝ)

lemma cont_fun (hq : SG q) (v : E) : Continuous fun s : ℝ => m (q s.toNNReal v) :=
  m.continuous.comp ((hq.cont1 v).comp (by fun_prop))

/-- The integrated forward equation, on the core. -/
lemma forward_core (hq : SG q) (hst : ∀ s u f, m (q s (r u f)) = m (q s f)) {v a b c : E}
    (hb : G q v b) (hc : G r v c) (habc : a = b + c) {T : ℝ} (hT : 0 ≤ T) :
    m (q T.toNNReal v) - m v = ∫ s in (0 : ℝ)..T, m (q s.toNNReal a) := by
  have hz : ∀ s, m (q s c) = 0 := by
    intro s
    have h1 : Tendsto (fun h : ℝ≥0 => m (q s ((h : ℝ)⁻¹ • (r h v - v)))) (𝓝[>] 0)
        (𝓝 (m (q s c))) :=
      (m.continuous.tendsto _).comp (hq.lim (tendsto_const_nhds (x := s)) hc)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun h => ?_)
    rw [map_smul, map_smul, map_sub, map_sub, hst, sub_self, smul_zero]
  have e : ∀ s : ℝ, m (q s.toNNReal a) = m (q s.toNNReal b) := by
    intro s; rw [habc, map_add, map_add, hz, add_zero]
  simp_rw [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s : ℝ => m (q s.toNNReal v))
    (cont_fun m hq v).continuousOn ?_ ((cont_fun m hq b).intervalIntegrable _ _)]
  · simp [hq.zero]
  · intro x hx
    rw [min_eq_left hT] at hx
    exact m.hasFDerivAt.comp_hasDerivWithinAt x (hq.deriv hb hx.1.le)

/-- Passage to the closure. -/
lemma forward_closed (hq : SG q) {T : ℝ} :
    IsClosed {z : E × E | m (q T.toNNReal z.1) - m z.1
      = ∫ s in (0 : ℝ)..T, m (q s.toNNReal z.2)} := by
  refine isClosed_eq ?_ ?_
  · have h1 : Continuous fun z : E × E => q T.toNNReal z.1 :=
      hq.cont2.comp (continuous_const.prodMk continuous_fst)
    exact (m.continuous.comp h1).sub (m.continuous.comp continuous_fst)
  · have : Continuous fun a : E => ∫ s in (0 : ℝ)..T, m (q s.toNNReal a) := by
      let L : E →ₗ[ℝ] ℝ :=
        { toFun := fun a => ∫ s in (0 : ℝ)..T, m (q s.toNNReal a)
          map_add' := fun a b => by
            simp only [map_add]
            exact intervalIntegral.integral_add ((cont_fun m hq a).intervalIntegrable _ _)
              ((cont_fun m hq b).intervalIntegrable _ _)
          map_smul' := fun k a => by
            simp only [map_smul, RingHom.id_apply]
            exact intervalIntegral.integral_smul _ _ }
      refine (L.mkContinuous (‖m‖ * |T|) fun a => ?_).continuous
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (f := fun s : ℝ => m (q s.toNNReal a)) (C := ‖m‖ * ‖a‖) (fun s _ =>
          (m.le_opNorm _).trans (by gcongr; exact hq.contr _ _))
      rw [sub_zero] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    exact this.comp continuous_snd

/-- The abstract theorem. -/
theorem abstract_main [CompleteSpace E] (hp : SG p) (hq : SG q)
    (hst : ∀ s u f, m (q s (r u f)) = m (q s f)) (D : Set E)
    (hcore : {z : E × E | G p z.1 z.2} ⊆ closure {z : E × E | z.1 ∈ D ∧ G p z.1 z.2})
    (hsum : ∀ f ∈ D, ∀ a, G p f a → ∃ b c, G q f b ∧ G r f c ∧ a = b + c)
    (t : ℝ≥0) (f : E) : m (p t f) = m (q t f) := by
  have fwd : ∀ v a, G p v a → ∀ T : ℝ, 0 ≤ T →
      m (q T.toNNReal v) - m v = ∫ s in (0 : ℝ)..T, m (q s.toNNReal a) := by
    intro v a hva T hT
    have h1 : closure {z : E × E | z.1 ∈ D ∧ G p z.1 z.2} ⊆ _ :=
      closure_minimal (t := {z : E × E | m (q T.toNNReal z.1) - m z.1
        = ∫ s in (0 : ℝ)..T, m (q s.toNNReal z.2)}) (by
          rintro ⟨v, a⟩ ⟨hv, ha⟩
          obtain ⟨b, c, hb, hc, e⟩ := hsum v hv a ha
          exact forward_core m hq hst hb hc e hT) (forward_closed m hq)
    exact h1 (hcore (show (v, a) ∈ {z : E × E | G p z.1 z.2} from hva))
  -- the right derivative of the laws on the domain
  have rd : ∀ v a, G p v a → ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (fun s : ℝ => m (q s.toNNReal v)) (m (q x.toNNReal a)) (Ioi x) x := by
    intro v a hva x hx
    have hc := cont_fun m hq a
    have h1 : HasDerivAt (fun T : ℝ => m v + ∫ s in (0 : ℝ)..T, m (q s.toNNReal a))
        (m (q x.toNNReal a)) x :=
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
    refine h1.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · rw [← fwd v a hva y (hx.trans (le_of_lt hy))]; ring
    · rw [← fwd v a hva x hx]; ring
  have dom : ∀ f, (∃ a, G p f a) → m (p t f) = m (q t f) := by
    rintro f ⟨a, hfa⟩
    set g : ℝ → ℝ := fun x => m (q x.toNNReal (p ((t : ℝ) - x).toNNReal f)) with hg
    have hgc : Continuous g := by
      have h1 : Continuous fun x : ℝ => p ((t : ℝ) - x).toNNReal f :=
        (hp.cont1 f).comp (by fun_prop)
      have h2 : Continuous fun x : ℝ => x.toNNReal := by fun_prop
      exact m.continuous.comp (hq.cont2.comp (h2.prodMk h1))
    have hd : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt g 0 (Ici x) x := by
      intro x hx
      rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (nmem x)]
      set u : ℝ≥0 := ((t : ℝ) - x).toNNReal with hu
      have hv := hp.gen_op hfa u
      have t2 := (hasDerivWithinAt_iff_tendsto_slope' (nmem x)).1 (rd _ _ hv x hx.1)
      have s1 : Tendsto (fun y : ℝ => ((t : ℝ) - y).toNNReal) (𝓝[>] x) (𝓝 u) := by
        have : Continuous fun y : ℝ => ((t : ℝ) - y).toNNReal := by fun_prop
        exact (this.tendsto x).mono_left nhdsWithin_le_nhds
      have s2 : Tendsto (fun y : ℝ => y.toNNReal) (𝓝[>] x) (𝓝 x.toNNReal) := by
        have : Continuous fun y : ℝ => y.toNNReal := by fun_prop
        exact (this.tendsto x).mono_left nhdsWithin_le_nhds
      have t1 := (m.continuous.tendsto _).comp
        (hq.lim s2 (hp.lim s1 (hfa.comp (tend_shift x))))
      have t3 := t2.sub t1
      rw [sub_self] at t3
      refine t3.congr' ?_
      have hlt : ∀ᶠ y in 𝓝[>] x, y < (t : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds hx.2)
      filter_upwards [self_mem_nhdsWithin, hlt] with y hy hyt
      have hy' : x ≤ y := le_of_lt hy
      have e : p u f = p ((t : ℝ) - y).toNNReal (p (y - x).toNNReal f) := by
        rw [← hp.add, ← Real.toNNReal_add (sub_nonneg.2 hyt.le) (sub_nonneg.2 hy'), hu]
        congr 2; ring_nf
      simp only [Function.comp, slope_def_module, hg]
      rw [← hu, Real.coe_toNNReal _ (sub_nonneg.2 hy'), map_smul, map_smul, map_smul, map_sub,
        map_sub, map_sub, ← e]
      simp only [smul_eq_mul]
      ring
    have := constant_of_has_deriv_right_zero hgc.continuousOn hd t ⟨t.2, le_rfl⟩
    simpa [hg, hp.zero, hq.zero] using this.symm
  have cl : IsClosed {f | m (p t f) = m (q t f)} :=
    isClosed_eq (m.continuous.comp (hp.cont2.comp (continuous_const.prodMk continuous_id)))
      (m.continuous.comp (hq.cont2.comp (continuous_const.prodMk continuous_id)))
  exact closure_minimal (fun f hf => dom f hf) cl (hp.dense f)

end abstractPart

open OMA.S_mo_236833_c2

section laws

variable {S : Type*} [TopologicalSpace S]

lemma toSG (P : FellerSemigroup S) : SG P.op :=
  ⟨P.op_zero, P.op_add, P.op_contraction, P.op_tendsto⟩

variable [MeasurableSpace S] [BorelSpace S]

lemma integrable_c0 (μ : Measure S) [IsProbabilityMeasure μ] (f : C₀(S, ℝ)) :
    Integrable (fun x => f x) μ := by
  refine Integrable.of_bound (C := ‖f‖) ?_ (Eventually.of_forall fun x => ?_)
  · exact (map_continuous f).aestronglyMeasurable
  · exact ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f) ▸ f.toBCF.norm_coe_le_norm x

/-- Integration against a probability measure, as a functional on `C₀`. -/
noncomputable def integ (μ : Measure S) [IsProbabilityMeasure μ] : C₀(S, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (integrable_c0 μ f) (integrable_c0 μ g)
      map_smul' := fun c f => integral_const_mul c _ } 1 (fun f => by
        have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x) (C := ‖f‖)
          (Eventually.of_forall fun x =>
            ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f) ▸ f.toBCF.norm_coe_le_norm x)
        simpa using this)

lemma integ_apply (μ : Measure S) [IsProbabilityMeasure μ] (f : C₀(S, ℝ)) :
    integ μ f = ∫ x, f x ∂μ := rfl

/-- One-dimensional laws of a Feller process. -/
lemma law_eq (P : FellerSemigroup S) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (X : ℝ≥0 → Ω → S) (hX : P.IsProcess ℙ X) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    ∫ x, f x ∂(ℙ.map (X t)) = ∫ x, P.op t f x ∂(ℙ.map (X 0)) := by
  rw [integral_map (hX.measurable t).aemeasurable (map_continuous f).aestronglyMeasurable,
    integral_map (hX.measurable 0).aemeasurable (map_continuous _).aestronglyMeasurable,
    ← integral_congr_ae (hX.markov 0 t f), integral_condExp, zero_add]
  exact iSup_le fun r => (hX.measurable r).comap_le

end laws

end OMA.P_mo_236833_c2

open MeasureTheory OMA.P_mo_236833_c2
theorem OMA.solution : type_of% @OMA.S_mo_236833_c2.main := by
  intro S _ _ _ _ _ _ PX PY PZ D hD hsum Ω Ω' _ _ ℙ ℙ' _ _ X Y hX hY hst h0 t
  have pX : ∀ t, IsProbabilityMeasure (ℙ.map (X t)) := fun t =>
    Measure.isProbabilityMeasure_map (hX.measurable t).aemeasurable
  have pY : ∀ t, IsProbabilityMeasure (ℙ'.map (Y t)) := fun t =>
    Measure.isProbabilityMeasure_map (hY.measurable t).aemeasurable
  have key := abstract_main (integ (ℙ'.map (Y 0))) (toSG PX) (toSG PY) (r := PZ.op)
    (fun s u f => by
      rw [integ_apply, integ_apply, ← law_eq PY ℙ' Y hY, ← law_eq PY ℙ' Y hY]
      exact (hst s).2 u f) D hD.2 hsum t
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have h1 := key (f : ZeroAtInftyContinuousMap S ℝ)
  rw [integ_apply, integ_apply, ← law_eq PY ℙ' Y hY, ← h0, ← law_eq PX ℙ X hX] at h1
  exact h1
